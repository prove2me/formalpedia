-- Prove2me | Definitions.hex_89.hex_e3.Def_BQP_E
-- name    : BQP_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:19:27.710089+00:00
-- url     : https://prove2.me/theorems/89e389ca-2416-5455-81c7-da4e7a2978ac
-- title:
--   QPTAS: memoized DP correctness and cost
-- statement:
--   Correctness and cost of the memoized dynamic program of Section 4 (Algorithm 1 with the reuse rule of Lemma 4.1).
--
--   Let the DP state consist of a sorted release list of the $m$ machines and a vector of remaining class counts. The memoized procedure `solve`, run with fuel at least the total remaining count, returns the value of the pure recursion
--   $$V_Q(F,c)=\min_{\text{class } \ell:\ c_\ell>0}\Big(\min F+q_\ell p_\ell+(1-q_\ell)V_Q(F,c-e_\ell)+q_\ell V_Q(F',c-e_\ell)\Big),$$
--   where $F'$ replaces the smallest release $s$ by the rounded reuse time of Lemma 4.1. The final table only contains correct entries and is closed under the DP successor relation, provided every class is nonempty.
--
--   Moreover, the charged cost of the procedure is bounded by $2^{40}(B+1)^8(|\mathcal R|+1)$, where $B$ bounds the bit lengths of all reachable states and $|\mathcal R|$ is the number of reachable DP states. This is a potential argument: every table miss creates a new entry at a previously empty reachable state.
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_74.hex_f8.Def_BQP_A
section
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
namespace BernoulliQPTAS.Scheduling
namespace QP
namespace E
variable {N m : ℕ}

theorem cbind_val {α β : Type} (x : Charged α) (f : α → Charged β) : (x >>= f).val = (f x.val).val := rfl
theorem cbind_cost {α β : Type} (x : Charged α) (f : α → Charged β) : (x >>= f).cost = x.cost + (f x.val).cost := rfl
theorem pbind_val {α β : Type} (x : Prog N α) (f : α → Prog N β) (T : Table N) :
    ((x >>= f).run T).val = ((f (x.run T).val.1).run (x.run T).val.2).val := rfl
theorem pbind_cost {α β : Type} (x : Prog N α) (f : α → Prog N β) (T : Table N) :
    ((x >>= f).run T).cost = (x.run T).cost + ((f (x.run T).val.1).run (x.run T).val.2).cost := rfl
theorem ppure_val {α : Type} (a : α) (T : Table N) : ((pure a : Prog N α).run T).val = (a, T) := rfl
theorem ppure_cost {α : Type} (a : α) (T : Table N) : ((pure a : Prog N α).run T).cost = 0 := rfl
theorem prun_val {α : Type} (c : Charged α) (T : Table N) : ((run c : Prog N α).run T).val = (c.val, T) := rfl
theorem prun_cost {α : Type} (c : Charged α) (T : Table N) : ((run c : Prog N α).run T).cost = c.cost := rfl
theorem memRead_val (a : Addr) (T : Table N) : ((memRead a : Prog N _).run T).val = (T a, T) := rfl
theorem memWrite_val (a : Addr) (e : Entry N) (T : Table N) :
    ((memWrite a e : Prog N _).run T).val = ((), Function.update T a (some e)) := rfl
theorem memRead_cost (a : Addr) (T : Table N) : ((memRead a : Prog N _).run T).cost =
    addrBits a + (match T a with | some e => entryBits e | none => 0) := rfl
theorem memWrite_cost (a : Addr) (e : Entry N) (T : Table N) :
    ((memWrite a e : Prog N _).run T).cost = addrBits a + entryBits e := rfl

theorem sum_set_add (l : List ℕ) (i : ℕ) (h : i < l.length) (a : ℕ) :
    (l.set i a).sum + l[i] = l.sum + a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih i (by simpa using h); omega

theorem zip_drop_cons {classes : List (DPClass N)} {counts : List ℕ} {c : ℕ} {cl : DPClass N}
    {ν : ℕ} {rest : List (DPClass N × ℕ)} (h : (classes.zip counts).drop c = (cl, ν) :: rest) :
    ∃ (h1 : c < classes.length) (h2 : c < counts.length), classes[c] = cl ∧ counts[c] = ν ∧
      rest = (classes.zip counts).drop (c + 1) := by
  have hc : c < (classes.zip counts).length := by
    by_contra hc; push Not at hc; rw [List.drop_eq_nil_of_le hc] at h; simp at h
  rw [List.drop_eq_getElem_cons hc] at h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.getElem_zip] at h1
  simp only [List.length_zip, lt_min_iff] at hc
  refine ⟨hc.1, hc.2, ?_, ?_, h2.symm⟩
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.snd h1

theorem sum_eq_zero_all {counts : List ℕ} (h : counts.sum = 0) : counts.all (· == 0) = true := by
  rw [List.all_eq_true]; intro x hx
  have := List.le_sum_of_mem hx; simp; omega

theorem reuseCharged_val (p : ℚ) (K : ℕ) (s : ℚ) : (reuseCharged p K s).val = reuseRat p K s := by
  simp [reuseCharged, reuseRat, cbind_val, qDiv, qOp, qCeil, qAdd, qMul]

def nb (best : Option (Candidate N)) (cand : Candidate N) : Option (Candidate N) :=
  match best with
  | none => some cand
  | some b => if cand.value < b.value then some cand else some b

theorem bestClass_cons_val (I : Instance N m) (K : ℕ) (W : List ℚ → List ℕ → Prog N ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν' : ℕ) (rest : List (DPClass N × ℕ))
    (best : Option (Candidate N)) (T : Table N) (j : Fin N)
    (hj : cl.jobs[cl.jobs.length - (ν' + 1)]? = some j) :
    ((bestClass I K W rel counts c ((cl, ν'+1) :: rest) best).run T).val =
      ((bestClass I K W rel counts (c + 1) rest (nb best
        ⟨j, cl.size, rel.headD 0 + I.probability j * cl.size +
          (1 - I.probability j) * ((W rel (counts.set c ν')).run T).val.1 +
          I.probability j * ((W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
            (counts.set c ν')).run ((W rel (counts.set c ν')).run T).val.2).val.1,
          .dp rel (counts.set c ν'),
          .dp (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')⟩)).run
        ((W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
            (counts.set c ν')).run ((W rel (counts.set c ν')).run T).val.2).val.2).val := by
  conv_lhs => unfold bestClass; simp only [hj]
  cases best with
  | none => simp only [pbind_val, prun_val, ppure_val, nb, reuseCharged_val]; rfl
  | some b =>
    simp only [pbind_val, prun_val, nb, reuseCharged_val]
    simp only [qLt, qAdd, qMul, qSub, qOp, readProbability]
    split_ifs <;> simp_all

theorem bestClass_cons_skip (I : Instance N m) (K : ℕ) (W : List ℚ → List ℕ → Prog N ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν : ℕ) (rest : List (DPClass N × ℕ))
    (best : Option (Candidate N)) (T : Table N)
    (hj : ν = 0 ∨ cl.jobs[cl.jobs.length - ν]? = none) :
    (bestClass I K W rel counts c ((cl, ν) :: rest) best).run T =
      (bestClass I K W rel counts (c + 1) rest best).run T := by
  conv_lhs => unfold bestClass
  split
  · rename_i ν' j' heq hj'
    rcases hj with h | h
    · omega
    · simp_all
  · rfl

theorem candQ_some (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν' : ℕ) (j : Fin N)
    (hj : cl.jobs[cl.jobs.length - (ν' + 1)]? = some j) :
    candQ prob K W rel counts c cl (ν' + 1) = some ⟨j, cl.size, rel.headD 0 + prob j * cl.size +
      (1 - prob j) * W rel (counts.set c ν') +
      prob j * W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν'),
      .dp rel (counts.set c ν'),
      .dp (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')⟩ := by
  simp only [candQ, hj]

theorem candQ_none (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν : ℕ)
    (hj : ν = 0 ∨ cl.jobs[cl.jobs.length - ν]? = none) :
    candQ prob K W rel counts c cl ν = none := by
  unfold candQ
  split
  · rename_i ν' j' heq hj'
    rcases hj with h | h
    · omega
    · simp_all
  · rfl

theorem bestQ_cons (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν : ℕ) (rest : List (DPClass N × ℕ))
    (best : Option (Candidate N)) :
    bestQ prob K W rel counts c ((cl, ν) :: rest) best =
      match candQ prob K W rel counts c cl ν with
      | some cand => bestQ prob K W rel counts (c + 1) rest (nb best cand)
      | none => bestQ prob K W rel counts (c + 1) rest best := by
  conv_lhs => unfold bestQ
  rfl

theorem bestQ_nil (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (best : Option (Candidate N)) :
    bestQ prob K W rel counts c [] best = best := by
  unfold bestQ; rfl

theorem bestClass_nil_run (I : Instance N m) (K : ℕ) (W : List ℚ → List ℕ → Prog N ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (best : Option (Candidate N)) (T : Table N) :
    (bestClass I K W rel counts c [] best).run T = ⟨(best, T), 0⟩ := by
  unfold bestClass; rfl

section solveEq
variable (I : Instance N m) (K : ℕ) (classes : List (DPClass N))

theorem solve_zero_run (rel : List ℚ) (counts : List ℕ) (T : Table N) :
    (solve I K classes 0 rel counts).run T = ⟨(0, T), 0⟩ := by
  unfold solve; rfl

theorem solve_allzero_run (fuel : ℕ) (rel : List ℚ) (counts : List ℕ) (T : Table N)
    (h : counts.all (· == 0) = true) :
    (solve I K classes (fuel + 1) rel counts).run T = ⟨(0, T), counts.length + 1⟩ := by
  unfold solve
  simp only [h, if_true]
  rfl

theorem solve_hit_val (fuel : ℕ) (rel : List ℚ) (counts : List ℕ) (T : Table N)
    (h : counts.all (· == 0) = false) (j : Fin N) (p v : ℚ) (z q : Addr)
    (hT : T (.dp rel counts) = some (.reserved j p v z q)) :
    ((solve I K classes (fuel + 1) rel counts).run T).val = (v, T) := by
  unfold solve
  simp only [h, Bool.false_eq_true, if_false, pbind_val, prun_val, memRead_val, hT]
  rfl

theorem solve_hit_cost (fuel : ℕ) (rel : List ℚ) (counts : List ℕ) (T : Table N)
    (h : counts.all (· == 0) = false) (j : Fin N) (p v : ℚ) (z q : Addr)
    (hT : T (.dp rel counts) = some (.reserved j p v z q)) :
    ((solve I K classes (fuel + 1) rel counts).run T).cost =
      counts.length + 1 + (addrBits (.dp rel counts) + entryBits (Entry.reserved j p v z q)) := by
  unfold solve
  simp only [h, Bool.false_eq_true, if_false, pbind_val, prun_val, pbind_cost, prun_cost,
    memRead_val, memRead_cost, hT]
  rfl

theorem solve_miss_val (fuel : ℕ) (rel : List ℚ) (counts : List ℕ) (T : Table N)
    (h : counts.all (· == 0) = false) (hT : T (.dp rel counts) = none) :
    ((solve I K classes (fuel + 1) rel counts).run T).val =
      match ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts) none).run T).val with
      | (none, T1) => (0, T1)
      | (some c, T1) => (c.value, Function.update T1 (.dp rel counts)
          (some (.reserved c.job c.size c.value c.onZero c.onPositive))) := by
  unfold solve
  simp only [h, Bool.false_eq_true, if_false, pbind_val, prun_val, memRead_val, hT]
  rcases ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts) none).run T).val with ⟨_ | c, T1⟩
  · rfl
  · rfl

end solveEq

def Ext (T T' : Table N) : Prop := ∀ a e, T a = some e → T' a = some e
def NonDp (T T' : Table N) : Prop := ∀ a, (∀ r c, a ≠ Addr.dp r c) → T' a = T a
def WB (f : ℕ) (T T' : Table N) : Prop := ∀ r c, T' (.dp r c) ≠ T (.dp r c) → c.sum ≤ f
def SuccOK (T : Table N) (c : Candidate N) : Prop :=
  ∀ a ∈ [c.onZero, c.onPositive], ∃ rel' counts', a = Addr.dp rel' counts' ∧
    (counts'.all (· == 0) = true ∨ T a ≠ none)

def Good (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) (f : ℕ) (T T' : Table N) : Prop :=
  DPEntryOK prob K classes T' ∧ Ext T T' ∧ NonDp T T' ∧ WB f T T'

theorem Ext.trans {T1 T2 T3 : Table N} (h1 : Ext T1 T2) (h2 : Ext T2 T3) : Ext T1 T3 :=
  fun a e h => h2 a e (h1 a e h)

theorem Ext.ne_none {T1 T2 : Table N} (h : Ext T1 T2) {a : Addr} (ha : T1 a ≠ none) : T2 a ≠ none := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp ha
  rw [h a e he]; simp

theorem SuccOK.mono {T1 T2 : Table N} (h : Ext T1 T2) {c : Candidate N} (hc : SuccOK T1 c) :
    SuccOK T2 c := by
  intro a ha
  obtain ⟨r, c', h1, h2⟩ := hc a ha
  exact ⟨r, c', h1, h2.imp id (fun h' => h.ne_none h')⟩

theorem DPClosed.mono {T1 T2 : Table N} (hcl : DPClosed T1) (hE : Ext T1 T2)
    (hnew : ∀ rel counts e, T2 (.dp rel counts) = some e → T1 (.dp rel counts) = some e) :
    DPClosed T2 := by
  intro rel counts j p v z q h a ha
  obtain ⟨r, c', h1, h2⟩ := hcl rel counts j p v z q (hnew _ _ _ h) a ha
  exact ⟨r, c', h1, h2.imp id (fun h' => hE.ne_none h')⟩

theorem Good.refl (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) (f : ℕ) (T : Table N)
    (h : DPEntryOK prob K classes T) : Good prob K classes f T T :=
  ⟨h, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩

theorem Good.trans {prob : Fin N → ℚ} {K : ℕ} {classes : List (DPClass N)} {f : ℕ} {T1 T2 T3 : Table N}
    (h1 : Good prob K classes f T1 T2) (h2 : Good prob K classes f T2 T3) :
    Good prob K classes f T1 T3 := by
  refine ⟨h2.1, h1.2.1.trans h2.2.1, fun a ha => by rw [h2.2.2.1 a ha, h1.2.2.1 a ha], ?_⟩
  intro r c hne
  by_cases h : T2 (.dp r c) = T1 (.dp r c)
  · exact h2.2.2.2 r c (by rwa [h])
  · exact h1.2.2.2 r c h

theorem Good.mono_f {prob : Fin N → ℚ} {K : ℕ} {classes : List (DPClass N)} {f g : ℕ} {T1 T2 : Table N}
    (h : Good prob K classes f T1 T2) (hfg : f ≤ g) : Good prob K classes g T1 T2 :=
  ⟨h.1, h.2.1, h.2.2.1, fun r c hne => le_trans (h.2.2.2 r c hne) hfg⟩

section core
variable (I : Instance N m) (K : ℕ) (classes : List (DPClass N))

def SolveP (fuel : ℕ) : Prop :=
  ∀ (rel : List ℚ) (counts : List ℕ) (T : Table N), counts.sum = fuel →
    counts.length = classes.length → DPEntryOK I.probability K classes T →
    ((solve I K classes fuel rel counts).run T).val.1 = VQ I.probability K classes fuel rel counts ∧
    Good I.probability K classes fuel T ((solve I K classes fuel rel counts).run T).val.2 ∧
    ((∀ cl ∈ classes, cl.jobs ≠ []) → DPClosed T →
      DPClosed ((solve I K classes fuel rel counts).run T).val.2 ∧
      (counts.all (· == 0) = true ∨
        ((solve I K classes fuel rel counts).run T).val.2 (.dp rel counts) ≠ none))

theorem nb_cases (best : Option (Candidate N)) (cand : Candidate N) (b : Candidate N)
    (h : nb best cand = some b) : b = cand ∨ best = some b := by
  cases best with
  | none => simp [nb] at h; left; exact h.symm
  | some b0 =>
    simp only [nb] at h
    split_ifs at h
    · left; simp at h; exact h.symm
    · right; exact h

theorem bestClass_P (fuel : ℕ) (hS : SolveP I K classes fuel) (rel : List ℚ) (counts : List ℕ)
    (hsum : counts.sum = fuel + 1) (hlen : counts.length = classes.length) :
    ∀ (l : List (DPClass N × ℕ)) (c : ℕ) (best : Option (Candidate N)) (T : Table N),
      (classes.zip counts).drop c = l → DPEntryOK I.probability K classes T →
      ((bestClass I K (solve I K classes fuel) rel counts c l best).run T).val.1 =
        bestQ I.probability K (VQ I.probability K classes fuel) rel counts c l best ∧
      Good I.probability K classes fuel T
        ((bestClass I K (solve I K classes fuel) rel counts c l best).run T).val.2 ∧
      ((∀ cl ∈ classes, cl.jobs ≠ []) → DPClosed T → (∀ b, best = some b → SuccOK T b) →
        DPClosed ((bestClass I K (solve I K classes fuel) rel counts c l best).run T).val.2 ∧
        ∀ b, ((bestClass I K (solve I K classes fuel) rel counts c l best).run T).val.1 = some b →
          SuccOK ((bestClass I K (solve I K classes fuel) rel counts c l best).run T).val.2 b) := by
  intro l
  induction l with
  | nil =>
    intro c best T _ hT
    rw [bestClass_nil_run, bestQ_nil]
    exact ⟨rfl, Good.refl _ _ _ _ _ hT, fun _ hcl hb => ⟨hcl, hb⟩⟩
  | cons x rest ih =>
    intro c best T hl hT
    obtain ⟨cl, ν⟩ := x
    obtain ⟨hc1, hc2, hcl_eq, hν, hrest⟩ := zip_drop_cons hl
    by_cases hskip : ν = 0 ∨ cl.jobs[cl.jobs.length - ν]? = none
    · rw [bestClass_cons_skip I K _ rel counts c cl ν rest best T hskip, bestQ_cons,
        candQ_none _ _ _ rel counts c cl ν hskip]
      exact ih (c + 1) best T hrest.symm hT
    · push Not at hskip
      obtain ⟨hν0, hjne⟩ := hskip
      obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hjne
      set counts' := counts.set c ν' with hcounts'
      have hsum' : counts'.sum = fuel := by
        have := sum_set_add counts c hc2 ν'
        rw [hν] at this; show (counts.set c ν').sum = fuel; omega
      have hlen' : counts'.length = classes.length := by simp [counts', hlen]
      set positive := (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
      obtain ⟨h1v, h1g, h1c⟩ := hS rel counts' T hsum' hlen' hT
      set T1 := ((solve I K classes fuel rel counts').run T).val.2
      obtain ⟨h2v, h2g, h2c⟩ := hS positive counts' T1 hsum' hlen' h1g.1
      set T2 := ((solve I K classes fuel positive counts').run T1).val.2
      set cand : Candidate N := ⟨j, cl.size, rel.headD 0 + I.probability j * cl.size +
          (1 - I.probability j) * VQ I.probability K classes fuel rel counts' +
          I.probability j * VQ I.probability K classes fuel positive counts',
          .dp rel counts', .dp positive counts'⟩ with hcand
      have hval := bestClass_cons_val I K (solve I K classes fuel) rel counts c cl ν' rest best T j hj
      rw [h1v] at hval
      rw [h2v] at hval
      have hbQ : bestQ I.probability K (VQ I.probability K classes fuel) rel counts c
          ((cl, ν' + 1) :: rest) best =
          bestQ I.probability K (VQ I.probability K classes fuel) rel counts (c + 1) rest
            (nb best cand) := by
        rw [bestQ_cons, candQ_some _ _ _ rel counts c cl ν' j hj]
      obtain ⟨ihv, ihg, ihc⟩ := ih (c + 1) (nb best cand) T2 hrest.symm h2g.1
      rw [hval, hbQ]
      refine ⟨ihv, h1g.trans (h2g.trans ihg), ?_⟩
      intro hne hcl hb
      obtain ⟨hcl1, hex1⟩ := h1c hne hcl
      obtain ⟨hcl2, hex2⟩ := h2c hne hcl1
      apply ihc hne hcl2
      intro b hbb
      rcases nb_cases best cand b hbb with rfl | hb'
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨rel, counts', rfl, hex1.imp id (fun h => h2g.2.1.ne_none h)⟩
        · exact ⟨positive, counts', rfl, hex2⟩
      · exact ((hb b hb').mono h1g.2.1).mono h2g.2.1

theorem bestQ_ne_none (W : List ℚ → List ℕ → ℚ) (rel : List ℚ) (counts : List ℕ) :
    ∀ (l : List (DPClass N × ℕ)) (c : ℕ) (best : Option (Candidate N)),
      (∀ p ∈ l, p.1.jobs ≠ []) → (best ≠ none ∨ ∃ p ∈ l, p.2 ≠ 0) →
      bestQ I.probability K W rel counts c l best ≠ none := by
  intro l
  induction l with
  | nil =>
    intro c best _ h
    rw [bestQ_nil]; rcases h with h | ⟨p, hp, _⟩
    · exact h
    · simp at hp
  | cons x rest ih =>
    intro c best hne h
    obtain ⟨cl, ν⟩ := x
    rw [bestQ_cons]
    by_cases hν : ν = 0
    · rw [candQ_none _ _ _ rel counts c cl ν (Or.inl hν)]
      apply ih (c + 1) best (fun p hp => hne p (List.mem_cons_of_mem _ hp))
      rcases h with h | ⟨p, hp, hp2⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact absurd hν hp2
        · exact Or.inr ⟨p, hp', hp2⟩
    · obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
      have hjobs : cl.jobs ≠ [] := hne (cl, ν' + 1) (by simp)
      have hlt : cl.jobs.length - (ν' + 1) < cl.jobs.length := by
        have : 0 < cl.jobs.length := List.length_pos_iff.mpr hjobs
        omega
      rw [candQ_some _ _ _ rel counts c cl ν' _ (List.getElem?_eq_getElem hlt)]
      apply ih (c + 1) _ (fun p hp => hne p (List.mem_cons_of_mem _ hp))
      left
      cases best <;> simp [nb] <;> split_ifs <;> simp

theorem solveP_all : ∀ fuel, SolveP I K classes fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro rel counts T hsum hlen hT
    rw [solve_zero_run]
    refine ⟨by simp [VQ], Good.refl _ _ _ _ _ hT, fun _ hcl => ⟨hcl, Or.inl (sum_eq_zero_all hsum)⟩⟩
  | succ fuel ih =>
    intro rel counts T hsum hlen hT
    by_cases hall : counts.all (· == 0) = true
    · rw [solve_allzero_run I K classes fuel rel counts T hall]
      refine ⟨by simp [VQ, hall], Good.refl _ _ _ _ _ hT, fun _ hcl => ⟨hcl, Or.inl hall⟩⟩
    have hall' : counts.all (· == 0) = false := by simpa using hall
    cases hTa : T (.dp rel counts) with
    | some e =>
      obtain ⟨_, cv, hcv, rfl⟩ := hT rel counts e hTa
      rw [solve_hit_val I K classes fuel rel counts T hall' _ _ _ _ _ hTa]
      have hs1 : counts.sum - 1 = fuel := by omega
      rw [hs1] at hcv
      refine ⟨?_, Good.refl _ _ _ _ _ hT, fun _ hcl => ⟨hcl, Or.inr (by simp [hTa])⟩⟩
      simp only [VQ, hall', Bool.false_eq_true, if_false, hcv]
    | none =>
      have hB := bestClass_P I K classes fuel ih rel counts hsum hlen (classes.zip counts) 0 none T
        (by simp) hT
      rw [solve_miss_val I K classes fuel rel counts T hall' hTa]
      obtain ⟨hBv, hBg, hBc⟩ := hB
      set r := ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts) none).run T).val
        with hr
      rcases hrv : r with ⟨_ | cv, T1⟩
      · rw [hrv] at hBv hBg hBc
        simp only at hBv hBg hBc ⊢
        refine ⟨by simp only [VQ, hall', Bool.false_eq_true, if_false, ← hBv], hBg.mono_f (by omega), ?_⟩
        intro hne hcl
        exfalso
        apply bestQ_ne_none I K (VQ I.probability K classes fuel) rel counts (classes.zip counts) 0 none
        · intro p hp; exact hne p.1 (List.of_mem_zip hp).1
        · right
          rw [List.all_eq_false] at hall'
          obtain ⟨x, hx, hx0⟩ := hall'
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          refine ⟨(classes[i]'(by omega), counts[i]), ?_, by simpa using hx0⟩
          rw [List.mem_iff_getElem]
          refine ⟨i, by simp [hlen]; omega, ?_⟩
          rw [List.getElem_zip]
        · exact hBv.symm
      · rw [hrv] at hBv hBg hBc
        simp only at hBv hBg hBc ⊢
        have hs1 : counts.sum - 1 = fuel := by omega
        set e : Entry N := .reserved cv.job cv.size cv.value cv.onZero cv.onPositive
        have hT1a : T1 (.dp rel counts) = none := by
          by_contra hne
          have := hBg.2.2.2 rel counts (by rw [hTa]; exact hne)
          omega
        refine ⟨by simp only [VQ, hall', Bool.false_eq_true, if_false, ← hBv], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro r' c' e' he'
          by_cases hrc : (Addr.dp r' c' : Addr) = .dp rel counts
          · simp only [Addr.dp.injEq] at hrc
            obtain ⟨rfl, rfl⟩ := hrc
            rw [Function.update_self] at he'
            refine ⟨hall', cv, by rw [hs1]; exact hBv.symm, ?_⟩
            simp at he'; exact he'.symm
          · rw [Function.update_of_ne hrc] at he'
            exact hBg.1 r' c' e' he'
        · intro a e' he'
          have h1 := hBg.2.1 a e' he'
          by_cases ha : a = .dp rel counts
          · subst ha; rw [hTa] at he'; simp at he'
          · rw [Function.update_of_ne ha]; exact h1
        · intro a ha
          rw [Function.update_of_ne (ha rel counts)]; exact hBg.2.2.1 a ha
        · intro r' c' hne
          by_cases hrc : (Addr.dp r' c' : Addr) = .dp rel counts
          · simp only [Addr.dp.injEq] at hrc; rw [hrc.2]; omega
          · rw [Function.update_of_ne hrc] at hne
            exact le_trans (hBg.2.2.2 r' c' hne) (by omega)
        · intro hne hcl
          obtain ⟨hcl1, hsucc⟩ := hBc hne hcl (fun b hb => by simp at hb)
          have hupd : ∀ b, T1 b ≠ none → Function.update T1 (.dp rel counts) (some e) b ≠ none := by
            intro b hb
            by_cases hba : b = .dp rel counts
            · subst hba; simp
            · rw [Function.update_of_ne hba]; exact hb
          refine ⟨?_, Or.inr (by simp)⟩
          intro r' c' j p v z q he' a ha
          by_cases hrc : (Addr.dp r' c' : Addr) = .dp rel counts
          · rw [hrc, Function.update_self] at he'
            simp only [Option.some.injEq, e, Entry.reserved.injEq] at he'
            obtain ⟨_, _, _, rfl, rfl⟩ := he'
            obtain ⟨r2, c2, h1, h2⟩ := hsucc cv rfl a ha
            exact ⟨r2, c2, h1, h2.imp id (hupd a)⟩
          · rw [Function.update_of_ne hrc] at he'
            obtain ⟨r2, c2, h1, h2⟩ := hcl1 r' c' j p v z q he' a ha
            exact ⟨r2, c2, h1, h2.imp id (hupd a)⟩

end core

def candCost (I : Instance N m) (K : ℕ) (rel : List ℚ) (counts : List ℕ) (cl : DPClass N) (j : Fin N)
    (vz vp : ℚ) (best : Option (Candidate N)) : ℕ :=
  let q := I.probability j
  let ℓ₁ := rel.headD 0
  (tick (rel.length + counts.length + cl.jobs.length)).cost + (readProbability I j).cost +
    (reuseCharged cl.size K ℓ₁).cost + (insertSorted (reuseRat cl.size K ℓ₁) rel.tail).cost +
    (qMul q cl.size).cost + (qAdd ℓ₁ (q * cl.size)).cost + (qSub 1 q).cost +
    (qMul (1 - q) vz).cost + (qMul q vp).cost +
    (qAdd (ℓ₁ + q * cl.size) ((1 - q) * vz)).cost +
    (qAdd (ℓ₁ + q * cl.size + (1 - q) * vz) (q * vp)).cost +
    (match best with
      | none => 0
      | some b => (qLt (ℓ₁ + q * cl.size + (1 - q) * vz + q * vp) b.value).cost)

theorem bestClass_cons_cost (I : Instance N m) (K : ℕ) (W : List ℚ → List ℕ → Prog N ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν' : ℕ) (rest : List (DPClass N × ℕ))
    (best : Option (Candidate N)) (T : Table N) (j : Fin N)
    (hj : cl.jobs[cl.jobs.length - (ν' + 1)]? = some j) :
    ((bestClass I K W rel counts c ((cl, ν'+1) :: rest) best).run T).cost =
      candCost I K rel counts cl j ((W rel (counts.set c ν')).run T).val.1
        ((W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
            (counts.set c ν')).run ((W rel (counts.set c ν')).run T).val.2).val.1 best +
      ((W rel (counts.set c ν')).run T).cost +
      ((W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
            (counts.set c ν')).run ((W rel (counts.set c ν')).run T).val.2).cost +
      ((bestClass I K W rel counts (c + 1) rest (nb best
        ⟨j, cl.size, rel.headD 0 + I.probability j * cl.size +
          (1 - I.probability j) * ((W rel (counts.set c ν')).run T).val.1 +
          I.probability j * ((W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
            (counts.set c ν')).run ((W rel (counts.set c ν')).run T).val.2).val.1,
          .dp rel (counts.set c ν'),
          .dp (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')⟩)).run
        ((W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
            (counts.set c ν')).run ((W rel (counts.set c ν')).run T).val.2).val.2).cost := by
  conv_lhs => unfold bestClass; simp only [hj]
  cases best with
  | none =>
    simp only [pbind_val, prun_val, ppure_val, pbind_cost, prun_cost, ppure_cost, nb,
      reuseCharged_val, candCost]
    simp only [qLt, qAdd, qMul, qSub, qOp, readProbability, if_true]
    ring
  | some b =>
    simp only [pbind_val, prun_val, pbind_cost, prun_cost, nb, reuseCharged_val, candCost]
    simp only [qLt, qAdd, qMul, qSub, qOp, readProbability]
    split_ifs <;> simp_all <;> ring

theorem sqb (x k B : ℕ) (h : x ≤ k * (B + 1)) : x ^ 2 ≤ k ^ 2 * (B + 1) ^ 2 := by
  calc x ^ 2 ≤ (k * (B + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = k ^ 2 * (B + 1) ^ 2 := by ring

theorem ratBits_zero_le : ratBits (0 : ℚ) ≤ 2 := by
  have h := ratBits_natCast 0
  have := natBits_le_self 0
  simp only [Nat.cast_zero] at h; omega

theorem ratBits_one_le : ratBits (1 : ℚ) ≤ 3 := by
  have h := ratBits_natCast 1
  have := natBits_le_self 1
  simp only [Nat.cast_one] at h; omega

theorem ratBits_nat_le (n : ℕ) : ratBits (n : ℚ) ≤ n + 2 := by
  have h := ratBits_natCast n
  have := natBits_le_self n
  omega

theorem headD_bits (rel : List ℚ) (B : ℕ) (h : ∀ x ∈ rel, ratBits x ≤ B) :
    ratBits (rel.headD 0) ≤ B + 2 := by
  cases rel with
  | nil => have := ratBits_zero_le; simp only [List.headD_nil]; omega
  | cons x xs => simp only [List.headD_cons]; have := h x (by simp); omega

theorem reuse_bits (p : ℚ) (K B : ℕ) (s : ℚ) (hp : ratBits p ≤ B) (hK : K ≤ B)
    (hs : ratBits s ≤ B + 2) :
    (reuseCharged p K s).cost ≤ 2000 * (B + 1) ^ 2 ∧ ratBits (reuseRat p K s) ≤ 18 * (B + 1) := by
  have hKb : ratBits (K : ℚ) ≤ B + 2 := by have := ratBits_nat_le K; omega
  have hg : ratBits (p / K) ≤ 2 * B + 2 := by have := ratBits_div_le p K; omega
  have hr : ratBits (s / (p / K)) ≤ 3 * B + 4 := by have := ratBits_div_le s (p / K); omega
  have hc : ratBits ((⌈s / (p / K)⌉ : ℤ) : ℚ) ≤ 3 * B + 6 := by
    have := ratBits_ceil_le (s / (p / K)); omega
  have he : ratBits (((⌈s / (p / K)⌉ : ℤ) : ℚ) + K) ≤ 8 * B + 16 := by
    have := ratBits_add_le ((⌈s / (p / K)⌉ : ℤ) : ℚ) K; omega
  have hm : ratBits (p / K * (((⌈s / (p / K)⌉ : ℤ) : ℚ) + K)) ≤ 10 * B + 18 := by
    have := ratBits_mul_le (p / K) (((⌈s / (p / K)⌉ : ℤ) : ℚ) + K); omega
  refine ⟨?_, ?_⟩
  · simp only [reuseCharged, cbind_cost, cbind_val, qDiv, qOp, qCeil, qAdd, qMul]
    have t1 := sqb (ratBits p + ratBits (K : ℚ) + ratBits (p / K)) 4 B (by omega)
    have t2 := sqb (ratBits s + ratBits (p / K) + ratBits (s / (p / K))) 8 B (by omega)
    have t3 := sqb (ratBits (s / (p / K))) 4 B (by omega)
    have t4 := sqb (ratBits ((⌈s / (p / K)⌉ : ℤ) : ℚ) + ratBits (K : ℚ) +
      ratBits (((⌈s / (p / K)⌉ : ℤ) : ℚ) + K)) 24 B (by omega)
    have t5 := sqb (ratBits (p / K) + ratBits (((⌈s / (p / K)⌉ : ℤ) : ℚ) + K) +
      ratBits (p / K * (((⌈s / (p / K)⌉ : ℤ) : ℚ) + K))) 36 B (by omega)
    generalize (B + 1) ^ 2 = Q at *
    omega
  · unfold reuseRat; omega

theorem insertSorted_cost (x : ℚ) (M : ℕ) (hx : ratBits x ≤ M) :
    ∀ l : List ℚ, (∀ y ∈ l, ratBits y ≤ M) → (insertSorted x l).cost ≤ l.length * (2 * M) ^ 2 := by
  intro l
  induction l with
  | nil => intro _; simp [insertSorted]; rfl
  | cons y ys ih =>
    intro h
    have hy := h y (by simp)
    have ih' := ih (fun z hz => h z (by simp [hz]))
    have t : (ratBits x + ratBits y) ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simp only [insertSorted, cbind_cost, cbind_val, qLe]
    split_ifs
    · simp only [List.length_cons]; show _ + 0 ≤ _; nlinarith
    · simp only [List.length_cons, cbind_cost]; show _ + (_ + 0) ≤ _; nlinarith

theorem candVal_bits (q sz ℓ vz vp : ℚ) (B : ℕ) (hq : ratBits q ≤ B) (hsz : ratBits sz ≤ B)
    (hℓ : ratBits ℓ ≤ B + 2) (hvz : ratBits vz ≤ B) (hvp : ratBits vp ≤ B) :
    ratBits (ℓ + q * sz + (1 - q) * vz + q * vp) ≤ 40 * (B + 1) := by
  have h1 := ratBits_one_le
  have a1 := ratBits_mul_le q sz
  have a2 := ratBits_add_le ℓ (q * sz)
  have a3 := ratBits_sub_le 1 q
  have a4 := ratBits_mul_le (1 - q) vz
  have a5 := ratBits_mul_le q vp
  have a6 := ratBits_add_le (ℓ + q * sz) ((1 - q) * vz)
  have a7 := ratBits_add_le (ℓ + q * sz + (1 - q) * vz) (q * vp)
  omega

theorem candCost_le (I : Instance N m) (K B : ℕ) (rel : List ℚ) (counts : List ℕ) (cl : DPClass N)
    (j : Fin N) (vz vp : ℚ) (best : Option (Candidate N))
    (hrel : ∀ x ∈ rel, ratBits x ≤ B) (hrl : rel.length ≤ B) (hcl : counts.length ≤ B)
    (hsz : ratBits cl.size ≤ B) (hjl : cl.jobs.length ≤ B) (hq : ratBits (I.probability j) ≤ B)
    (hj : j.val ≤ B) (hK : K ≤ B) (hvz : ratBits vz ≤ B) (hvp : ratBits vp ≤ B)
    (hb : ∀ b, best = some b → ratBits b.value ≤ 40 * (B + 1)) :
    candCost I K rel counts cl j vz vp best ≤ 2 ^ 20 * (B + 1) ^ 3 := by
  set q := I.probability j with hqdef
  set ℓ := rel.headD 0 with hℓdef
  have hℓ : ratBits ℓ ≤ B + 2 := headD_bits rel B hrel
  obtain ⟨hr1, hr2⟩ := reuse_bits cl.size K B ℓ hsz hK hℓ
  have hins := insertSorted_cost (reuseRat cl.size K ℓ) (18 * (B + 1)) hr2 rel.tail
    (fun y hy => by have := hrel y (List.mem_of_mem_tail hy); omega)
  have hins' : rel.tail.length * (2 * (18 * (B + 1))) ^ 2 ≤ 1296 * (B + 1) ^ 3 := by
    have : rel.tail.length ≤ B + 1 := by simp; omega
    calc rel.tail.length * (2 * (18 * (B + 1))) ^ 2 ≤ (B + 1) * (2 * (18 * (B + 1))) ^ 2 :=
          Nat.mul_le_mul_right _ this
      _ = 1296 * (B + 1) ^ 3 := by ring
  have hv := candVal_bits q cl.size ℓ vz vp B hq hsz hℓ hvz hvp
  have h1 := ratBits_one_le
  have a1 := ratBits_mul_le q cl.size
  have a2 := ratBits_add_le ℓ (q * cl.size)
  have a3 := ratBits_sub_le 1 q
  have a4 := ratBits_mul_le (1 - q) vz
  have a5 := ratBits_mul_le q vp
  have a6 := ratBits_add_le (ℓ + q * cl.size) ((1 - q) * vz)
  have hnj := natBits_le_self j.val
  have t1 := sqb (ratBits q + ratBits cl.size + ratBits (q * cl.size)) 4 B (by omega)
  have t2 := sqb (ratBits ℓ + ratBits (q * cl.size) + ratBits (ℓ + q * cl.size)) 9 B (by omega)
  have t3 := sqb (ratBits 1 + ratBits q + ratBits (1 - q)) 9 B (by omega)
  have t4 := sqb (ratBits (1 - q) + ratBits vz + ratBits ((1 - q) * vz)) 12 B (by omega)
  have t5 := sqb (ratBits q + ratBits vp + ratBits (q * vp)) 4 B (by omega)
  have t6 := sqb (ratBits (ℓ + q * cl.size) + ratBits ((1 - q) * vz) +
    ratBits (ℓ + q * cl.size + (1 - q) * vz)) 30 B (by omega)
  have t7 := sqb (ratBits (ℓ + q * cl.size + (1 - q) * vz) + ratBits (q * vp) +
    ratBits (ℓ + q * cl.size + (1 - q) * vz + q * vp)) 60 B (by omega)
  have hβ : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hβ' : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := by
    calc (B + 1) ^ 2 = (B + 1) ^ 2 * 1 := by ring
      _ ≤ (B + 1) ^ 2 * (B + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (B + 1) ^ 3 := by ring
  unfold candCost
  simp only [tick, readProbability, qMul, qAdd, qSub, qOp]
  rw [← hqdef, ← hℓdef]
  cases best with
  | none =>
    simp only [Nat.add_zero]
    generalize (B + 1) ^ 2 = Q2 at *
    generalize (B + 1) ^ 3 = Q3 at *
    omega
  | some b =>
    have tl := sqb (ratBits (ℓ + q * cl.size + (1 - q) * vz + q * vp) + ratBits b.value) 80 B
      (by have := hb b rfl; omega)
    simp only [qLt]
    generalize (B + 1) ^ 2 = Q2 at *
    generalize (B + 1) ^ 3 = Q3 at *
    omega

theorem sum_le_len_mul (l : List ℕ) (n : ℕ) (h : ∀ x ∈ l, x ≤ n) : l.sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h x (by simp); have := ih (fun y hy => h y (by simp [hy])); nlinarith

theorem self_mem_reach (K : ℕ) (classes : List (DPClass N)) (f : ℕ) (rel : List ℚ) (counts : List ℕ) :
    (rel, counts) ∈ reachQ K classes f rel counts := by
  cases f <;> simp [reachQ]

theorem succ_reach (K : ℕ) (classes : List (DPClass N)) (f : ℕ) (rel : List ℚ) (counts : List ℕ)
    (c : ℕ) (hc : c < classes.length) (hpos : 0 < counts.getD c 0) :
    reachQ K classes f (zsucc rel counts c).1 (zsucc rel counts c).2 ⊆ reachQ K classes (f + 1) rel counts ∧
    reachQ K classes f (psucc K classes rel counts c).1 (psucc K classes rel counts c).2 ⊆
      reachQ K classes (f + 1) rel counts := by
  constructor <;> intro s hs <;> simp only [reachQ] <;> apply Finset.mem_insert_of_mem <;>
    rw [Finset.mem_biUnion] <;> refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hpos⟩, ?_⟩
  · exact Finset.mem_union_left _ hs
  · exact Finset.mem_union_right _ hs

theorem addr_bits (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) (B : ℕ)
    (s : List ℚ × List ℕ) (h : StateBits prob K classes B s) :
    addrBits (.dp s.1 s.2) ≤ 3 * (B + 1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  have e1 := sum_le_len_mul (s.1.map ratBits) B (by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact h1 y hy)
  have e2 := sum_le_len_mul (s.2.map natBits) (B + 1) (by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := natBits_le_self y; have := h3 y hy; omega)
  simp only [List.length_map] at e1 e2
  simp only [addrBits]
  have : s.1.length * B ≤ B * B := Nat.mul_le_mul_right _ h2
  have : s.2.length * (B + 1) ≤ B * (B + 1) := Nat.mul_le_mul_right _ h4
  nlinarith

theorem bestQ_mem (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) : ∀ (l : List (DPClass N × ℕ)) (c0 : ℕ) (best : Option (Candidate N))
    (r : Candidate N), bestQ prob K W rel counts c0 l best = some r →
    best = some r ∨ ∃ k p, l[k]? = some p ∧ candQ prob K W rel counts (c0 + k) p.1 p.2 = some r := by
  intro l
  induction l with
  | nil => intro c0 best r h; rw [bestQ_nil] at h; exact Or.inl h
  | cons x rest ih =>
    intro c0 best r h
    obtain ⟨cl, ν⟩ := x
    rw [bestQ_cons] at h
    cases hc : candQ prob K W rel counts c0 cl ν with
    | none =>
      rw [hc] at h
      rcases ih (c0 + 1) best r h with h' | ⟨k, p, hk, hp⟩
      · exact Or.inl h'
      · right; refine ⟨k + 1, p, by simpa using hk, by rw [← hp]; congr 1; omega⟩
    | some cand =>
      rw [hc] at h
      rcases ih (c0 + 1) _ r h with h' | ⟨k, p, hk, hp⟩
      · rcases nb_cases best cand r h' with h'' | h''
        · right; refine ⟨0, (cl, ν), by simp, ?_⟩; rw [h'']; simpa using hc
        · exact Or.inl h''
      · right; refine ⟨k + 1, p, by simpa using hk, by rw [← hp]; congr 1; omega⟩

theorem candQ_info (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν : ℕ) (r : Candidate N)
    (h : candQ prob K W rel counts c cl ν = some r) :
    ∃ ν' j, ν = ν' + 1 ∧ cl.jobs[cl.jobs.length - (ν' + 1)]? = some j ∧ r.job = j ∧
      r.size = cl.size ∧ r.onZero = .dp rel (counts.set c ν') ∧
      r.onPositive = .dp (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
        (counts.set c ν') := by
  cases ν with
  | zero => rw [candQ_none _ _ _ _ _ _ _ _ (Or.inl rfl)] at h; cases h
  | succ ν' =>
    cases hj : cl.jobs[cl.jobs.length - (ν' + 1)]? with
    | none => rw [candQ_none _ _ _ _ _ _ _ _ (Or.inr hj)] at h; cases h
    | some j =>
      rw [candQ_some _ _ _ _ _ _ _ _ j hj] at h
      cases h
      exact ⟨ν', j, rfl, hj, rfl, rfl, rfl, rfl⟩

theorem succ_states (K : ℕ) (classes : List (DPClass N)) (rel : List ℚ) (counts : List ℕ) (k : ℕ)
    (cl : DPClass N) (ν' : ℕ) (hk1 : classes[k]? = some cl) (hk2 : counts[k]? = some (ν' + 1)) :
    zsucc rel counts k = (rel, counts.set k ν') ∧
    psucc K classes rel counts k =
      ((insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val, counts.set k ν') ∧
    k < classes.length ∧ 0 < counts.getD k 0 ∧ cl ∈ classes := by
  refine ⟨?_, ?_, ?_, ?_, List.mem_of_getElem? hk1⟩
  · simp [zsucc, List.getD_eq_getElem?_getD, hk2]
  · simp [psucc, List.getD_eq_getElem?_getD, hk2, hk1]
  · obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hk1; exact h
  · simp [List.getD_eq_getElem?_getD, hk2]

theorem entry_bits (prob : Fin N → ℚ) (K : ℕ) (classes : List (DPClass N)) (B : ℕ) (T : Table N)
    (hok : DPEntryOK prob K classes T) (f : ℕ) (rel : List ℚ) (counts : List ℕ) (e : Entry N)
    (hT : T (.dp rel counts) = some e) (hsum : counts.sum = f + 1)
    (hG : GlobalBits prob K classes B)
    (hS : ∀ s ∈ reachQ K classes (f + 1) rel counts, StateBits prob K classes B s) :
    entryBits e ≤ 9 * (B + 1) ^ 2 := by
  obtain ⟨hall, c, hc, rfl⟩ := hok rel counts e hT
  rw [hsum, Nat.add_sub_cancel] at hc
  have hval : VQ prob K classes (f + 1) rel counts = c.value := by
    rw [VQ]; simp [hall, hc]
  rcases bestQ_mem prob K _ rel counts (classes.zip counts) 0 none c hc with h | ⟨k, ⟨cl, ν⟩, hk, hp⟩
  · cases h
  rw [Nat.zero_add] at hp
  obtain ⟨ν', j, rfl, hj, hjob, hsz, hz, hpz⟩ := candQ_info _ _ _ _ _ _ _ _ _ hp
  rw [List.getElem?_zip_eq_some] at hk
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hzeq, hpeq, hklt, hpos, hcl⟩ := succ_states K classes rel counts k cl ν' hk1 hk2
  obtain ⟨_, _, hGc⟩ := hG
  obtain ⟨hszB, _, hjB⟩ := hGc cl hcl
  obtain ⟨_, hjv⟩ := hjB j (List.mem_of_getElem? hj)
  obtain ⟨hzs, hps⟩ := succ_reach K classes f rel counts k hklt hpos
  have hZ := addr_bits prob K classes B _ (hS _ (hzs (self_mem_reach _ _ _ _ _)))
  have hP := addr_bits prob K classes B _ (hS _ (hps (self_mem_reach _ _ _ _ _)))
  rw [hzeq] at hZ; rw [hpeq] at hP
  have hV := (hS _ (self_mem_reach K classes (f + 1) rel counts)).2.2.2.2
  simp only [hsum, hval] at hV
  have hnj := natBits_le_self j.val
  simp only [entryBits, hjob, hsz, hz, hpz]
  simp only at hZ hP
  nlinarith

def Phi (S : Finset (List ℚ × List ℕ)) (T : Table N) : ℕ :=
  (S.filter (fun s => (T (.dp s.1 s.2)).isSome = true)).card

theorem Phi_mono (S : Finset (List ℚ × List ℕ)) {T T' : Table N} (h : Ext T T') :
    Phi S T ≤ Phi S T' := by
  unfold Phi
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Option.isSome_iff_exists] at hs ⊢
  obtain ⟨h1, e, he⟩ := hs
  exact ⟨h1, e, h _ _ he⟩

theorem Phi_write (S : Finset (List ℚ × List ℕ)) (T : Table N) (rel : List ℚ) (counts : List ℕ)
    (e : Entry N) (hx : (rel, counts) ∈ S) (hT : T (.dp rel counts) = none) :
    Phi S T + 1 ≤ Phi S (Function.update T (.dp rel counts) (some e)) := by
  unfold Phi
  have hnot : (rel, counts) ∉ S.filter (fun s => (T (.dp s.1 s.2)).isSome = true) := by
    simp [hT]
  rw [← Finset.card_insert_of_notMem hnot]
  apply Finset.card_le_card
  intro s hs
  rw [Finset.mem_insert] at hs
  simp only [Finset.mem_filter]
  rcases hs with rfl | hs
  · exact ⟨hx, by simp⟩
  · simp only [Finset.mem_filter] at hs
    refine ⟨hs.1, ?_⟩
    by_cases hsx : (Addr.dp s.1 s.2) = Addr.dp rel counts
    · rw [hsx]; simp
    · rw [Function.update_of_ne hsx]; exact hs.2

theorem nb_ne_none (best : Option (Candidate N)) (cand : Candidate N) : nb best cand ≠ none := by
  cases best <;> simp only [nb] <;> (try split_ifs) <;> simp

theorem bestClass_some (I : Instance N m) (K : ℕ) (W : List ℚ → List ℕ → Prog N ℚ) (rel : List ℚ)
    (counts : List ℕ) : ∀ (l : List (DPClass N × ℕ)) (c : ℕ) (best : Option (Candidate N))
    (T : Table N), best ≠ none → ((bestClass I K W rel counts c l best).run T).val.1 ≠ none := by
  intro l
  induction l with
  | nil => intro c best T h; rw [bestClass_nil_run]; exact h
  | cons x rest ih =>
    intro c best T h
    obtain ⟨cl, ν⟩ := x
    by_cases hskip : ν = 0 ∨ cl.jobs[cl.jobs.length - ν]? = none
    · rw [bestClass_cons_skip I K _ rel counts c cl ν rest best T hskip]; exact ih _ _ _ h
    · push Not at hskip
      obtain ⟨hν0, hjne⟩ := hskip
      obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hjne
      rw [bestClass_cons_val I K W rel counts c cl ν' rest best T j hj]
      exact ih _ _ _ (nb_ne_none _ _)

theorem bestClass_none (I : Instance N m) (K : ℕ) (W : List ℚ → List ℕ → Prog N ℚ) (rel : List ℚ)
    (counts : List ℕ) : ∀ (l : List (DPClass N × ℕ)) (c : ℕ) (T : Table N),
    ((bestClass I K W rel counts c l none).run T).val.1 = none →
    ((bestClass I K W rel counts c l none).run T).cost = 0 := by
  intro l
  induction l with
  | nil => intro c T _; rw [bestClass_nil_run]
  | cons x rest ih =>
    intro c T h
    obtain ⟨cl, ν⟩ := x
    by_cases hskip : ν = 0 ∨ cl.jobs[cl.jobs.length - ν]? = none
    · rw [bestClass_cons_skip I K _ rel counts c cl ν rest none T hskip] at h ⊢; exact ih _ _ h
    · push Not at hskip
      obtain ⟨hν0, hjne⟩ := hskip
      obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hjne
      rw [bestClass_cons_val I K W rel counts c cl ν' rest none T j hj] at h
      exact absurd h (bestClass_some I K W rel counts rest _ _ _ (nb_ne_none _ _))

section solveCostEq
variable (I : Instance N m) (K : ℕ) (classes : List (DPClass N))

theorem solve_miss_none_cost (fuel : ℕ) (rel : List ℚ) (counts : List ℕ) (T : Table N)
    (h : counts.all (· == 0) = false) (hT : T (.dp rel counts) = none)
    (hres : ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts) none).run T).val.1
      = none) :
    ((solve I K classes (fuel + 1) rel counts).run T).cost =
      counts.length + 1 + (addrBits (.dp rel counts) + 0) +
      ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts) none).run T).cost := by
  unfold solve
  simp only [h, Bool.false_eq_true, if_false, pbind_val, prun_val, pbind_cost, prun_cost,
    memRead_val, memRead_cost, hT]
  rw [hres]
  simp only [ppure_cost, tick]
  ring

theorem solve_miss_some_cost (fuel : ℕ) (rel : List ℚ) (counts : List ℕ) (T : Table N)
    (h : counts.all (· == 0) = false) (hT : T (.dp rel counts) = none) (c : Candidate N)
    (hres : ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts) none).run T).val.1
      = some c) :
    ((solve I K classes (fuel + 1) rel counts).run T).cost =
      counts.length + 1 + (addrBits (.dp rel counts) + 0) +
      (((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts) none).run T).cost +
      ((addrBits (.dp rel counts) + entryBits (Entry.reserved c.job c.size c.value c.onZero c.onPositive))
        + 0)) := by
  unfold solve
  simp only [h, Bool.false_eq_true, if_false, pbind_val, prun_val, pbind_cost, prun_cost,
    memRead_val, memRead_cost, hT]
  rw [hres]
  simp only [pbind_cost, memWrite_cost, ppure_cost, tick]
  ring

end solveCostEq

section costMain
variable (I : Instance N m) (K : ℕ) (classes : List (DPClass N)) (B : ℕ)
  (S : Finset (List ℚ × List ℕ))

def CostP (fuel : ℕ) : Prop :=
  ∀ (rel : List ℚ) (counts : List ℕ) (T : Table N), counts.sum = fuel →
    counts.length = classes.length → DPEntryOK I.probability K classes T →
    reachQ K classes fuel rel counts ⊆ S →
    ((solve I K classes fuel rel counts).run T).cost + 2 ^ 22 * (B + 1) ^ 4 * Phi S T ≤
      16 * (B + 1) ^ 2 + 2 ^ 22 * (B + 1) ^ 4 * Phi S ((solve I K classes fuel rel counts).run T).val.2

theorem bestClass_cost (hG : GlobalBits I.probability K classes B)
    (hSB : ∀ s ∈ S, StateBits I.probability K classes B s) (fuel : ℕ)
    (ih : CostP I K classes B S fuel) (rel : List ℚ) (counts : List ℕ)
    (hsum : counts.sum = fuel + 1) (hlen : counts.length = classes.length)
    (hx : reachQ K classes (fuel + 1) rel counts ⊆ S) :
    ∀ (l : List (DPClass N × ℕ)) (c : ℕ) (best : Option (Candidate N)) (T : Table N),
      (classes.zip counts).drop c = l → DPEntryOK I.probability K classes T →
      (∀ b, best = some b → ratBits b.value ≤ 40 * (B + 1)) →
      ((bestClass I K (solve I K classes fuel) rel counts c l best).run T).cost +
          2 ^ 22 * (B + 1) ^ 4 * Phi S T ≤
        l.length * (2 ^ 20 * (B + 1) ^ 3 + 32 * (B + 1) ^ 2) +
          2 ^ 22 * (B + 1) ^ 4 *
            Phi S ((bestClass I K (solve I K classes fuel) rel counts c l best).run T).val.2 := by
  have hX := hSB _ (hx (self_mem_reach K classes (fuel + 1) rel counts))
  obtain ⟨hXrel, hXrl, _, hXcl, _⟩ := hX
  obtain ⟨hGK, _, hGc⟩ := hG
  intro l
  induction l with
  | nil =>
    intro c best T _ _ _
    rw [bestClass_nil_run]; simp
  | cons x rest ih' =>
    intro c best T hl hT hb
    obtain ⟨cl, ν⟩ := x
    obtain ⟨hc1, hc2, hcl_eq, hν, hrest⟩ := zip_drop_cons hl
    by_cases hskip : ν = 0 ∨ cl.jobs[cl.jobs.length - ν]? = none
    · rw [bestClass_cons_skip I K _ rel counts c cl ν rest best T hskip]
      have := ih' (c + 1) best T hrest.symm hT hb
      simp only [List.length_cons]
      nlinarith
    · push Not at hskip
      obtain ⟨hν0, hjne⟩ := hskip
      obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hjne
      have hk2 : counts[c]? = some (ν' + 1) := by rw [List.getElem?_eq_getElem hc2, hν]
      have hk1 : classes[c]? = some cl := by rw [List.getElem?_eq_getElem hc1, hcl_eq]
      obtain ⟨hzeq, hpeq, _, hpos, hclm⟩ := succ_states K classes rel counts c cl ν' hk1 hk2
      obtain ⟨hzs, hps⟩ := succ_reach K classes fuel rel counts c hc1 hpos
      rw [hzeq] at hzs; rw [hpeq] at hps
      have hsum' : (counts.set c ν').sum = fuel := by
        have := sum_set_add counts c hc2 ν'
        rw [hν] at this; omega
      have hlen' : (counts.set c ν').length = classes.length := by simp [hlen]
      obtain ⟨hszB, hjlB, hjB⟩ := hGc cl hclm
      obtain ⟨hqB, hjvB⟩ := hjB j (List.mem_of_getElem? hj)
      have P1 := solveP_all I K classes fuel rel (counts.set c ν') T hsum' hlen' hT
      have C1 := ih rel (counts.set c ν') T hsum' hlen' hT (hzs.trans hx)
      have P2 := solveP_all I K classes fuel
        (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')
        ((solve I K classes fuel rel (counts.set c ν')).run T).val.2 hsum' hlen' P1.2.1.1
      have C2 := ih (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')
        ((solve I K classes fuel rel (counts.set c ν')).run T).val.2 hsum' hlen' P1.2.1.1
        (hps.trans hx)
      have hZ := (hSB _ (hx (hzs (self_mem_reach _ _ _ _ _)))).2.2.2.2
      have hP := (hSB _ (hx (hps (self_mem_reach _ _ _ _ _)))).2.2.2.2
      simp only [hsum'] at hZ hP
      rw [← P1.1] at hZ; rw [← P2.1] at hP
      have hcand := candCost_le I K B rel counts cl j _ _ best hXrel hXrl hXcl hszB hjlB hqB hjvB
        hGK hZ hP hb
      have hval := candVal_bits (I.probability j) cl.size (rel.headD 0) _ _ B hqB hszB
        (headD_bits rel B hXrel) hZ hP
      have IHr := ih' (c + 1) (nb best ⟨j, cl.size, rel.headD 0 + I.probability j * cl.size +
          (1 - I.probability j) * ((solve I K classes fuel rel (counts.set c ν')).run T).val.1 +
          I.probability j * ((solve I K classes fuel
            (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')).run
            ((solve I K classes fuel rel (counts.set c ν')).run T).val.2).val.1,
          .dp rel (counts.set c ν'),
          .dp (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')⟩)
        _ hrest.symm P2.2.1.1 (by
        intro b hb'
        rcases nb_cases _ _ _ hb' with h | h
        · rw [h]; exact hval
        · exact hb b h)
      rw [bestClass_cons_cost I K _ rel counts c cl ν' rest best T j hj,
        bestClass_cons_val I K _ rel counts c cl ν' rest best T j hj]
      simp only [List.length_cons]
      nlinarith

theorem pow_chain (B : ℕ) : B + 1 ≤ (B + 1) ^ 2 ∧ (B + 1) ^ 2 ≤ (B + 1) ^ 3 ∧
    (B + 1) ^ 3 ≤ (B + 1) ^ 4 ∧ (B + 1) ^ 4 ≤ (B + 1) ^ 8 := by
  have h : 1 ≤ B + 1 := by omega
  refine ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h (by norm_num),
    Nat.pow_le_pow_right h (by norm_num), Nat.pow_le_pow_right h (by norm_num)⟩

theorem costP_all (hG : GlobalBits I.probability K classes B)
    (hSB : ∀ s ∈ S, StateBits I.probability K classes B s) : ∀ fuel, CostP I K classes B S fuel := by
  intro fuel
  obtain ⟨p1, p2, p3, p4⟩ := pow_chain B
  induction fuel with
  | zero =>
    intro rel counts T _ _ _ _
    rw [solve_zero_run]; simp only [ppure_cost, Nat.zero_add]
    omega
  | succ fuel ihf =>
    intro rel counts T hsum hlen hT hx
    have hX := hSB _ (hx (self_mem_reach K classes (fuel + 1) rel counts))
    have hXcl := hX.2.2.2.1
    have hA := addr_bits I.probability K classes B _ hX
    simp only at hA
    by_cases hall : counts.all (· == 0) = true
    · rw [solve_allzero_run I K classes fuel rel counts T hall]
      simp only
      nlinarith
    have hall' : counts.all (· == 0) = false := by simpa using hall
    cases hTx : T (.dp rel counts) with
    | some e =>
      obtain ⟨_, cc, _, rfl⟩ := hT rel counts e hTx
      have hE := entry_bits I.probability K classes B T hT fuel rel counts _ hTx hsum hG
        (fun s hs => hSB s (hx hs))
      rw [solve_hit_cost I K classes fuel rel counts T hall' _ _ _ _ _ hTx,
        solve_hit_val I K classes fuel rel counts T hall' _ _ _ _ _ hTx]
      simp only
      nlinarith
    | none =>
      have hbc := bestClass_cost I K classes B S hG hSB fuel ihf rel counts hsum hlen hx
        (classes.zip counts) 0 none T (by simp) hT (by simp)
      have PB := bestClass_P I K classes fuel (solveP_all I K classes fuel) rel counts hsum hlen
        (classes.zip counts) 0 none T (by simp) hT
      have PS := solveP_all I K classes (fuel + 1) rel counts T hsum hlen hT
      have hzl : (classes.zip counts).length ≤ B + 1 := by
        simp only [List.length_zip]; have := hG.2.1; omega
      have hmv := solve_miss_val I K classes fuel rel counts T hall' hTx
      cases hres : ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts)
          none).run T).val.1 with
      | none =>
        have h0 := bestClass_none I K _ rel counts (classes.zip counts) 0 T hres
        rw [solve_miss_none_cost I K classes fuel rel counts T hall' hTx hres, h0]
        have := Phi_mono S PS.2.1.2.1
        nlinarith
      | some cc =>
        rw [solve_miss_some_cost I K classes fuel rel counts T hall' hTx cc hres]
        have hpair : ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts)
            none).run T).val = (some cc, ((bestClass I K (solve I K classes fuel) rel counts 0
            (classes.zip counts) none).run T).val.2) := Prod.ext hres rfl
        rw [hpair] at hmv
        simp only at hmv
        rw [hmv]
        have hT1 : ((bestClass I K (solve I K classes fuel) rel counts 0 (classes.zip counts)
            none).run T).val.2 (.dp rel counts) = none := by
          by_contra hne
          have := PB.2.1.2.2.2 rel counts (by rw [hTx]; exact hne)
          omega
        have hW := Phi_write S _ rel counts
          (Entry.reserved cc.job cc.size cc.value cc.onZero cc.onPositive)
          (hx (self_mem_reach K classes (fuel + 1) rel counts)) hT1
        have hok' := PS.2.1.1
        rw [hmv] at hok'
        have hE := entry_bits I.probability K classes B _ hok' fuel rel counts
          (Entry.reserved cc.job cc.size cc.value cc.onZero cc.onPositive) (by simp) hsum hG (fun s hs => hSB s (hx hs))
        have hmul : (classes.zip counts).length * (2 ^ 20 * (B + 1) ^ 3 + 32 * (B + 1) ^ 2) ≤
            (B + 1) * (2 ^ 20 * (B + 1) ^ 3 + 32 * (B + 1) ^ 2) := Nat.mul_le_mul_right _ hzl
        have hexp : (B + 1) * (2 ^ 20 * (B + 1) ^ 3 + 32 * (B + 1) ^ 2) =
            2 ^ 20 * (B + 1) ^ 4 + 32 * (B + 1) ^ 3 := by ring
        nlinarith

end costMain

end E

variable {N m : ℕ}

theorem solve_spec (I : Instance N m) (K : ℕ) (classes : List (DPClass N)) (fuel : ℕ)
    (rel : List ℚ) (counts : List ℕ) (T : Table N) (hfuel : counts.sum = fuel)
    (hlen : counts.length = classes.length)
    (hok : DPEntryOK I.probability K classes T) (hcl : DPClosed T)
    (hne : ∀ cl ∈ classes, cl.jobs ≠ []) :
    ((solve I K classes fuel rel counts).run T).val.1 = VQ I.probability K classes fuel rel counts ∧
    DPEntryOK I.probability K classes ((solve I K classes fuel rel counts).run T).val.2 ∧
    DPClosed ((solve I K classes fuel rel counts).run T).val.2 ∧
    (counts.all (· == 0) = true ∨
      ((solve I K classes fuel rel counts).run T).val.2 (.dp rel counts) ≠ none) ∧
    (∀ a, (∀ rel' counts', a ≠ .dp rel' counts') →
      ((solve I K classes fuel rel counts).run T).val.2 a = T a) := by
  have P := E.solveP_all I K classes fuel rel counts T hfuel hlen hok
  obtain ⟨hcl', hroot⟩ := P.2.2 hne hcl
  exact ⟨P.1, P.2.1.1, hcl', hroot, P.2.1.2.2.1⟩

theorem solve_cost (I : Instance N m) (K : ℕ) (hK : 1 ≤ K) (classes : List (DPClass N)) (B : ℕ)
    (rel : List ℚ) (counts : List ℕ) (hlen : counts.length = classes.length)
    (hG : GlobalBits I.probability K classes B)
    (hS : ∀ s ∈ reachQ K classes counts.sum rel counts, StateBits I.probability K classes B s) :
    ((solve I K classes counts.sum rel counts).run (emptyTable N)).cost ≤
      2 ^ 40 * (B + 1) ^ 8 * ((reachQ K classes counts.sum rel counts).card + 1) := by
  have h := E.costP_all I K classes B (reachQ K classes counts.sum rel counts) hG hS counts.sum
    rel counts (emptyTable N) rfl hlen (by intro r c e h; simp [emptyTable] at h) (subset_refl _)
  have hle : E.Phi (reachQ K classes counts.sum rel counts)
      ((solve I K classes counts.sum rel counts).run (emptyTable N)).val.2 ≤
      (reachQ K classes counts.sum rel counts).card := Finset.card_filter_le _ _
  obtain ⟨p1, p2, p3, p4⟩ := E.pow_chain B
  have m1 := Nat.mul_le_mul_left (2 ^ 22 * (B + 1) ^ 4) hle
  have m2 : 2 ^ 22 * (B + 1) ^ 4 * (reachQ K classes counts.sum rel counts).card ≤
      2 ^ 40 * (B + 1) ^ 8 * (reachQ K classes counts.sum rel counts).card :=
    Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

end QP
end BernoulliQPTAS.Scheduling

end


