-- Prove2me | Definitions.hex_22.hex_65.Def_BQP_G
-- name    : BQP_G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:06.051429+00:00
-- url     : https://prove2.me/theorems/2265914a-3fa0-59cd-b223-e8161eb3bbad
-- title:
--   Medium-job subtree read from the DP table
-- statement:
--   The medium-job part of the policy read from the dynamic-program table (Section 4.3).
--
--   Assume every stored table entry at a DP state $(\ell,\nu)$ is the minimizing candidate of the Bellman recursion and that successors of stored entries are stored. Then from every state with release vector $D+A$ ($A\ge0$ rational) the controller that reads one entry per decision defines a policy tree that is admissible from every physical state dominated by $D+A$, and whose expected total completion time is at most $|\nu|\,D+V_Q(A,\nu)$ (actual sizes are at most the rounded sizes used for machine reservations).
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_74.hex_f8.Def_BQP_A
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP
namespace G

variable {N m : ℕ}

theorem bestQ_some (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) : ∀ (L : List (DPClass N × ℕ)) (c0 : ℕ) (best : Option (Candidate N))
    (c : Candidate N), bestQ prob K W rel counts c0 L best = some c →
    best = some c ∨ ∃ i x, L[i]? = some x ∧ candQ prob K W rel counts (c0 + i) x.1 x.2 = some c
  | [], c0, best, c, h => Or.inl (by simpa [bestQ] using h)
  | (cl, ν) :: rest, c0, best, c, h => by
    simp only [bestQ] at h
    cases hc : candQ prob K W rel counts c0 cl ν with
    | none =>
      rw [hc] at h
      rcases bestQ_some prob K W rel counts rest (c0 + 1) best c h with h1 | ⟨i, x, hx, hx2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i + 1, x, by simpa using hx, by rw [← hx2]; congr 1; omega⟩
    | some cand =>
      rw [hc] at h
      rcases bestQ_some prob K W rel counts rest (c0 + 1) _ c h with h1 | ⟨i, x, hx, hx2⟩
      · cases best with
        | none =>
          simp only [Option.some.injEq] at h1
          exact Or.inr ⟨0, (cl, ν), rfl, by simpa [h1] using hc⟩
        | some b =>
          dsimp only at h1
          split_ifs at h1 with hlt
          · simp only [Option.some.injEq] at h1
            exact Or.inr ⟨0, (cl, ν), rfl, by simpa [h1] using hc⟩
          · exact Or.inl h1
      · exact Or.inr ⟨i + 1, x, by simpa using hx, by rw [← hx2]; congr 1; omega⟩

theorem candQ_some (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν : ℕ) (cand : Candidate N)
    (h : candQ prob K W rel counts c cl ν = some cand) :
    ∃ ν' j, ν = ν' + 1 ∧ cl.jobs[cl.jobs.length - ν]? = some j ∧
      cand = ⟨j, cl.size, rel.headD 0 + prob j * cl.size + (1 - prob j) * W rel (counts.set c ν') +
        prob j * W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν'),
        .dp rel (counts.set c ν'),
        .dp (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')⟩ := by
  unfold candQ at h
  split at h
  · rename_i ν' j hj
    simp only [Option.some.injEq] at h
    exact ⟨ν', j, rfl, hj, h.symm⟩
  · simp at h

theorem sum_set (counts : List ℕ) : ∀ (i ν' : ℕ), counts[i]? = some (ν' + 1) →
    (counts.set i ν').sum + 1 = counts.sum := by
  induction counts with
  | nil => intro i ν' h; simp at h
  | cons a l ih =>
    intro i ν' h
    cases i with
    | zero => simp at h; subst h; simp; omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.sum_cons]
      have := ih i ν' h; omega

theorem all_zero_iff (counts : List ℕ) : counts.all (· == 0) = true ↔ counts.sum = 0 := by
  rw [List.sum_eq_zero_iff]; simp

theorem zip_set {α β : Type} : ∀ (l1 : List α) (l2 : List β) (i : ℕ) (a : α) (b : β),
    l1[i]? = some a → l1.zip (l2.set i b) = (l1.zip l2).set i (a, b)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _ => by simp
  | a0 :: l1, b0 :: l2, 0, a, b, h => by simp at h; subst h; simp
  | a0 :: l1, b0 :: l2, i + 1, a, b, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [zip_set l1 l2 i a b h]

theorem flatMap_set_perm {α β : Type} (f : α → List β) (j : β) (x y : α) (hxy : f x = j :: f y) :
    ∀ (L : List α) (i : ℕ), L[i]? = some x → (L.flatMap f).Perm (j :: (L.set i y).flatMap f)
  | [], _, h => by simp at h
  | x0 :: L, 0, h => by
    simp at h; subst h; simp [hxy]
  | x0 :: L, i + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.flatMap_cons, List.set_cons_succ]
    exact ((flatMap_set_perm f j x y hxy L i h).append_left (f x0)).trans List.perm_middle

def sfx (x : DPClass N × ℕ) : List (Fin N) := x.1.jobs.drop (x.1.jobs.length - x.2)

theorem flatMap_sublist : ∀ (cls : List (DPClass N)) (cnts : List ℕ),
    ((cls.zip cnts).flatMap sfx).Sublist (cls.flatMap DPClass.jobs)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: cs, n :: ns => by
    simp only [List.zip_cons_cons, List.flatMap_cons]
    exact (List.drop_sublist _ _).append (flatMap_sublist cs ns)

theorem jobsOf_eq (classes : List (DPClass N)) (counts : List ℕ) :
    jobsOf classes counts = ((classes.zip counts).flatMap sfx).toFinset := rfl

theorem jobsOf_set (classes : List (DPClass N)) (hnd : (classes.flatMap DPClass.jobs).Nodup)
    (counts : List ℕ) (i ν' : ℕ) (cl : DPClass N) (j : Fin N)
    (hcl : classes[i]? = some cl) (hν : counts[i]? = some (ν' + 1))
    (hle : ν' + 1 ≤ cl.jobs.length) (hj : cl.jobs[cl.jobs.length - (ν' + 1)]? = some j) :
    j ∈ jobsOf classes counts ∧
      jobsOf classes (counts.set i ν') = (jobsOf classes counts).erase j := by
  have hzip : (classes.zip counts)[i]? = some (cl, ν' + 1) :=
    List.getElem?_zip_eq_some.mpr ⟨hcl, hν⟩
  have hdrop : sfx (cl, ν' + 1) = j :: sfx (cl, ν') := by
    simp only [sfx]
    have hlt : cl.jobs.length - (ν' + 1) < cl.jobs.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    have : cl.jobs[cl.jobs.length - (ν' + 1)] = j := by
      rw [List.getElem?_eq_some_iff] at hj; exact hj.2
    rw [this]; congr 2; omega
  have hp := flatMap_set_perm sfx j (cl, ν' + 1) (cl, ν') hdrop _ i hzip
  rw [← zip_set classes counts i cl ν' hcl] at hp
  have hnd2 : ((classes.zip counts).flatMap sfx).Nodup :=
    hnd.sublist (flatMap_sublist classes counts)
  have hnd3 := hp.nodup_iff.mp hnd2
  rw [jobsOf_eq, jobsOf_eq, List.toFinset_eq_of_perm _ _ hp]
  constructor
  · simp
  · rw [List.toFinset_cons, Finset.erase_insert]
    simpa using (List.nodup_cons.mp hnd3).1

theorem jobsOf_zero (classes : List (DPClass N)) (counts : List ℕ) (h : counts.sum = 0) :
    jobsOf classes counts = ∅ := by
  rw [jobsOf_eq, List.toFinset_eq_empty_iff, List.flatMap_eq_nil_iff]
  intro x hx
  have h2 : x.2 ∈ counts := (List.of_mem_zip hx).2
  have : x.2 = 0 := (List.sum_eq_zero_iff.mp h) _ h2
  simp [sfx, this]

theorem countsOK_set (classes : List (DPClass N)) (counts : List ℕ) (hco : CountsOK classes counts)
    (i ν' : ℕ) (hν : counts[i]? = some (ν' + 1)) : CountsOK classes (counts.set i ν') := by
  obtain ⟨hlen, hle⟩ := hco
  refine ⟨by simp [hlen], ?_⟩
  intro i' h1 h2
  have h1' : i' < counts.length := by simpa using h1
  by_cases hii : i = i'
  · subst hii
    have hi := hle i h1' h2
    rw [List.getElem?_eq_some_iff] at hν
    obtain ⟨_, hν⟩ := hν
    simp only [List.getElem_set_self]
    omega
  · rw [List.getElem_set_ne hii]; exact hle i' h1' h2

theorem lookup_done (out : Compiled N) (fuel : ℕ) (a : Addr) (F : Fin m → ℚ)
    (h : out.table a = none) : LookupPolicy out fuel a F .done := by
  cases fuel with
  | zero => simp [LookupPolicy]
  | succ f => simp [LookupPolicy, h]

theorem coe_toNNReal_q (x : ℚ) (hx : 0 ≤ x) : ((Real.toNNReal (x : ℝ) : ℝ≥0) : ℝ) = (x : ℝ) :=
  Real.coe_toNNReal _ (by exact_mod_cast hx)

theorem arith (τ ps sz cs rz rp Vz Vp D s' : ℝ) (hp0 : 0 ≤ ps) (hp1 : ps ≤ 1) (hsz : sz ≤ cs)
    (hz : rz ≤ s' * D + Vz) (hpp : rp ≤ s' * D + Vp) (Ai : ℝ) (hτ : τ = D + Ai) :
    τ + ps * sz + (1 - ps) * rz + ps * rp ≤
      (s' + 1) * D + (Ai + ps * cs + (1 - ps) * Vz + ps * Vp) := by
  have h1 : (1 - ps) * rz ≤ (1 - ps) * (s' * D + Vz) := mul_le_mul_of_nonneg_left hz (by linarith)
  have h2 : ps * rp ≤ ps * (s' * D + Vp) := mul_le_mul_of_nonneg_left hpp hp0
  have h3 : ps * sz ≤ ps * cs := mul_le_mul_of_nonneg_left hsz hp0
  nlinarith

theorem dp_tree_aux [NeZero m] (I I' : Instance N m) (K : ℕ) (hK : 1 ≤ K)
    (classes : List (DPClass N)) (hc : ClassesOK I' classes) (hsz : ∀ j, I.size j ≤ I'.size j)
    (out : Compiled N) (hKo : out.gridK = K) (D : ℚ)
    (hD : 0 ≤ D) (hoff : out.offset = D)
    (hT : DPEntryOK I.probability K classes out.table) (hC : DPClosed out.table) :
    ∀ (fuel : ℕ) (counts : List ℕ) (A : Fin m → ℚ), CountsOK classes counts → (∀ i, 0 ≤ A i) →
    (counts.all (· == 0) = true ∨ out.table (.dp (sortL A) counts) ≠ none) →
    counts.sum ≤ fuel →
    ∃ t, LookupPolicy out fuel (.dp (sortL A) counts) (fun i => D + A i) t ∧
      (∀ s : State N m, s.remaining = jobsOf classes counts → (∀ i, (s.free i : ℝ) ≤ D + A i) →
        (s.now : ℝ) ≤ D + qmin A → Admissible I s t) ∧
      rc I t ≤ counts.sum * (D : ℝ) +
        (VQ I.probability K classes counts.sum (sortL A) counts : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro counts A hco hA hent hfuel
    have h0 : counts.sum = 0 := by omega
    refine ⟨.done, by simp [LookupPolicy], ?_, ?_⟩
    · intro s hs _ _
      simp only [Admissible, hs, jobsOf_zero classes counts h0]
    · rw [h0]; simp [rc, VQ]
  | succ f ih =>
    intro counts A hco hA hent hfuel
    by_cases h0 : counts.sum = 0
    · have hnone : out.table (.dp (sortL A) counts) = none := by
        cases he : out.table (.dp (sortL A) counts) with
        | none => rfl
        | some e =>
          have := (hT _ _ e he).1
          rw [(all_zero_iff counts).mpr h0] at this; exact absurd this (by simp)
      refine ⟨.done, lookup_done out _ _ _ hnone, ?_, ?_⟩
      · intro s hs _ _
        simp only [Admissible, hs, jobsOf_zero classes counts h0]
      · rw [h0]; simp [rc, VQ]
    · have hnz : counts.all (· == 0) = false := by
        cases h : counts.all (· == 0)
        · rfl
        · exact absurd ((all_zero_iff counts).mp h) h0
      have hent' : out.table (.dp (sortL A) counts) ≠ none := by
        rcases hent with h | h
        · rw [hnz] at h; exact absurd h (by simp)
        · exact h
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hent'
      obtain ⟨_, c, hbest, hce⟩ := hT _ _ e he
      obtain ⟨s', hs'⟩ : ∃ s', counts.sum = s' + 1 := ⟨counts.sum - 1, by omega⟩
      rw [hs'] at hbest
      simp only [Nat.add_sub_cancel] at hbest
      rcases bestQ_some _ _ _ _ _ _ _ _ _ hbest with hnone | ⟨i, ⟨cl, ν⟩, hx, hcand⟩
      · simp at hnone
      obtain ⟨ν', j, hνeq, hj, hceq⟩ := candQ_some _ _ _ _ _ _ _ _ _ hcand
      simp only [zero_add] at hceq hcand
      subst hνeq
      obtain ⟨hcl, hν⟩ := List.getElem?_zip_eq_some.mp hx
      simp only at hcl hν
      have hclmem : cl ∈ classes := List.mem_of_getElem? hcl
      have hjmem : j ∈ cl.jobs := List.mem_of_getElem? hj
      have hclsize : I'.size j = cl.size := hc.size_eq cl hclmem j hjmem
      have hpos : (0 : ℚ) < cl.size := hclsize ▸ I'.size_pos j
      have hle : ν' + 1 ≤ cl.jobs.length := by
        obtain ⟨hlen, hle⟩ := hco
        have hi1 : i < counts.length := (List.getElem?_eq_some_iff.mp hν).1
        have hi2 : i < classes.length := (List.getElem?_eq_some_iff.mp hcl).1
        have := hle i hi1 hi2
        have e1 : counts[i] = ν' + 1 := (List.getElem?_eq_some_iff.mp hν).2
        have e2 : classes[i] = cl := (List.getElem?_eq_some_iff.mp hcl).2
        rw [e1, e2] at this; exact this
      obtain ⟨hjin, hjobs⟩ := jobsOf_set classes hc.nodup counts i ν' cl j hcl hν hle hj
      have hsum := sum_set counts i ν' hν

      obtain ⟨i0, hfm, hmin⟩ := firstMachine_spec (fun k => D + A k) (∅ : Finset (Fin N))
      have hAmin : ∀ k, A i0 ≤ A k := fun k => by have := hmin k; simp at this; linarith
      set A' := Function.update A i0 (reuseRat cl.size K (A i0)) with hA'def
      have hhead : (sortL A).headD 0 = A i0 := sortL_headD A i0 hAmin
      have hposl : (insertSorted (reuseRat cl.size K ((sortL A).headD 0)) (sortL A).tail).val
          = sortL A' := by rw [hhead]; exact sortL_update_min A i0 hAmin _
      have hreuse : (A i0 : ℝ) + cl.size ≤ (reuseRat cl.size K (A i0) : ℝ) := by
        rw [reuseRat_cast]
        exact reuseReal_ge _ (by exact_mod_cast hpos) K hK _
      have hA'0 : ∀ k, 0 ≤ A' k := by
        intro k
        by_cases hk : k = i0
        · subst hk; simp only [hA'def, Function.update_self]
          have : ((0 : ℚ) : ℝ) ≤ (reuseRat cl.size K (A k) : ℝ) := by
            have := hA k; have : (0:ℝ) ≤ (A k : ℝ) := by exact_mod_cast this
            have : (0:ℝ) < (cl.size : ℝ) := by exact_mod_cast hpos
            push_cast; linarith
          exact_mod_cast this
        · simp only [hA'def, Function.update_of_ne hk]; exact hA k
      have hA'ge : ∀ k, A i0 ≤ A' k := by
        intro k
        by_cases hk : k = i0
        · subst hk; simp only [hA'def, Function.update_self]
          have : (0:ℝ) < (cl.size : ℝ) := by exact_mod_cast hpos
          have : (A k : ℝ) ≤ (reuseRat cl.size K (A k) : ℝ) := by linarith
          exact_mod_cast this
        · simp only [hA'def, Function.update_of_ne hk]; exact hAmin k
      subst hceq

      have hclo := hC _ _ _ _ _ _ _ (he.trans (congrArg some hce))
      have hentz : (counts.set i ν').all (· == 0) = true ∨
          out.table (.dp (sortL A) (counts.set i ν')) ≠ none := by
        obtain ⟨rel', counts', heq, h⟩ := hclo (.dp (sortL A) (counts.set i ν')) (by simp)
        simp only [Addr.dp.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq; exact h
      have hentp : (counts.set i ν').all (· == 0) = true ∨
          out.table (.dp (sortL A') (counts.set i ν')) ≠ none := by
        obtain ⟨rel', counts', heq, h⟩ := hclo (.dp (insertSorted (reuseRat cl.size K
          ((sortL A).headD 0)) (sortL A).tail).val (counts.set i ν')) (by simp)
        simp only [Addr.dp.injEq] at heq
        obtain ⟨h1, h2⟩ := heq
        subst h2; subst h1
        rw [hposl] at h; exact h
      have hco' := countsOK_set classes counts hco i ν' hν
      obtain ⟨tz, hz1, hz2, hz3⟩ := ih (counts.set i ν') A hco' hA hentz (by omega)
      obtain ⟨tp, hp1, hp2, hp3⟩ := ih (counts.set i ν') A' hco' hA'0 hentp (by omega)
      have hτ : ((Real.toNNReal (((D + A i0 : ℚ)) : ℝ) : ℝ≥0) : ℝ) = (D : ℝ) + A i0 := by
        rw [coe_toNNReal_q _ (by linarith [hA i0])]; push_cast; ring
      refine ⟨.start ⟨j, i0, Real.toNNReal (((D + A i0 : ℚ)) : ℝ)⟩ tz tp, ?_, ?_, ?_⟩
      ·
        rw [LookupPolicy, he, hce]
        simp only
        refine ⟨i0, tz, tp, hfm, rfl, hz1, ?_⟩
        rw [hposl, hoff, hKo]
        convert hp1 using 2
        rename_i k
        by_cases hk : k = i0
        · subst hk; simp [hA'def]
        · simp [hA'def, Function.update_of_ne hk]
      ·
        intro s hs hfree hnow
        have hqA : (qmin A : ℝ) = A i0 := by
          have h1 := qmin_le A i0
          have h2 : A i0 ≤ qmin A := hAmin _
          exact_mod_cast le_antisymm h1 h2
        have hqA' : (A i0 : ℝ) ≤ qmin A' := by exact_mod_cast hA'ge _
        refine ⟨⟨by rw [hs]; exact hjin, ?_, ?_⟩, ?_, ?_⟩
        · rw [← NNReal.coe_le_coe, hτ]; linarith
        · rw [← NNReal.coe_le_coe, hτ]; exact hfree i0
        · apply hz2
          · simp [advance, hs, hjobs]
          · intro k
            simp only [advance]
            by_cases hk : k = i0
            · subst hk; simp [processing]
              have : (0:ℝ) ≤ D := by exact_mod_cast hD
              have : (0:ℝ) ≤ (A k:ℝ) := by exact_mod_cast hA k
              linarith
            · rw [if_neg hk, NNReal.coe_max, hτ]
              have := hAmin k
              have : (A i0 : ℝ) ≤ A k := by exact_mod_cast this
              exact max_le (hfree k) (by linarith)
          · simp only [advance]; rw [hτ, hqA]
        · apply hp2
          · simp [advance, hs, hjobs]
          · intro k
            simp only [advance]
            by_cases hk : k = i0
            · subst hk
              simp only [if_true, processing, NNReal.coe_add, hτ, hA'def,
                Function.update_self]
              have h1 : (I.size j : ℝ) ≤ cl.size := by
                rw [← hclsize]; exact_mod_cast hsz j
              push_cast
              change (D:ℝ) + (A k:ℝ) + ((I.size j : ℚ) : ℝ) ≤ _
              linarith
            · rw [if_neg hk, NNReal.coe_max, hτ]
              simp only [hA'def, Function.update_of_ne hk]
              have := hAmin k
              have : (A i0 : ℝ) ≤ A k := by exact_mod_cast this
              exact max_le (hfree k) (by linarith)
          · simp only [advance]; rw [hτ]; linarith
      ·
        have hV : VQ I.probability K classes counts.sum (sortL A) counts =
            (sortL A).headD 0 + I.probability j * cl.size +
              (1 - I.probability j) * VQ I.probability K classes s' (sortL A) (counts.set i ν') +
              I.probability j * VQ I.probability K classes s'
                (insertSorted (reuseRat cl.size K ((sortL A).headD 0)) (sortL A).tail).val
                (counts.set i ν') := by
          rw [hs']
          simp only [VQ, hnz, Bool.false_eq_true, if_false]
          rw [hbest]
        have hs'' : (counts.set i ν').sum = s' := by omega
        rw [hs']
        rw [hs'] at hV
        rw [hs''] at hz3 hp3
        rw [hV, hposl, hhead]
        simp only [rc]
        push_cast
        have hp0 : (0 : ℝ) ≤ (I.probability j : ℝ) := by exact_mod_cast (I.probability_pos j).le
        have hp1 : (I.probability j : ℝ) ≤ 1 := by exact_mod_cast I.probability_le_one j
        have h1 : (I.size j : ℝ) ≤ cl.size := by rw [← hclsize]; exact_mod_cast hsz j
        have hτ2 : ((Real.toNNReal ((D:ℝ) + (A i0 : ℝ)) : ℝ≥0) : ℝ) = (D:ℝ) + A i0 := by
          have : (0:ℝ) ≤ D := by exact_mod_cast hD
          have : (0:ℝ) ≤ (A i0:ℝ) := by exact_mod_cast hA i0
          exact Real.coe_toNNReal _ (by linarith)
        exact arith _ _ _ _ _ _ _ _ _ _ hp0 hp1 h1 hz3 hp3 _ hτ2

end G

variable {N m : ℕ}

open G in
theorem dp_tree [NeZero m] (I I' : Instance N m) (K : ℕ) (hK : 1 ≤ K)
    (classes : List (DPClass N)) (hc : ClassesOK I' classes) (hsz : ∀ j, I.size j ≤ I'.size j)
    (hpr : I'.probability = I.probability) (out : Compiled N) (hKo : out.gridK = K) (D : ℚ)
    (hD : 0 ≤ D) (hoff : out.offset = D)
    (hT : DPEntryOK I.probability K classes out.table) (hC : DPClosed out.table)
    (counts : List ℕ) (A : Fin m → ℚ) (hcounts : CountsOK classes counts) (hA : ∀ i, 0 ≤ A i)
    (hent : counts.all (· == 0) = true ∨ out.table (.dp (sortL A) counts) ≠ none)
    (fuel : ℕ) (hfuel : counts.sum ≤ fuel) :
    ∃ t, LookupPolicy out fuel (.dp (sortL A) counts) (fun i => D + A i) t ∧
      (∀ s : State N m, s.remaining = jobsOf classes counts → (∀ i, (s.free i : ℝ) ≤ D + A i) →
        (s.now : ℝ) ≤ D + qmin A → Admissible I s t) ∧
      rc I t ≤ counts.sum * (D : ℝ) + (VQ I.probability K classes counts.sum (sortL A) counts : ℝ) := by
  exact G.dp_tree_aux I I' K hK classes hc hsz out hKo D hD hoff hT hC fuel counts A hcounts hA hent hfuel

end QP
end BernoulliQPTAS.Scheduling

end


