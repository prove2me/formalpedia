-- Prove2me | Definitions.hex_6f.hex_6f.Def_CB_63
-- name    : CB_63
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:50:30.940141+00:00
-- url     : https://prove2.me/theorems/6f6fdacc-968f-4c17-8f10-bdfe15da28f1
-- title:
--   Coordinating Boundaries library, part 63
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COR.PolyDefs`, `Solutions.COR.PolyA`, `Solutions.COR.PolyB`, `Solutions.COR.PolyC`, `Solutions.COR.PolyD`, `Stub:CoordBoundaries.Throughput.Struct.exists_cor` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_39`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_18.hex_75.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List_Size
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_8b.hex_67.Def_CB_39

section
namespace CoordBoundaries.Throughput.StructCOR
abbrev Par := ℕ × ℕ × List (ℕ × ℕ × ℕ)
def bStep (P : Par) (u b : ℕ) (acc : Option (ℕ × ℕ)) (j : ℕ) : Option (ℕ × ℕ) :=
  match est P.1 P.2.1 P.2.2 j u b with
  | none => acc
  | some s => pickBetter P.2.2 acc (j, s)
theorem best_eq_foldl (P : Par) (A : List ℕ) (u b : ℕ) :
    best P.1 P.2.1 P.2.2 A u b = A.reverse.foldl (bStep P u b) none := by
  rw [List.foldl_reverse]; rfl
theorem bStep_eq (P : Par) (u b : ℕ) (acc : Option (ℕ × ℕ)) (j : ℕ) :
    bStep P u b acc j =
      if (est P.1 P.2.1 P.2.2 j u b).isSome then
        (if acc.isSome then
          (if finT P.2.2 (j, (est P.1 P.2.1 P.2.2 j u b).getD 0) < finT P.2.2 (acc.getD (0, 0))
            then some (j, (est P.1 P.2.1 P.2.2 j u b).getD 0) else acc)
        else some (j, (est P.1 P.2.1 P.2.2 j u b).getD 0))
      else acc := by
  unfold bStep
  cases est P.1 P.2.1 P.2.2 j u b with
  | none => rfl
  | some s => cases acc <;> rfl
abbrev GSt := List ℕ × ℕ × List (ℕ × ℕ) × Bool
def gStep2 (jd : List (ℕ × ℕ × ℕ)) (st : GSt) (o : Option (ℕ × ℕ)) : GSt :=
  if st.2.2.2 then st else
  if o.isSome then
    (st.1.filter (fun x => x != (o.getD (0, 0)).1), finT jd (o.getD (0, 0)),
      st.2.2.1 ++ [o.getD (0, 0)], false)
  else (st.1, st.2.1, st.2.2.1, true)
def gStep (R : Par × ℕ) (st : GSt) : GSt :=
  gStep2 R.1.2.2 st (best R.1.1 R.1.2.1 R.1.2.2 st.1 st.2.1 R.2)
def greedyP (x : Par × List ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  ((gStep (x.1, x.2.2.2))^[x.2.1.length] (x.2.1, x.2.2.1, [], false)).2.2.1
theorem gStep_done (R : Par × ℕ) (A : List ℕ) (u : ℕ) (out : List (ℕ × ℕ)) (n : ℕ) :
    (gStep R)^[n] (A, u, out, true) = (A, u, out, true) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
theorem gStep_iter (R : Par × ℕ) (f : ℕ) (A : List ℕ) (u : ℕ) (out : List (ℕ × ℕ)) :
    ((gStep R)^[f] (A, u, out, false)).2.2.1 =
      out ++ greedyRun R.1.1 R.1.2.1 R.1.2.2 f A u R.2 := by
  induction f generalizing A u out with
  | zero => simp [greedyRun]
  | succ f ih =>
    rw [Function.iterate_succ_apply, greedyRun_succ]
    cases hb : best R.1.1 R.1.2.1 R.1.2.2 A u R.2 with
    | none =>
      have : gStep R (A, u, out, false) = (A, u, out, true) := by
        simp [gStep, gStep2, hb]
      rw [this, gStep_done]; simp
    | some e =>
      have : gStep R (A, u, out, false) =
          (A.filter (fun x => x != e.1), finT R.1.2.2 e, out ++ [e], false) := by
        simp [gStep, gStep2, hb]
      rw [this, ih]; simp
theorem greedyP_eq (P : Par) (A : List ℕ) (u b : ℕ) :
    greedyP (P, A, u, b) = greedyRun P.1 P.2.1 P.2.2 A.length A u b := by
  unfold greedyP
  rw [gStep_iter]; simp
abbrev CSt := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × Bool
def cStep (Q : List (ℕ × ℕ × ℕ) × ℕ) (st : CSt) : CSt :=
  if st.2.2.2 then st else
  if decide (Q.2 < st.2.1.length) && decide (0 < Q.2) then
    (finT Q.1 (st.2.1.getD (Q.2 - 1) (0, 0)), st.2.1.drop (min st.2.1.length Q.2),
      st.2.2.1 ++ [(st.1, finT Q.1 (st.2.1.getD (Q.2 - 1) (0, 0)))], false)
  else (st.1, st.2.1, st.2.2.1, true)
def chunkP (x : List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((cStep (x.1, x.2.1))^[x.2.2.2.2.length] (x.2.2.1, x.2.2.2.2, [], false)).2.2.1 ++
    [(((cStep (x.1, x.2.1))^[x.2.2.2.2.length] (x.2.2.1, x.2.2.2.2, [], false)).1, x.2.2.2.1)]
theorem cStep_done (Q : List (ℕ × ℕ × ℕ) × ℕ) (c : ℕ) (r a : List (ℕ × ℕ)) (n : ℕ) :
    (cStep Q)^[n] (c, r, a, true) = (c, r, a, true) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
theorem cStep_iter (Q : List (ℕ × ℕ × ℕ) × ℕ) (c' : ℕ) (f : ℕ) (c : ℕ) (rest acc : List (ℕ × ℕ)) :
    ((cStep Q)^[f] (c, rest, acc, false)).2.2.1 ++ [(((cStep Q)^[f] (c, rest, acc, false)).1, c')] =
      acc ++ chunkF Q.1 Q.2 f c c' rest := by
  induction f generalizing c rest acc with
  | zero => simp [chunkF]
  | succ f ih =>
    rw [Function.iterate_succ_apply, chunkF_succ]
    by_cases hc : Q.2 < rest.length ∧ 0 < Q.2
    · have : cStep Q (c, rest, acc, false) =
          (finT Q.1 (rest.getD (Q.2 - 1) (0, 0)), rest.drop Q.2,
            acc ++ [(c, finT Q.1 (rest.getD (Q.2 - 1) (0, 0)))], false) := by
        simp only [cStep, Bool.false_eq_true, ↓reduceIte, hc.1, hc.2, decide_true, Bool.and_self,
          show min rest.length Q.2 = Q.2 from by omega]
      rw [this, ih, if_pos hc]; simp
    · have : cStep Q (c, rest, acc, false) = (c, rest, acc, true) := by
        have : (decide (Q.2 < rest.length) && decide (0 < Q.2)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [cStep, Bool.false_eq_true, ↓reduceIte, this]
      rw [this, cStep_done, if_neg hc]
theorem chunkP_eq (jd : List (ℕ × ℕ × ℕ)) (cs c c' : ℕ) (out : List (ℕ × ℕ)) :
    chunkP (jd, cs, c, c', out) = chunkF jd cs out.length c c' out := by
  unfold chunkP
  have := cStep_iter (jd, cs) c' out.length c out []
  simpa using this
abbrev ISt := List ℕ × List ((ℕ × ℕ) × Bool) × List (ℕ × ℕ)
def ibStep2 (R : Par × ℕ × ℕ) (st : ISt) (Q : ℕ × ℕ) (out : List (ℕ × ℕ)) : ISt :=
  if decide (R.2.1 < out.length) then
    (st.1.filter (fun j => decide (j ∉ out.map Prod.fst)),
      st.2.1 ++ (chunkP (R.1.2.2, R.2.2, Q.1, Q.2, out)).map (fun B => (B, true)), st.2.2 ++ out)
  else (st.1, st.2.1 ++ [(Q, false)], st.2.2)
def ibStep (R : Par × ℕ × ℕ) (st : ISt) (Q : ℕ × ℕ) : ISt :=
  ibStep2 R st Q (greedyP (R.1, st.1, Q.1, Q.2))
def ibP (x : (Par × ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) : List ((ℕ × ℕ) × Bool) × List (ℕ × ℕ) :=
  ((x.2.1.foldl (ibStep x.1) (x.2.2, [], [])).2.1, (x.2.1.foldl (ibStep x.1) (x.2.2, [], [])).2.2)
theorem ibStep_fold (R : Par × ℕ × ℕ) (bs : List (ℕ × ℕ)) (A : List ℕ)
    (TB : List ((ℕ × ℕ) × Bool)) (S : List (ℕ × ℕ)) :
    (bs.foldl (ibStep R) (A, TB, S)).2 =
      (TB ++ (iterBlocks R.1.1 R.1.2.1 R.1.2.2 R.2.1 R.2.2 bs A).1,
        S ++ (iterBlocks R.1.1 R.1.2.1 R.1.2.2 R.2.1 R.2.2 bs A).2) := by
  induction bs generalizing A TB S with
  | nil => simp [iterBlocks]
  | cons Q bs ih =>
    rw [List.foldl_cons]
    simp only [iterBlocks]
    by_cases h : R.2.1 < (greedyRun R.1.1 R.1.2.1 R.1.2.2 A.length A Q.1 Q.2).length
    · rw [if_pos h]
      have : ibStep R (A, TB, S) Q =
          (A.filter (fun j => decide (j ∉ (greedyRun R.1.1 R.1.2.1 R.1.2.2 A.length A Q.1 Q.2).map
            Prod.fst)),
            TB ++ (chunkF R.1.2.2 R.2.2 (greedyRun R.1.1 R.1.2.1 R.1.2.2 A.length A Q.1 Q.2).length
              Q.1 Q.2 (greedyRun R.1.1 R.1.2.1 R.1.2.2 A.length A Q.1 Q.2)).map (fun B => (B, true)),
            S ++ greedyRun R.1.1 R.1.2.1 R.1.2.2 A.length A Q.1 Q.2) := by
        simp only [ibStep, ibStep2, greedyP_eq, chunkP_eq, decide_eq_true h, ↓reduceIte]
      rw [this, ih]; simp
    · rw [if_neg h]
      have : ibStep R (A, TB, S) Q = (A, TB ++ [(Q, false)], S) := by
        simp only [ibStep, ibStep2, greedyP_eq, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      rw [this, ih]; simp
theorem ibP_eq (R : Par × ℕ × ℕ) (bs : List (ℕ × ℕ)) (A : List ℕ) :
    ibP (R, bs, A) = iterBlocks R.1.1 R.1.2.1 R.1.2.2 R.2.1 R.2.2 bs A := by
  unfold ibP
  have := ibStep_fold R bs A [] []
  simp only [List.nil_append] at this
  rw [this]
abbrev SSt := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
def sStep2 (st : SSt) (r : List ((ℕ × ℕ) × Bool) × List (ℕ × ℕ)) : SSt :=
  (st.1 + 1, r.1.map Prod.fst, r.2)
def sStep (R : Par × ℕ) (st : SSt) : SSt :=
  sStep2 st (ibP ((R.1, thr R.2 (st.1 + 1), csz R.2 (st.1 + 1)), st.2.1, st.2.2.map Prod.fst))
def sInit (P : Par) : SSt := (0, [(0, P.1 * P.2.1)], (List.range P.2.2.length).map fun j => (j, 0))
def statesP (x : Par × ℕ × ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  ((sStep (x.1, x.2.1))^[x.2.2] (sInit x.1)).2
theorem sStep_iter (P : Par) (k i : ℕ) :
    (sStep (P, k))^[i] (sInit P) = (i, states P.1 P.2.1 P.2.2 k i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [sStep, sStep2, ibP_eq]
    rfl
theorem statesP_eq (P : Par) (k i : ℕ) : statesP (P, k, i) = states P.1 P.2.1 P.2.2 k i := by
  unfold statesP; rw [sStep_iter]
def stopP (x : Par × ℕ) : ℕ :=
  (((List.range (x.2 ^ 2)).map (fun i => 2 + i)).find? (fun i =>
    decide ((x.2 - 1) * (statesP (x.1, x.2, i - 1)).2.length ≤
      x.2 * (statesP (x.1, x.2, i)).2.length))).getD (x.2 ^ 2 + 1)
theorem stopP_eq (P : Par) (k : ℕ) : stopP (P, k) = stopIdx P.1 P.2.1 P.2.2 k := by
  unfold stopP stopIdx
  simp only [statesP_eq, List.range'_eq_map_range]
def horizonL (jd : List (ℕ × ℕ × ℕ)) : ℕ := jd.foldl (fun acc x => max acc x.2.2) 0
theorem foldl_max_eq (l : List (ℕ × ℕ × ℕ)) (a : ℕ) :
    l.foldl (fun acc x => max acc x.2.2) a = max a (l.foldr (fun x acc => max x.2.2 acc) 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.foldr_cons]; omega
theorem horizonL_eq (jd : List (ℕ × ℕ × ℕ)) : horizonL jd = horizon jd := by
  unfold horizonL horizon; rw [foldl_max_eq]; simp
def corP2 (x : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : List ℕ :=
  if x.1 ^ 3 ≤ x.2.2.length then
    0 :: ((statesP ((x.2.1, horizonL x.2.2, x.2.2), min x.2.2.length x.1,
      stopP ((x.2.1, horizonL x.2.2, x.2.2), min x.2.2.length x.1))).1.map Prod.snd)
  else [0]
theorem corP2_eq : corP2 = corPtsP := by
  funext x
  obtain ⟨k, m, jd⟩ := x
  simp only [corP2, corPtsP, corPtsL, horizonL_eq, stopP_eq, statesP_eq, min_comm jd.length k]
section facts
variable (m T : ℕ) (jd : List (ℕ × ℕ × ℕ))
theorem greedy_nodup' (f : ℕ) (A : List ℕ) (u b : ℕ) :
    ((greedyRun m T jd f A u b).map Prod.fst).Nodup := by
  induction f generalizing A u with
  | zero => simp [greedyRun]
  | succ f ih =>
    rw [greedyRun_succ]
    cases hb : best m T jd A u b with
    | none => simp
    | some e =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih _ _⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hmem
      have := (greedy_mem m T jd f (A.filter fun x => x != e.1) (finT jd e) b x hx).1
      rw [hxe] at this
      simp at this
theorem greedy_len_le (f : ℕ) (A : List ℕ) (u b : ℕ) :
    (greedyRun m T jd f A u b).length ≤ A.length := by
  have h1 := greedy_nodup' m T jd f A u b
  have h2 : (greedyRun m T jd f A u b).map Prod.fst ⊆ A := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (greedy_mem m T jd f A u b e he).1
  have := h1.length_le_of_subset h2
  simpa using this
theorem chunk_len_le (cs : ℕ) : ∀ (f c c' : ℕ) (out : List (ℕ × ℕ)),
    (chunkF jd cs f c c' out).length ≤ f + 1
  | 0, c, c', out => by simp [chunkF]
  | f + 1, c, c', out => by
    rw [chunkF_succ]
    split_ifs
    · have := chunk_len_le cs f (finT jd (out.getD (cs - 1) (0, 0))) c' (out.drop cs)
      simp only [List.length_cons]; omega
    · simp
theorem chunk_coord (cs : ℕ) (V : ℕ) : ∀ (f c c' : ℕ) (out : List (ℕ × ℕ)),
    c ≤ V → c' ≤ V → (∀ e ∈ out, finT jd e ≤ V) →
    ∀ B ∈ chunkF jd cs f c c' out, B.1 ≤ V ∧ B.2 ≤ V
  | 0, c, c', out, hc, hc', _, B, hB => by
    simp only [chunkF, List.mem_singleton] at hB; subst hB; exact ⟨hc, hc'⟩
  | f + 1, c, c', out, hc, hc', ho, B, hB => by
    rw [chunkF_succ] at hB
    split_ifs at hB with h
    · have ht : finT jd (out.getD (cs - 1) (0, 0)) ≤ V := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact ho _ (List.getElem_mem _)
      rcases List.mem_cons.1 hB with rfl | hB
      · exact ⟨hc, ht⟩
      · exact chunk_coord cs V f _ c' (out.drop cs) ht hc'
          (fun e he => ho e (List.mem_of_mem_drop he)) B hB
    · simp only [List.mem_singleton] at hB; subst hB; exact ⟨hc, hc'⟩
theorem ib_facts (θ cs V : ℕ) : ∀ (bs : List (ℕ × ℕ)) (A : List ℕ),
    (∀ Q ∈ bs, Q.1 ≤ V ∧ Q.2 ≤ V) →
    (∀ B ∈ (iterBlocks m T jd θ cs bs A).1, B.1.1 ≤ V ∧ B.1.2 ≤ V) ∧
    (iterBlocks m T jd θ cs bs A).1.length ≤ bs.length + (iterBlocks m T jd θ cs bs A).2.length ∧
    ((iterBlocks m T jd θ cs bs A).2.map Prod.fst).Nodup ∧
    (∀ e ∈ (iterBlocks m T jd θ cs bs A).2, e.1 ∈ A ∧ e.2 ≤ V)
  | [], A, _ => by simp [iterBlocks]
  | Q :: bs, A, hQ => by
    have hQ0 := hQ Q List.mem_cons_self
    have hbs : ∀ Q ∈ bs, Q.1 ≤ V ∧ Q.2 ≤ V := fun Q' h => hQ Q' (List.mem_cons_of_mem _ h)
    have hg := greedy_mem m T jd A.length A Q.1 Q.2
    have hgn := greedy_nodup' m T jd A.length A Q.1 Q.2
    simp only [iterBlocks]
    split_ifs with h
    · set out := greedyRun m T jd A.length A Q.1 Q.2
      obtain ⟨i1, i2, i3, i4⟩ := ib_facts θ cs V bs
        (A.filter fun j => decide (j ∉ out.map Prod.fst)) hbs
      refine ⟨fun B hB => ?_, ?_, ?_, fun e he => ?_⟩
      · rcases List.mem_append.1 hB with hB | hB
        · obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
          exact chunk_coord jd cs V _ _ _ out hQ0.1 hQ0.2
            (fun e he => (hg e he).2.2.1.trans hQ0.2) B' hB'
        · exact i1 B hB
      · have := chunk_len_le jd cs out.length Q.1 Q.2 out
        simp only [List.length_append, List.length_map, List.length_cons]
        omega
      · rw [List.map_append, List.nodup_append]
        refine ⟨hgn, i3, fun a ha b hb => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
        have := (i4 e he).1
        rw [List.mem_filter] at this
        intro hab; subst hab
        simp only [decide_eq_true_eq] at this
        exact this.2 ha
      · rcases List.mem_append.1 he with he | he
        · have := hg e he
          exact ⟨this.1, by have h2 := this.2.2.1; simp only [finT] at h2; omega⟩
        · have := i4 e he
          exact ⟨List.mem_of_mem_filter this.1, this.2⟩
    · obtain ⟨i1, i2, i3, i4⟩ := ib_facts θ cs V bs A hbs
      refine ⟨fun B hB => ?_, ?_, i3, i4⟩
      · rcases List.mem_cons.1 hB with rfl | hB
        · exact hQ0
        · exact i1 B hB
      · simp only [List.length_cons]; omega
end facts
end CoordBoundaries.Throughput.StructCOR
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.StructCOR
abbrev encT : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev encJD : List (ℕ × ℕ × ℕ) ↪ List Bool := encList encT
abbrev encPar : Par ↪ List Bool := encPair encNat (encPair encNat encJD)
abbrev encE : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev encEL : List (ℕ × ℕ) ↪ List Bool := encList encE
section gen
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem jget_tp {jd : γ → List (ℕ × ℕ × ℕ)} {i : γ → ℕ}
    (hjd : ComputableTidilyInPolyTime jd enc encJD) (hi : ComputableTidilyInPolyTime i enc encNat) :
    ComputableTidilyInPolyTime (fun x => (jd x).getD (i x) (0, 0, 0)) enc encT :=
  ComputableTidilyInPolyTime.listGetD_binary _ hjd hi
@[fun_prop] theorem pj_tp {jd : γ → List (ℕ × ℕ × ℕ)} {i : γ → ℕ}
    (hjd : ComputableTidilyInPolyTime jd enc encJD) (hi : ComputableTidilyInPolyTime i enc encNat) :
    ComputableTidilyInPolyTime (fun x => pj (jd x) (i x)) enc encNat :=
  ComputableTidilyInPolyTime.fst' (jget_tp hjd hi)
@[fun_prop] theorem rj_tp {jd : γ → List (ℕ × ℕ × ℕ)} {i : γ → ℕ}
    (hjd : ComputableTidilyInPolyTime jd enc encJD) (hi : ComputableTidilyInPolyTime i enc encNat) :
    ComputableTidilyInPolyTime (fun x => rj (jd x) (i x)) enc encNat :=
  ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd' (jget_tp hjd hi))
@[fun_prop] theorem dj_tp {jd : γ → List (ℕ × ℕ × ℕ)} {i : γ → ℕ}
    (hjd : ComputableTidilyInPolyTime jd enc encJD) (hi : ComputableTidilyInPolyTime i enc encNat) :
    ComputableTidilyInPolyTime (fun x => dj (jd x) (i x)) enc encNat :=
  ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd' (jget_tp hjd hi))
@[fun_prop] theorem min_tp {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a enc encNat) (hb : ComputableTidilyInPolyTime b enc encNat) :
    ComputableTidilyInPolyTime (fun x => min (a x) (b x)) enc encNat := by
  have : (fun x => min (a x) (b x)) = fun x => if a x ≤ b x then a x else b x := by
    funext x; exact min_def _ _
  rw [this]
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' ha hb) ha hb
@[fun_prop] theorem one_tp : ComputableTidilyInPolyTime (fun _ : γ => (1 : ℕ)) enc encNat :=
  ComputableTidilyInPolyTime.const 1
@[fun_prop] theorem zero_tp : ComputableTidilyInPolyTime (fun _ : γ => (0 : ℕ)) enc encNat :=
  ComputableTidilyInPolyTime.const 0
@[fun_prop] theorem finT_tp {jd : γ → List (ℕ × ℕ × ℕ)} {e : γ → ℕ × ℕ}
    (hjd : ComputableTidilyInPolyTime jd enc encJD) (he : ComputableTidilyInPolyTime e enc encE) :
    ComputableTidilyInPolyTime (fun x => finT (jd x) (e x)) enc encNat := by
  unfold finT
  exact ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.snd' he)
    (pj_tp hjd (ComputableTidilyInPolyTime.fst' he))
end gen
abbrev EstIn := Par × ℕ × ℕ × ℕ
abbrev encEstIn : EstIn ↪ List Bool := encPair encPar (encPair encNat (encPair encNat encNat))
theorem est_tp : ComputableTidilyInPolyTime
    (fun x : EstIn => est x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) encEstIn (encOption encNat) := by
  have hm : ComputableTidilyInPolyTime (fun x : EstIn => x.1.1) encEstIn encNat := by fun_prop
  have hT : ComputableTidilyInPolyTime (fun x : EstIn => x.1.2.1) encEstIn encNat := by fun_prop
  have hjd : ComputableTidilyInPolyTime (fun x : EstIn => x.1.2.2) encEstIn encJD := by fun_prop
  have hj : ComputableTidilyInPolyTime (fun x : EstIn => x.2.1) encEstIn encNat := by fun_prop
  have hu : ComputableTidilyInPolyTime (fun x : EstIn => x.2.2.1) encEstIn encNat := by fun_prop
  have hb : ComputableTidilyInPolyTime (fun x : EstIn => x.2.2.2) encEstIn encNat := by fun_prop
  have hp := pj_tp hjd hj
  have hr := rj_tp hjd hj
  have hd := dj_tp hjd hj
  have hdiv := ComputableTidilyInPolyTime.binary_div' (ComputableTidilyInPolyTime.binary_sub' hu hr) hT
  have hwA : ComputableTidilyInPolyTime (fun x : EstIn => wA x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1)
      encEstIn encNat := min_tp hdiv (ComputableTidilyInPolyTime.binary_sub' hm one_tp)
  have hwB : ComputableTidilyInPolyTime (fun x : EstIn => wB x.1.2.1 x.1.2.2 x.2.1 x.2.2.1)
      encEstIn encNat :=
    ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_lt' hu hr) zero_tp
      (ComputableTidilyInPolyTime.binary_add' hdiv one_tp)
  have hAT := ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.binary_mul' hwA hT) hr
  have hATd := ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.binary_mul' hwA hT) hd
  have hup := ComputableTidilyInPolyTime.binary_add' hu hp
  have hBT := ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.binary_mul' hwB hT) hr
  have hBTd := ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.binary_mul' hwB hT) hd
  have hBTp := ComputableTidilyInPolyTime.binary_add' hBT hp
  have c1 : ComputableTidilyInPolyTime (fun x : EstIn =>
      decide (rj x.1.2.2 x.2.1 ≤ x.2.2.1 ∧ wA x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 < x.1.1 ∧
        wA x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 * x.1.2.1 + rj x.1.2.2 x.2.1 ≤ x.2.2.1 ∧
        x.2.2.1 + pj x.1.2.2 x.2.1 ≤ wA x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 * x.1.2.1 + dj x.1.2.2 x.2.1 ∧
        x.2.2.1 + pj x.1.2.2 x.2.1 ≤ x.2.2.2)) encEstIn encBool := by
    simp only [Bool.decide_and]
    exact ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_le' hr hu)
      (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_lt' hwA hm)
        (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_le' hAT hu)
          (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_le' hup hATd)
            (ComputableTidilyInPolyTime.binary_le' hup hb))))
  have c2 : ComputableTidilyInPolyTime (fun x : EstIn =>
      decide (wB x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 < x.1.1 ∧
        x.2.2.1 ≤ wB x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 * x.1.2.1 + rj x.1.2.2 x.2.1 ∧
        wB x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 * x.1.2.1 + rj x.1.2.2 x.2.1 + pj x.1.2.2 x.2.1 ≤
          wB x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 * x.1.2.1 + dj x.1.2.2 x.2.1 ∧
        wB x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 * x.1.2.1 + rj x.1.2.2 x.2.1 + pj x.1.2.2 x.2.1 ≤ x.2.2.2))
      encEstIn encBool := by
    simp only [Bool.decide_and]
    exact ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_lt' hwB hm)
      (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_le' hu hBT)
        (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_le' hBTp hBTd)
          (ComputableTidilyInPolyTime.binary_le' hBTp hb)))
  have s1 : ComputableTidilyInPolyTime (fun x : EstIn => some x.2.2.1) encEstIn (encOption encNat) :=
    (ComputableTidilyInPolyTime.optionSome encNat).comp hu
  have s2 : ComputableTidilyInPolyTime (fun x : EstIn =>
      some (wB x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 * x.1.2.1 + rj x.1.2.2 x.2.1)) encEstIn (encOption encNat) :=
    (ComputableTidilyInPolyTime.optionSome encNat).comp hBT
  have s3 : ComputableTidilyInPolyTime (fun _ : EstIn => (none : Option ℕ)) encEstIn (encOption encNat) :=
    ComputableTidilyInPolyTime.const none
  unfold est
  exact ComputableTidilyInPolyTime.ite_decide c1 s1 (ComputableTidilyInPolyTime.ite_decide c2 s2 s3)
theorem len_encNat (a : ℕ) : (encNat a).length = Nat.size a := by
  simp [Nat.size_eq_bits_len]
theorem sz_some {α : Type} (enc : α ↪ List Bool) (a : α) :
    (encOption enc (some a)).length = (enc a).length + 1 := by
  simp [encOption]
theorem sz_none {α : Type} (enc : α ↪ List Bool) : (encOption enc none).length = 0 := by
  simp [encOption]
theorem sz_E (e : ℕ × ℕ) : (encE e).length = 2 * Nat.size e.1 + 1 + Nat.size e.2 := by
  show (encPair encNat encNat e).length = _
  rw [length_encPair, len_encNat, len_encNat]
theorem sz_EL {l : List (ℕ × ℕ)} {V L : ℕ} (h : ∀ e ∈ l, Nat.size e.1 ≤ V ∧ Nat.size e.2 ≤ V)
    (hl : l.length ≤ L) : (encEL l).length ≤ L * (6 * V + 3) := by
  have h1 := length_encList_le encE l (b := 3 * V + 1) (fun e he => by
    rw [sz_E]; have := h e he; omega)
  calc (encEL l).length ≤ l.length * (2 * (3 * V + 1) + 1) := h1
    _ ≤ L * (6 * V + 3) := by rw [show 2 * (3 * V + 1) + 1 = 6 * V + 3 by ring]; exact Nat.mul_le_mul_right _ hl
theorem sz_NL {l : List ℕ} {V L : ℕ} (h : ∀ a ∈ l, Nat.size a ≤ V) (hl : l.length ≤ L) :
    (encList encNat l).length ≤ L * (2 * V + 1) := by
  have h1 := length_encList_le encNat l (b := V) (fun a ha => by rw [len_encNat]; exact h a ha)
  exact h1.trans (Nat.mul_le_mul_right _ hl)
theorem elem_le {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  have h1 := sum_length_le_length_encList enc l
  have h2 : (enc a).length ≤ (l.map fun a => (enc a).length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨a, h, rfl⟩)
  omega
theorem len_le_enc {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h
theorem size_add_le' (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ (Nat.size a) ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ (Nat.size b) ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_succ]; omega
theorem size_mul_le' (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem size_jget (jd : List (ℕ × ℕ × ℕ)) (i : ℕ) :
    Nat.size (pj jd i) ≤ (encJD jd).length ∧ Nat.size (rj jd i) ≤ (encJD jd).length ∧
      Nat.size (dj jd i) ≤ (encJD jd).length := by
  unfold pj rj dj
  by_cases h : i < jd.length
  · rw [List.getD_eq_getElem _ _ h]
    have h1 := elem_le encT (List.getElem_mem h)
    set t := jd[i]
    have h2 : (encT t).length = 2 * Nat.size t.1 + 1 + (2 * Nat.size t.2.1 + 1 + Nat.size t.2.2) := by
      show (encPair encNat (encPair encNat encNat) t).length = _
      rw [length_encPair, length_encPair, len_encNat, len_encNat, len_encNat]
    change (encT t).length ≤ (encJD jd).length at h1
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp
abbrev BIn := Par × List ℕ × ℕ × ℕ
abbrev encBIn : BIn ↪ List Bool := encPair encPar (encPair (encList encNat) (encPair encNat encNat))
theorem bIn_sizes (x : BIn) :
    (encPar x.1).length ≤ (encBIn x).length ∧ (encList encNat x.2.1).length ≤ (encBIn x).length ∧
    Nat.size x.2.2.1 ≤ (encBIn x).length ∧ Nat.size x.2.2.2 ≤ (encBIn x).length ∧
    (encJD x.1.2.2).length ≤ (encBIn x).length := by
  show (encPar x.1).length ≤ (encPair encPar (encPair (encList encNat) (encPair encNat encNat)) x).length ∧ _
  simp only [length_encPair, len_encNat]
  omega
theorem bStep_cases (P : Par) (u b : ℕ) (acc : Option (ℕ × ℕ)) (j : ℕ) :
    bStep P u b acc j = acc ∨ ∃ s, est P.1 P.2.1 P.2.2 j u b = some s ∧ bStep P u b acc j = some (j, s) := by
  unfold bStep
  cases h : est P.1 P.2.1 P.2.2 j u b with
  | none => left; rfl
  | some s =>
    cases acc with
    | none => right; exact ⟨s, rfl, rfl⟩
    | some z =>
      simp only [pickBetter]
      split_ifs
      · right; exact ⟨s, rfl, rfl⟩
      · left; rfl
theorem bStep_tp : ComputableTidilyInPolyTime
    (fun p : (BIn × Option (ℕ × ℕ)) × ℕ => bStep p.1.1.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2)
    (encPair (encPair encBIn (encOption encE)) encNat) (encOption encE) := by
  simp only [bStep_eq]
  have he : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ =>
      est p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.2 p.1.1.2.2.1 p.1.1.2.2.2)
      (encPair (encPair encBIn (encOption encE)) encNat) (encOption encNat) := by
    have hi : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ =>
        ((p.1.1.1 : Par), p.2, p.1.1.2.2.1, p.1.1.2.2.2))
        (encPair (encPair encBIn (encOption encE)) encNat) encEstIn := by fun_prop
    have h := est_tp.comp hi
    exact h
  have hs : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ =>
      (est p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.2 p.1.1.2.2.1 p.1.1.2.2.2).getD 0)
      (encPair (encPair encBIn (encOption encE)) encNat) encNat :=
    ComputableTidilyInPolyTime.optionGetDWithInput he zero_tp
  have hacc : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ => p.1.2)
      (encPair (encPair encBIn (encOption encE)) encNat) (encOption encE) := by fun_prop
  have hj : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ => p.2)
      (encPair (encPair encBIn (encOption encE)) encNat) encNat := by fun_prop
  have hjd : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ => p.1.1.1.2.2)
      (encPair (encPair encBIn (encOption encE)) encNat) encJD := by fun_prop
  have hy : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ =>
      (p.2, (est p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.2 p.1.1.2.2.1 p.1.1.2.2.2).getD 0))
      (encPair (encPair encBIn (encOption encE)) encNat) encE := hj.prod hs
  have hz : ComputableTidilyInPolyTime (fun p : (BIn × Option (ℕ × ℕ)) × ℕ => p.1.2.getD (0, 0))
      (encPair (encPair encBIn (encOption encE)) encNat) encE :=
    ComputableTidilyInPolyTime.optionGetDWithInput hacc (ComputableTidilyInPolyTime.const _)
  have hsy := (ComputableTidilyInPolyTime.optionSome encE).comp hy
  exact ComputableTidilyInPolyTime.cond (ComputableTidilyInPolyTime.optionIsSome he)
    (ComputableTidilyInPolyTime.cond (ComputableTidilyInPolyTime.optionIsSome hacc)
      (ComputableTidilyInPolyTime.ite_decide
        (ComputableTidilyInPolyTime.binary_lt' (finT_tp hjd hy) (finT_tp hjd hz)) hsy hacc) hsy) hacc
theorem best_tp : ComputableTidilyInPolyTime
    (fun x : BIn => best x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) encBIn (encOption encE) := by
  have e : (fun x : BIn => best x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) =
      fun x => x.2.1.reverse.foldl ((fun x acc j => bStep x.1 x.2.2.1 x.2.2.2 acc j) x) none := by
    funext x; exact best_eq_foldl x.1 x.2.1 x.2.2.1 x.2.2.2
  rw [e]
  refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat)
    (encL := encList encNat) (ComputableTidilyInPolyTime.const none)
    ⟨by fun_prop, bStep_tp, inferInstance, inferInstance⟩
    (growth := fun x => 3 * (encBIn x).length + 2)
    ⟨PolyBounded.of_forall_le 3 1 (fun x => by nlinarith), ?_⟩
  intro x acc j hj
  rcases bStep_cases x.1 x.2.2.1 x.2.2.2 acc j with h | ⟨s, hs, h⟩
  · rw [h]; omega
  · rw [h, sz_some, sz_E]
    have hs' := (est_spec _ _ _ hs).2.1
    have h1 := size_le_of_le (show s ≤ x.2.2.2 by omega)
    have h2 := elem_le encNat (List.mem_reverse.1 hj)
    rw [len_encNat] at h2
    obtain ⟨-, b2, -, b4, -⟩ := bIn_sizes x
    simp only
    omega
@[fun_prop] theorem best_tp' {γ : Type} {enc : γ ↪ List Bool} {P : γ → Par} {A : γ → List ℕ}
    {u b : γ → ℕ} (hP : ComputableTidilyInPolyTime P enc encPar)
    (hA : ComputableTidilyInPolyTime A enc (encList encNat))
    (hu : ComputableTidilyInPolyTime u enc encNat) (hb : ComputableTidilyInPolyTime b enc encNat) :
    ComputableTidilyInPolyTime (fun x => best (P x).1 (P x).2.1 (P x).2.2 (A x) (u x) (b x)) enc
      (encOption encE) := by
  have h := best_tp.comp (hP.prod (hA.prod (hu.prod hb)))
  exact h
abbrev encG : GSt ↪ List Bool := encPair (encList encNat) (encPair encNat (encPair encEL encBool))
abbrev encGP : (Par × ℕ) ↪ List Bool := encPair encPar encNat
theorem gStep_tp : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => gStep p.1 p.2)
    (encPair encGP encG) encG := by
  unfold gStep gStep2
  have ho : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt =>
      best p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1 p.2.2.1 p.1.2) (encPair encGP encG) (encOption encE) :=
    best_tp' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have he : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt =>
      (best p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1 p.2.2.1 p.1.2).getD (0, 0)) (encPair encGP encG) encE :=
    ComputableTidilyInPolyTime.optionGetDWithInput ho (ComputableTidilyInPolyTime.const _)
  have hst : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => p.2) (encPair encGP encG) encG := by
    fun_prop
  have hA : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => p.2.1) (encPair encGP encG)
      (encList encNat) := by fun_prop
  have hu : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => p.2.2.1) (encPair encGP encG)
      encNat := by fun_prop
  have hout : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => p.2.2.2.1) (encPair encGP encG)
      encEL := by fun_prop
  have hdone : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => p.2.2.2.2) (encPair encGP encG)
      encBool := by fun_prop
  have hjd : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => p.1.1.2.2) (encPair encGP encG)
      encJD := by fun_prop
  have htest' : ComputableTidilyInPolyTime (fun q : ((Par × ℕ) × GSt) × ℕ =>
      q.2 != ((best q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.1.2).getD (0, 0)).1)
      (encPair (encPair encGP encG) encNat) encBool := by
    simp only [bne]
    have h1 : ComputableTidilyInPolyTime (fun q : ((Par × ℕ) × GSt) × ℕ => q.2)
        (encPair (encPair encGP encG) encNat) encNat := by fun_prop
    have h2 := ComputableTidilyInPolyTime.fst' (he.comp
      (ComputableTidilyInPolyTime.fst (encPair encGP encG) encNat))
    exact ComputableTidilyInPolyTime.bool_not.comp (ComputableTidilyInPolyTime.beq h1 h2)
  have hfilt := ComputableTidilyInPolyTime.filterWithInput (list := fun p : (Par × ℕ) × GSt => p.2.1)
    (test := fun (p : (Par × ℕ) × GSt) (x : ℕ) =>
      x != ((best p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1 p.2.2.1 p.1.2).getD (0, 0)).1)
    hA htest'
  have hfin := finT_tp hjd he
  have happ : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt =>
      p.2.2.2.1 ++ [(best p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1 p.2.2.1 p.1.2).getD (0, 0)])
      (encPair encGP encG) encEL :=
    ComputableTidilyInPolyTime.listAppend' hout
      (ComputableTidilyInPolyTime.cons' he (ComputableTidilyInPolyTime.const []))
  have h4 : ComputableTidilyInPolyTime (fun _ : (Par × ℕ) × GSt => false) (encPair encGP encG) encBool :=
    ComputableTidilyInPolyTime.const false
  have hy := hfilt.prod (hfin.prod (happ.prod h4))
  have hn : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × GSt => (p.2.1, p.2.2.1, p.2.2.2.1, true))
      (encPair encGP encG) encG :=
    hA.prod (hu.prod (hout.prod (ComputableTidilyInPolyTime.const true)))
  exact ComputableTidilyInPolyTime.cond hdone hst
    (ComputableTidilyInPolyTime.cond (ComputableTidilyInPolyTime.optionIsSome ho) hy hn)
def GInv (x : BIn) (i : ℕ) (st : GSt) : Prop :=
  (∀ a ∈ st.1, a ∈ x.2.1) ∧ st.1.length ≤ x.2.1.length ∧ (st.2.1 = x.2.2.1 ∨ st.2.1 ≤ x.2.2.2) ∧
    (∀ e ∈ st.2.2.1, e.1 ∈ x.2.1 ∧ e.2 ≤ x.2.2.2) ∧ st.2.2.1.length ≤ i
theorem gInv_step (x : BIn) (i : ℕ) (st : GSt) (h : GInv x i st) :
    GInv x (i + 1) (gStep (x.1, x.2.2.2) st) := by
  obtain ⟨A, u, out, d⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  unfold gStep gStep2
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb : best x.1.1 x.1.2.1 x.1.2.2 A u x.2.2.2 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1, h2, h3, h4, Nat.le_succ_of_le h5⟩
    | some e =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      obtain ⟨b1, b2, -⟩ := (best_spec x.1.1 x.1.2.1 x.1.2.2 A u x.2.2.2).2 e hb
      have b3 := (est_spec _ _ _ b2).2.1
      refine ⟨fun a ha => h1 a (List.mem_of_mem_filter ha), ?_, Or.inr ?_, fun e' he' => ?_, ?_⟩
      · exact (List.length_filter_le _ _).trans h2
      · simp only [finT]; omega
      · rcases List.mem_append.1 he' with he' | he'
        · exact h4 e' he'
        · simp only [List.mem_singleton] at he'; subst he'; exact ⟨h1 _ b1, by omega⟩
      · simp only [List.length_append, List.length_singleton]; omega
  · simp only [↓reduceIte]; exact ⟨h1, h2, h3, h4, Nat.le_succ_of_le h5⟩
theorem gInv_size (x : BIn) (i : ℕ) (st : GSt) (hi : i ≤ x.2.1.length) (h : GInv x i st) :
    (encG st).length ≤ 100 * ((encBIn x).length + 1) ^ 2 := by
  obtain ⟨A, u, out, d⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  obtain ⟨-, s2, s3, s4, -⟩ := bIn_sizes x
  set N := (encBIn x).length
  have hL := len_le_enc encNat x.2.1
  have hel : ∀ a ∈ x.2.1, Nat.size a ≤ N := fun a ha => by
    have := elem_le encNat ha; rw [len_encNat] at this; omega
  have hA := sz_NL (V := N) (L := N) (fun a ha => hel a (h1 a ha)) (by omega)
  have hout := sz_EL (V := N) (L := N) (l := out) (fun e he => by
    have := h4 e he
    exact ⟨hel _ this.1, (size_le_of_le this.2).trans s4⟩) (by omega)
  have hu : Nat.size u ≤ N := by
    rcases h3 with h3 | h3
    · rw [h3]; exact s3
    · exact (size_le_of_le h3).trans s4
  have e : (encG (A, u, out, d)).length =
      2 * (encList encNat A).length + 1 + (2 * Nat.size u + 1 + (2 * (encEL out).length + 1 + 1)) := by
    show (encPair (encList encNat) (encPair encNat (encPair encEL encBool)) (A, u, out, d)).length = _
    rw [length_encPair, length_encPair, length_encPair, len_encNat]
    simp
  rw [e]
  nlinarith
theorem greedyP_tp : ComputableTidilyInPolyTime greedyP encBIn encEL := by
  have h := (ComputableTidilyInPolyTime.iterateWith_spec (encIn := encBIn) (encState := encG)
    (encPar := encGP) (par := fun x : BIn => (x.1, x.2.2.2)) (count := fun x : BIn => x.2.1.length)
    (init := fun x : BIn => ((x.2.1, x.2.2.1, [], false) : GSt)) (step := gStep)
    (by fun_prop) (by fun_prop) (by fun_prop) gStep_tp GInv
    (fun x => ⟨fun a ha => ha, le_rfl, Or.inl rfl, by simp, by simp⟩)
    (fun x i st _ h => gInv_step x i st h)
    (size := fun x => 100 * ((encBIn x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 100 2 (fun _ => le_rfl))
    (fun x i st hi h => gInv_size x i st hi h)).1
  have h2 := ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd'
    (ComputableTidilyInPolyTime.snd' h))
  exact h2
@[fun_prop] theorem greedyP_tp' {γ : Type} {enc : γ ↪ List Bool} {P : γ → Par} {A : γ → List ℕ}
    {u b : γ → ℕ} (hP : ComputableTidilyInPolyTime P enc encPar)
    (hA : ComputableTidilyInPolyTime A enc (encList encNat))
    (hu : ComputableTidilyInPolyTime u enc encNat) (hb : ComputableTidilyInPolyTime b enc encNat) :
    ComputableTidilyInPolyTime (fun x => greedyP (P x, A x, u x, b x)) enc encEL := by
  have h := greedyP_tp.comp (hP.prod (hA.prod (hu.prod hb)))
  exact h
end CoordBoundaries.Throughput.StructCOR
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.StructCOR
abbrev CIn := List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × List (ℕ × ℕ)
abbrev encCIn : CIn ↪ List Bool := encPair encJD (encPair encNat (encPair encNat (encPair encNat encEL)))
abbrev encC : CSt ↪ List Bool := encPair encNat (encPair encEL (encPair encEL encBool))
abbrev encCP : (List (ℕ × ℕ × ℕ) × ℕ) ↪ List Bool := encPair encJD encNat
theorem cStep_tp : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => cStep p.1 p.2)
    (encPair encCP encC) encC := by
  unfold cStep
  have hst : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.2)
      (encPair encCP encC) encC := by fun_prop
  have hc : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.2.1)
      (encPair encCP encC) encNat := by fun_prop
  have hr : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.2.2.1)
      (encPair encCP encC) encEL := by fun_prop
  have ha : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.2.2.2.1)
      (encPair encCP encC) encEL := by fun_prop
  have hd : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.2.2.2.2)
      (encPair encCP encC) encBool := by fun_prop
  have hjd : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.1.1)
      (encPair encCP encC) encJD := by fun_prop
  have hcs : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.1.2)
      (encPair encCP encC) encNat := by fun_prop
  have hlenu : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.2.2.1.length)
      (encPair encCP encC) encUnary := (ComputableTidilyInPolyTime.length_list encE).comp hr
  have hlen : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => p.2.2.1.length)
      (encPair encCP encC) encNat := ComputableTidilyInPolyTime.unary_to_binary.comp hlenu
  have hcond : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt =>
      decide (p.1.2 < p.2.2.1.length) && decide (0 < p.1.2)) (encPair encCP encC) encBool :=
    ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_lt' hcs hlen)
      (ComputableTidilyInPolyTime.binary_lt' zero_tp hcs)
  have hget : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt =>
      p.2.2.1.getD (p.1.2 - 1) (0, 0)) (encPair encCP encC) encE :=
    ComputableTidilyInPolyTime.listGetD_binary _ hr (ComputableTidilyInPolyTime.binary_sub' hcs one_tp)
  have ht := finT_tp hjd hget
  have hmin : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt =>
      min p.2.2.1.length p.1.2) (encPair encCP encC) encUnary :=
    ComputableInPolyTime.binary_min_unary.tidy.comp (hlenu.prod hcs)
  have hdrop := ComputableTidilyInPolyTime.listDropWithInput hr hmin
  have happ : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × CSt =>
      p.2.2.2.1 ++ [(p.2.1, finT p.1.1 (p.2.2.1.getD (p.1.2 - 1) (0, 0)))]) (encPair encCP encC) encEL :=
    ComputableTidilyInPolyTime.listAppend' ha
      (ComputableTidilyInPolyTime.cons' (hc.prod ht) (ComputableTidilyInPolyTime.const []))
  have h4 : ComputableTidilyInPolyTime (fun _ : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => false)
      (encPair encCP encC) encBool := ComputableTidilyInPolyTime.const false
  have h5 : ComputableTidilyInPolyTime (fun _ : (List (ℕ × ℕ × ℕ) × ℕ) × CSt => true)
      (encPair encCP encC) encBool := ComputableTidilyInPolyTime.const true
  have hy := ht.prod (hdrop.prod (happ.prod h4))
  have hn := hc.prod (hr.prod (ha.prod h5))
  exact ComputableTidilyInPolyTime.cond hd hst (ComputableTidilyInPolyTime.cond hcond hy hn)
def CGood (x : CIn) (v : ℕ) : Prop := v = x.2.2.1 ∨ ∃ e ∈ x.2.2.2.2, v = finT x.1 e
def CInv (x : CIn) (i : ℕ) (st : CSt) : Prop :=
  CGood x st.1 ∧ (∃ n, st.2.1 = x.2.2.2.2.drop n) ∧ (∀ p ∈ st.2.2.1, CGood x p.1 ∧ CGood x p.2) ∧
    st.2.2.1.length ≤ i
theorem cInv_step (x : CIn) (i : ℕ) (st : CSt) (h : CInv x i st) :
    CInv x (i + 1) (cStep (x.1, x.2.1) st) := by
  obtain ⟨c, r, a, d⟩ := st
  obtain ⟨h1, ⟨n, h2⟩, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h2
  unfold cStep
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hmem : (x.2.2.2.2.drop n).getD (x.2.1 - 1) (0, 0) ∈ x.2.2.2.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_of_mem_drop (List.getElem_mem _)
      have hg : CGood x (finT x.1 ((x.2.2.2.2.drop n).getD (x.2.1 - 1) (0, 0))) :=
        Or.inr ⟨_, hmem, rfl⟩
      refine ⟨hg, ⟨n + min (x.2.2.2.2.drop n).length x.2.1, ?_⟩, fun p hp => ?_, ?_⟩
      · simp only; rw [List.drop_drop]
      · rcases List.mem_append.1 hp with hp | hp
        · exact h3 p hp
        · simp only [List.mem_singleton] at hp; subst hp; exact ⟨h1, hg⟩
      · simp only [List.length_append, List.length_singleton]; omega
    · exact ⟨h1, ⟨n, rfl⟩, h3, Nat.le_succ_of_le h4⟩
  · simp only [↓reduceIte]; exact ⟨h1, ⟨n, rfl⟩, h3, Nat.le_succ_of_le h4⟩
theorem cIn_sizes (x : CIn) :
    (encJD x.1).length ≤ (encCIn x).length ∧ Nat.size x.2.2.1 ≤ (encCIn x).length ∧
      Nat.size x.2.2.2.1 ≤ (encCIn x).length ∧ (encEL x.2.2.2.2).length ≤ (encCIn x).length := by
  show (encJD x.1).length ≤ (encPair encJD (encPair encNat (encPair encNat (encPair encNat encEL))) x).length ∧ _
  simp only [length_encPair, len_encNat]
  omega
theorem cGood_size (x : CIn) {v : ℕ} (h : CGood x v) : Nat.size v ≤ 2 * (encCIn x).length + 1 := by
  obtain ⟨s1, s2, -, s4⟩ := cIn_sizes x
  rcases h with rfl | ⟨e, he, rfl⟩
  · omega
  · unfold finT
    have h1 := size_add_le' e.2 (pj x.1 e.1)
    have h2 := (size_jget x.1 e.1).1
    have h3 := elem_le encE he
    rw [sz_E] at h3
    change _ ≤ (encEL x.2.2.2.2).length at h3
    omega
theorem cInv_size (x : CIn) (i : ℕ) (st : CSt) (hi : i ≤ x.2.2.2.2.length) (h : CInv x i st) :
    (encC st).length ≤ 100 * ((encCIn x).length + 1) ^ 2 := by
  obtain ⟨c, r, a, d⟩ := st
  obtain ⟨h1, ⟨n, h2⟩, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  obtain ⟨-, -, -, s4⟩ := cIn_sizes x
  set N := (encCIn x).length
  have hL := len_le_enc encE x.2.2.2.2
  have hr : (encEL r).length ≤ N := by
    rw [h2]; exact (length_encList_sublist encE (List.drop_sublist n _)).trans s4
  have ha := sz_EL (V := 2 * N + 1) (L := N) (l := a)
    (fun p hp => ⟨cGood_size x (h3 p hp).1, cGood_size x (h3 p hp).2⟩) (by change _ ≤ (encEL _).length at hL; omega)
  have hc := cGood_size x h1
  have e : (encC (c, r, a, d)).length =
      2 * Nat.size c + 1 + (2 * (encEL r).length + 1 + (2 * (encEL a).length + 1 + 1)) := by
    show (encPair encNat (encPair encEL (encPair encEL encBool)) (c, r, a, d)).length = _
    rw [length_encPair, length_encPair, length_encPair, len_encNat]
    simp
  rw [e]
  nlinarith
theorem cIter_tp : ComputableTidilyInPolyTime (fun x : CIn =>
    (cStep (x.1, x.2.1))^[x.2.2.2.2.length] (x.2.2.1, x.2.2.2.2, [], false)) encCIn encC :=
  (ComputableTidilyInPolyTime.iterateWith_spec (encIn := encCIn) (encState := encC)
    (encPar := encCP) (par := fun x : CIn => (x.1, x.2.1)) (count := fun x : CIn => x.2.2.2.2.length)
    (init := fun x : CIn => ((x.2.2.1, x.2.2.2.2, [], false) : CSt)) (step := cStep)
    (by fun_prop) (by fun_prop) (by fun_prop) cStep_tp CInv
    (fun x => ⟨Or.inl rfl, ⟨0, rfl⟩, by simp, by simp⟩)
    (fun x i st _ h => cInv_step x i st h)
    (size := fun x => 100 * ((encCIn x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 100 2 (fun _ => le_rfl))
    (fun x i st hi h => cInv_size x i st hi h)).1
theorem chunkP_tp : ComputableTidilyInPolyTime chunkP encCIn encEL := by
  have h := cIter_tp
  have hc' : ComputableTidilyInPolyTime (fun x : CIn => x.2.2.2.1) encCIn encNat := by fun_prop
  have h1 := ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd'
    (ComputableTidilyInPolyTime.snd' h))
  have h2 := ComputableTidilyInPolyTime.fst' h
  have h3 := ComputableTidilyInPolyTime.listAppend' h1
    (ComputableTidilyInPolyTime.cons' (h2.prod hc') (ComputableTidilyInPolyTime.const []))
  exact h3
@[fun_prop] theorem chunkP_tp' {γ : Type} {enc : γ ↪ List Bool} {jd : γ → List (ℕ × ℕ × ℕ)}
    {cs c c' : γ → ℕ} {out : γ → List (ℕ × ℕ)} (hjd : ComputableTidilyInPolyTime jd enc encJD)
    (hcs : ComputableTidilyInPolyTime cs enc encNat) (hc : ComputableTidilyInPolyTime c enc encNat)
    (hc' : ComputableTidilyInPolyTime c' enc encNat) (hout : ComputableTidilyInPolyTime out enc encEL) :
    ComputableTidilyInPolyTime (fun x => chunkP (jd x, cs x, c x, c' x, out x)) enc encEL := by
  have h := chunkP_tp.comp (hjd.prod (hcs.prod (hc.prod (hc'.prod hout))))
  exact h
abbrev encTB : List ((ℕ × ℕ) × Bool) ↪ List Bool := encList (encPair encE encBool)
abbrev encI : ISt ↪ List Bool := encPair (encList encNat) (encPair encTB encEL)
abbrev encR : (Par × ℕ × ℕ) ↪ List Bool := encPair encPar (encPair encNat encNat)
abbrev IbIn := (Par × ℕ × ℕ) × List (ℕ × ℕ) × List ℕ
abbrev encIbIn : IbIn ↪ List Bool := encPair encR (encPair encEL (encList encNat))
abbrev SIn := ((Par × ℕ × ℕ) × ISt) × (ℕ × ℕ)
abbrev encSIn : SIn ↪ List Bool := encPair (encPair encR encI) encE
theorem ibStep_tp : ComputableTidilyInPolyTime (fun p : SIn => ibStep p.1.1 p.1.2 p.2) encSIn encI := by
  unfold ibStep ibStep2
  have hout : ComputableTidilyInPolyTime (fun p : SIn => greedyP (p.1.1.1, p.1.2.1, p.2.1, p.2.2))
      encSIn encEL := greedyP_tp' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hθ : ComputableTidilyInPolyTime (fun p : SIn => p.1.1.2.1) encSIn encNat := by fun_prop
  have hcs : ComputableTidilyInPolyTime (fun p : SIn => p.1.1.2.2) encSIn encNat := by fun_prop
  have hjd : ComputableTidilyInPolyTime (fun p : SIn => p.1.1.1.2.2) encSIn encJD := by fun_prop
  have hA : ComputableTidilyInPolyTime (fun p : SIn => p.1.2.1) encSIn (encList encNat) := by fun_prop
  have hTB : ComputableTidilyInPolyTime (fun p : SIn => p.1.2.2.1) encSIn encTB := by fun_prop
  have hS : ComputableTidilyInPolyTime (fun p : SIn => p.1.2.2.2) encSIn encEL := by fun_prop
  have hQ : ComputableTidilyInPolyTime (fun p : SIn => p.2) encSIn encE := by fun_prop
  have hQ1 : ComputableTidilyInPolyTime (fun p : SIn => p.2.1) encSIn encNat := by fun_prop
  have hQ2 : ComputableTidilyInPolyTime (fun p : SIn => p.2.2) encSIn encNat := by fun_prop
  have hlen : ComputableTidilyInPolyTime (fun p : SIn => (greedyP (p.1.1.1, p.1.2.1, p.2.1, p.2.2)).length)
      encSIn encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp ((ComputableTidilyInPolyTime.length_list encE).comp hout)
  have hcond := ComputableTidilyInPolyTime.binary_lt' hθ hlen
  have hfst : ComputableTidilyInPolyTime (fun l : List (ℕ × ℕ) => l.map Prod.fst) encEL (encList encNat) :=
    ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.fst encNat encNat)
  have htest : ComputableTidilyInPolyTime (fun q : SIn × ℕ =>
      decide (q.2 ∉ (greedyP (q.1.1.1.1, q.1.1.2.1, q.1.2.1, q.1.2.2)).map Prod.fst))
      (encPair encSIn encNat) encBool := by
    have ho : ComputableTidilyInPolyTime (fun q : SIn × ℕ => greedyP (q.1.1.1.1, q.1.1.2.1, q.1.2.1, q.1.2.2))
        (encPair encSIn encNat) encEL := greedyP_tp' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have hv : ComputableTidilyInPolyTime (fun q : SIn × ℕ => q.2) (encPair encSIn encNat) encNat := by
      fun_prop
    exact ComputableTidilyInPolyTime.decide_not (ComputableTidilyInPolyTime.decide_mem (hfst.comp ho) hv)
  have hfilt := ComputableTidilyInPolyTime.filterWithInput (list := fun p : SIn => p.1.2.1)
    (test := fun (p : SIn) (j : ℕ) => decide (j ∉ (greedyP (p.1.1.1, p.1.2.1, p.2.1, p.2.2)).map Prod.fst))
    hA htest
  have hch : ComputableTidilyInPolyTime (fun p : SIn =>
      chunkP (p.1.1.1.2.2, p.1.1.2.2, p.2.1, p.2.2, greedyP (p.1.1.1, p.1.2.1, p.2.1, p.2.2))) encSIn encEL :=
    chunkP_tp' hjd hcs hQ1 hQ2 hout
  have htag : ComputableTidilyInPolyTime (fun l : List (ℕ × ℕ) => l.map (fun B => (B, true))) encEL encTB :=
    ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.id'.prod (ComputableTidilyInPolyTime.const true))
  have hy := hfilt.prod ((ComputableTidilyInPolyTime.listAppend' hTB (htag.comp hch)).prod
    (ComputableTidilyInPolyTime.listAppend' hS hout))
  have hQf : ComputableTidilyInPolyTime (fun p : SIn => (p.2, false)) encSIn (encPair encE encBool) :=
    hQ.prod (ComputableTidilyInPolyTime.const false)
  have hn := hA.prod ((ComputableTidilyInPolyTime.listAppend' hTB
    (ComputableTidilyInPolyTime.cons' hQf (ComputableTidilyInPolyTime.const []))).prod hS)
  exact ComputableTidilyInPolyTime.cond hcond hy hn
theorem sz_TB {l : List ((ℕ × ℕ) × Bool)} {V L : ℕ}
    (h : ∀ B ∈ l, Nat.size B.1.1 ≤ V ∧ Nat.size B.1.2 ≤ V) (hl : l.length ≤ L) :
    (encTB l).length ≤ L * (12 * V + 9) := by
  have h1 := length_encList_le (encPair encE encBool) l (b := 6 * V + 4) (fun B hB => by
    rw [length_encPair, sz_E]
    have := h B hB
    have h2 : (encBool B.2).length = 1 := by simp
    omega)
  calc (encTB l).length ≤ l.length * (2 * (6 * V + 4) + 1) := h1
    _ ≤ L * (12 * V + 9) := by
      rw [show 2 * (6 * V + 4) + 1 = 12 * V + 9 by ring]; exact Nat.mul_le_mul_right _ hl
def IInv (x : IbIn) (cons : List (ℕ × ℕ)) (st : ISt) : Prop :=
  (∀ a ∈ st.1, a ∈ x.2.2) ∧ st.1.length ≤ x.2.2.length ∧
    (∀ B ∈ st.2.1, ∃ Q ∈ x.2.1, B.1.1 ≤ Q.1 + Q.2 ∧ B.1.2 ≤ Q.1 + Q.2) ∧
    st.2.1.length ≤ cons.length * (x.2.2.length + 1) ∧
    (∀ e ∈ st.2.2, e.1 ∈ x.2.2 ∧ ∃ Q ∈ x.2.1, e.2 ≤ Q.2) ∧
    st.2.2.length ≤ cons.length * x.2.2.length
theorem iInv_step (x : IbIn) (cons : List (ℕ × ℕ)) (st : ISt) (Q : ℕ × ℕ) (hQ : Q ∈ x.2.1)
    (h : IInv x cons st) : IInv x (cons ++ [Q]) (ibStep x.1 st Q) := by
  obtain ⟨A, TB, S⟩ := st
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  have hg := greedy_mem x.1.1.1 x.1.1.2.1 x.1.1.2.2 A.length A Q.1 Q.2
  have hgl := greedy_len_le x.1.1.1 x.1.1.2.1 x.1.1.2.2 A.length A Q.1 Q.2
  unfold ibStep ibStep2
  rw [greedyP_eq]
  split_ifs with hc
  · rw [chunkP_eq]
    set out := greedyRun x.1.1.1 x.1.1.2.1 x.1.1.2.2 A.length A Q.1 Q.2
    have hcl := chunk_len_le x.1.1.2.2 x.1.2.2 out.length Q.1 Q.2 out
    have hcc := chunk_coord x.1.1.2.2 x.1.2.2 (Q.1 + Q.2) out.length Q.1 Q.2 out (by omega) (by omega)
      (fun e he => by have := (hg e he).2.2.1; omega)
    refine ⟨fun a ha => h1 a (List.mem_of_mem_filter ha), (List.length_filter_le _ _).trans h2,
      fun B hB => ?_, ?_, fun e he => ?_, ?_⟩
    · rcases List.mem_append.1 hB with hB | hB
      · exact h3 B hB
      · obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
        exact ⟨Q, hQ, hcc B' hB'⟩
    · simp only [List.length_append, List.length_map, List.length_singleton, Nat.add_mul, Nat.one_mul]
      have : out.length + 1 ≤ x.2.2.length + 1 := by omega
      nlinarith
    · rcases List.mem_append.1 he with he | he
      · exact h5 e he
      · have := hg e he
        exact ⟨h1 _ this.1, Q, hQ, by have h7 := this.2.2.1; simp only [finT] at h7; omega⟩
    · simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      have : out.length ≤ x.2.2.length := by omega
      nlinarith
  · refine ⟨h1, h2, fun B hB => ?_, ?_, h5, ?_⟩
    · rcases List.mem_append.1 hB with hB | hB
      · exact h3 B hB
      · simp only [List.mem_singleton] at hB; subst hB; exact ⟨Q, hQ, by simp only; omega, by simp only; omega⟩
    · simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; nlinarith
    · simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; nlinarith
theorem ibIn_sizes (x : IbIn) :
    (encEL x.2.1).length ≤ (encIbIn x).length ∧ (encList encNat x.2.2).length ≤ (encIbIn x).length := by
  show (encEL x.2.1).length ≤ (encPair encR (encPair encEL (encList encNat)) x).length ∧ _
  simp only [length_encPair]
  omega
theorem iInv_size (x : IbIn) (cons : List (ℕ × ℕ)) (st : ISt) (hc : cons <+: x.2.1) (h : IInv x cons st) :
    (encI st).length ≤ 100 * ((encIbIn x).length + 1) ^ 3 := by
  obtain ⟨A, TB, S⟩ := st
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  obtain ⟨s1, s2⟩ := ibIn_sizes x
  set N := (encIbIn x).length
  have hL0 := len_le_enc encNat x.2.2
  have hLb := len_le_enc encE x.2.1
  have hcl := hc.length_le
  change _ ≤ (encEL x.2.1).length at hLb
  have hel : ∀ a ∈ x.2.2, Nat.size a ≤ N := fun a ha => by
    have := elem_le encNat ha; rw [len_encNat] at this; omega
  have hQ : ∀ Q ∈ x.2.1, Nat.size (Q.1 + Q.2) ≤ N ∧ Nat.size Q.2 ≤ N := fun Q hQ => by
    have := elem_le encE hQ
    rw [sz_E] at this
    change _ ≤ (encEL x.2.1).length at this
    have := size_add_le' Q.1 Q.2
    omega
  have hA := sz_NL (V := N) (L := N) (fun a ha => hel a (h1 a ha)) (by omega)
  have hTB := sz_TB (V := N) (L := N * (N + 1)) (l := TB) (fun B hB => by
    obtain ⟨Q, hQm, b1, b2⟩ := h3 B hB
    exact ⟨(size_le_of_le b1).trans (hQ Q hQm).1, (size_le_of_le b2).trans (hQ Q hQm).1⟩)
    (h4.trans (Nat.mul_le_mul (by omega) (by omega)))
  have hS := sz_EL (V := N) (L := N * N) (l := S) (fun e he => by
    obtain ⟨b1, Q, hQm, b2⟩ := h5 e he
    exact ⟨hel _ b1, (size_le_of_le b2).trans (hQ Q hQm).2⟩)
    (h6.trans (Nat.mul_le_mul (by omega) (by omega)))
  have e : (encI (A, TB, S)).length =
      2 * (encList encNat A).length + 1 + (2 * (encTB TB).length + 1 + (encEL S).length) := by
    show (encPair (encList encNat) (encPair encTB encEL) (A, TB, S)).length = _
    rw [length_encPair, length_encPair]
  rw [e]
  have k1 : N * (2 * N + 1) ≤ 3 * (N + 1) ^ 3 := by nlinarith
  have k2 : N * (N + 1) * (12 * N + 9) ≤ 12 * (N + 1) ^ 3 := by nlinarith
  have k3 : N * N * (6 * N + 3) ≤ 6 * (N + 1) ^ 3 := by nlinarith
  have k4 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega
theorem ibP_tp : ComputableTidilyInPolyTime ibP encIbIn (encPair encTB encEL) := by
  have h := (ComputableTidilyInPolyTime.foldlWith_spec (encIn := encIbIn) (encB := encI) (encP := encR)
    (encA := encE) (encL := encEL)
    (par := fun x : IbIn => x.1) (list := fun x : IbIn => x.2.1)
    (init := fun x : IbIn => ((x.2.2, [], []) : ISt)) (step := ibStep)
    (by fun_prop) (by fun_prop) (by fun_prop) ibStep_tp IInv
    (fun x => ⟨fun a ha => ha, le_rfl, by simp, by simp, by simp, by simp⟩)
    (fun x cons st Q hp h => iInv_step x cons st Q (hp.subset (by simp)) h)
    (size := fun x => 100 * ((encIbIn x).length + 1) ^ 3)
    (PolyBounded.of_forall_le 100 3 (fun _ => le_rfl))
    (fun x cons st hc h => iInv_size x cons st hc h)).1
  have h1 := ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd' h)
  have h2 := ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd' h)
  have h3 := h1.prod h2
  exact h3
end CoordBoundaries.Throughput.StructCOR
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.StructCOR
abbrev encSS : SSt ↪ List Bool := encPair encUnary (encPair encEL encEL)
abbrev encSP : (Par × ℕ) ↪ List Bool := encPair encPar encNat
abbrev StIn := Par × ℕ × ℕ
abbrev encStIn : StIn ↪ List Bool := encPair encPar (encPair encNat encUnary)
@[fun_prop] theorem ibP_tp' {γ : Type} {enc : γ ↪ List Bool} {R : γ → Par × ℕ × ℕ}
    {bs : γ → List (ℕ × ℕ)} {A : γ → List ℕ} (hR : ComputableTidilyInPolyTime R enc encR)
    (hbs : ComputableTidilyInPolyTime bs enc encEL) (hA : ComputableTidilyInPolyTime A enc (encList encNat)) :
    ComputableTidilyInPolyTime (fun x => ibP (R x, bs x, A x)) enc (encPair encTB encEL) := by
  have h := ibP_tp.comp (hR.prod (hbs.prod hA))
  exact h
theorem sStep_tp : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => sStep p.1 p.2)
    (encPair encSP encSS) encSS := by
  unfold sStep sStep2 thr csz
  have hi : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => p.2.1) (encPair encSP encSS) encUnary := by
    fun_prop
  have hk : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => p.1.2) (encPair encSP encSS) encNat := by
    fun_prop
  have hP : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => p.1.1) (encPair encSP encSS) encPar := by
    fun_prop
  have hC : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => p.2.2.1) (encPair encSP encSS) encEL := by
    fun_prop
  have hS : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => p.2.2.2) (encPair encSP encSS) encEL := by
    fun_prop
  have hi1 : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => p.2.1 + 1) (encPair encSP encSS) encUnary :=
    ComputableTidilyInPolyTime.unary_add.comp (hi.prod (ComputableTidilyInPolyTime.const 1))
  have hi3 : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt => p.2.1 + 1 + 2) (encPair encSP encSS)
      encUnary := ComputableTidilyInPolyTime.unary_add.comp (hi1.prod (ComputableTidilyInPolyTime.const 2))
  have hpow := ComputableTidilyInPolyTime.binary_pow' hk hi3
  have hthr : ComputableTidilyInPolyTime (fun p : (Par × ℕ) × SSt =>
      if p.2.1 + 1 = 1 then 0 else p.1.2 ^ (p.2.1 + 1 + 2)) (encPair encSP encSS) encNat :=
    ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.decide_eq' hi1 (ComputableTidilyInPolyTime.const 1)) zero_tp hpow
  have hfst : ComputableTidilyInPolyTime (fun l : List (ℕ × ℕ) => l.map Prod.fst) encEL (encList encNat) :=
    ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.fst encNat encNat)
  have hr := ibP_tp' (hP.prod (hthr.prod hpow)) hC (hfst.comp hS)
  have hfst2 : ComputableTidilyInPolyTime (fun l : List ((ℕ × ℕ) × Bool) => l.map Prod.fst) encTB encEL :=
    ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.fst encE encBool)
  have h := hi1.prod ((hfst2.comp (ComputableTidilyInPolyTime.fst' hr)).prod
    (ComputableTidilyInPolyTime.snd' hr))
  exact h
def SInv (x : StIn) (i : ℕ) (st : SSt) : Prop :=
  st.1 = i ∧ (∀ B ∈ st.2.1, B.1 ≤ x.1.1 * x.1.2.1 ∧ B.2 ≤ x.1.1 * x.1.2.1) ∧
    st.2.1.length ≤ 1 + i * x.1.2.2.length ∧
    (∀ e ∈ st.2.2, e.1 < x.1.2.2.length ∧ e.2 ≤ x.1.1 * x.1.2.1) ∧ st.2.2.length ≤ x.1.2.2.length
theorem sInv_step (x : StIn) (i : ℕ) (st : SSt) (h : SInv x i st) :
    SInv x (i + 1) (sStep (x.1, x.2.1) st) := by
  obtain ⟨j, C, S⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  subst h1
  unfold sStep sStep2
  rw [ibP_eq]
  simp only
  obtain ⟨i1, i2, i3, i4⟩ := ib_facts x.1.1 x.1.2.1 x.1.2.2 (thr x.2.1 (j + 1)) (csz x.2.1 (j + 1))
    (x.1.1 * x.1.2.1) C (S.map Prod.fst) h2
  set r := iterBlocks x.1.1 x.1.2.1 x.1.2.2 (thr x.2.1 (j + 1)) (csz x.2.1 (j + 1)) C (S.map Prod.fst)
  have hlt : ∀ e ∈ r.2, e.1 < x.1.2.2.length := fun e he => by
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 (i4 e he).1
    rw [← hae]; exact (h4 a ha).1
  have hlen : r.2.length ≤ x.1.2.2.length := by
    have := i3.length_le_of_subset (l₂ := List.range x.1.2.2.length) (fun a ha => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact List.mem_range.2 (hlt e he))
    simpa using this
  refine ⟨rfl, fun B hB => ?_, ?_, fun e he => ⟨hlt e he, (i4 e he).2⟩, hlen⟩
  · obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
    exact i1 B' hB'
  · simp only [List.length_map]
    have : 1 + (j + 1) * x.1.2.2.length = 1 + j * x.1.2.2.length + x.1.2.2.length := by ring
    omega
theorem stIn_sizes (x : StIn) :
    Nat.size (x.1.1 * x.1.2.1) ≤ (encStIn x).length ∧ x.1.2.2.length ≤ (encStIn x).length ∧
      x.2.2 ≤ (encStIn x).length := by
  have h1 := size_mul_le' x.1.1 x.1.2.1
  have h2 := len_le_enc encT x.1.2.2
  have e : (encStIn x).length = 2 * (2 * Nat.size x.1.1 + 1 + (2 * Nat.size x.1.2.1 + 1 +
      (encJD x.1.2.2).length)) + 1 + (2 * Nat.size x.2.1 + 1 + x.2.2) := by
    show (encPair encPar (encPair encNat encUnary) x).length = _
    simp only [encPar, length_encPair, len_encNat, encUnary_apply, List.length_replicate]
  change _ ≤ (encJD x.1.2.2).length at h2
  omega
theorem sInv_size (x : StIn) (i : ℕ) (st : SSt) (hi : i ≤ x.2.2) (h : SInv x i st) :
    (encSS st).length ≤ 100 * ((encStIn x).length + 1) ^ 3 := by
  obtain ⟨j, C, S⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  subst h1
  obtain ⟨s1, s2, s3⟩ := stIn_sizes x
  set N := (encStIn x).length
  have hC := sz_EL (V := N) (L := 1 + N * N) (l := C) (fun B hB =>
    ⟨(size_le_of_le (h2 B hB).1).trans s1, (size_le_of_le (h2 B hB).2).trans s1⟩)
    (h3.trans (by nlinarith))
  have hn : Nat.size x.1.2.2.length ≤ N := (Nat.size_le_size (Nat.le_refl _)).trans
    ((Nat.size_le.2 (Nat.lt_two_pow_self)).trans s2)
  have hS := sz_EL (V := N) (L := N) (l := S) (fun e he =>
    ⟨(size_le_of_le (h4 e he).1.le).trans hn, (size_le_of_le (h4 e he).2).trans s1⟩) (h5.trans s2)
  have e : (encSS (j, C, S)).length = 2 * j + 1 + (2 * (encEL C).length + 1 + (encEL S).length) := by
    show (encPair encUnary (encPair encEL encEL) (j, C, S)).length = _
    simp only [length_encPair, encUnary_apply, List.length_replicate]
  rw [e]
  have k1 : (1 + N * N) * (6 * N + 3) ≤ 9 * (N + 1) ^ 3 := by nlinarith
  have k2 : N * (6 * N + 3) ≤ 9 * (N + 1) ^ 3 := by nlinarith
  have k4 : N + 1 ≤ (N + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega
theorem statesP_tp : ComputableTidilyInPolyTime statesP encStIn (encPair encEL encEL) := by
  have h := (ComputableTidilyInPolyTime.iterateWith_spec (encIn := encStIn) (encState := encSS)
    (encPar := encSP) (par := fun x : StIn => (x.1, x.2.1)) (count := fun x : StIn => x.2.2)
    (init := fun x : StIn => sInit x.1) (step := sStep)
    (by fun_prop) (by fun_prop) ?_ sStep_tp SInv
    (fun x => ⟨rfl, by simp [sInit], by simp [sInit], by simp [sInit], by simp [sInit]⟩)
    (fun x i st _ h => sInv_step x i st h)
    (size := fun x => 100 * ((encStIn x).length + 1) ^ 3)
    (PolyBounded.of_forall_le 100 3 (fun _ => le_rfl))
    (fun x i st hi h => sInv_size x i st hi h)).1
  · have h2 := ComputableTidilyInPolyTime.snd' h
    exact h2
  · unfold sInit
    have hm : ComputableTidilyInPolyTime (fun x : StIn => x.1.1) encStIn encNat := by fun_prop
    have hT : ComputableTidilyInPolyTime (fun x : StIn => x.1.2.1) encStIn encNat := by fun_prop
    have hjd : ComputableTidilyInPolyTime (fun x : StIn => x.1.2.2) encStIn encJD := by fun_prop
    have hn := (ComputableTidilyInPolyTime.length_list encT).comp hjd
    have hrange := ComputableTidilyInPolyTime.range.comp hn
    have hmap : ComputableTidilyInPolyTime (fun l : List ℕ => l.map fun j => (j, 0)) (encList encUnary)
        encEL := ComputableTidilyInPolyTime.map
          (ComputableTidilyInPolyTime.unary_to_binary.prod (ComputableTidilyInPolyTime.const 0))
    have h0 : ComputableTidilyInPolyTime (fun _ : StIn => (0 : ℕ)) encStIn encUnary :=
      ComputableTidilyInPolyTime.const 0
    have hc : ComputableTidilyInPolyTime (fun x : StIn => [(0, x.1.1 * x.1.2.1)]) encStIn encEL :=
      ComputableTidilyInPolyTime.cons' (zero_tp.prod (ComputableTidilyInPolyTime.binary_mul' hm hT))
        (ComputableTidilyInPolyTime.const [])
    have h3 := h0.prod (hc.prod (hmap.comp hrange))
    exact h3
end CoordBoundaries.Throughput.StructCOR
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.StructCOR
@[fun_prop] theorem statesP_tp' {γ : Type} {enc : γ ↪ List Bool} {P : γ → Par} {k i : γ → ℕ}
    (hP : ComputableTidilyInPolyTime P enc encPar) (hk : ComputableTidilyInPolyTime k enc encNat)
    (hi : ComputableTidilyInPolyTime i enc encUnary) :
    ComputableTidilyInPolyTime (fun x => statesP (P x, k x, i x)) enc (encPair encEL encEL) := by
  have h := statesP_tp.comp (hP.prod (hk.prod hi))
  exact h
abbrev encPK : (Par × ℕ) ↪ List Bool := encPair encPar encUnary
theorem stopP_tp : ComputableTidilyInPolyTime stopP encPK encUnary := by
  unfold stopP
  have hk : ComputableTidilyInPolyTime (fun x : Par × ℕ => x.2) encPK encUnary := by fun_prop
  have hk2 : ComputableTidilyInPolyTime (fun x : Par × ℕ => x.2 ^ 2) encPK encUnary :=
    (ComputableTidilyInPolyTime.unary_pow 2).comp hk
  have hrange := ComputableTidilyInPolyTime.range.comp hk2
  have hmap : ComputableTidilyInPolyTime (fun l : List ℕ => l.map fun i => 2 + i) (encList encUnary)
      (encList encUnary) := ComputableTidilyInPolyTime.map
        (ComputableTidilyInPolyTime.unary_add.comp
          ((ComputableTidilyInPolyTime.const 2).prod ComputableTidilyInPolyTime.id'))
  have htest : ComputableTidilyInPolyTime (fun q : (Par × ℕ) × ℕ =>
      decide ((q.1.2 - 1) * (statesP (q.1.1, q.1.2, q.2 - 1)).2.length ≤
        q.1.2 * (statesP (q.1.1, q.1.2, q.2)).2.length)) (encPair encPK encUnary) encBool := by
    have hP : ComputableTidilyInPolyTime (fun q : (Par × ℕ) × ℕ => q.1.1) (encPair encPK encUnary) encPar := by
      fun_prop
    have hku : ComputableTidilyInPolyTime (fun q : (Par × ℕ) × ℕ => q.1.2) (encPair encPK encUnary)
        encUnary := by fun_prop
    have hkb := ComputableTidilyInPolyTime.unary_to_binary.comp hku
    have hi : ComputableTidilyInPolyTime (fun q : (Par × ℕ) × ℕ => q.2) (encPair encPK encUnary)
        encUnary := by fun_prop
    have hi1 : ComputableTidilyInPolyTime (fun q : (Par × ℕ) × ℕ => q.2 - 1) (encPair encPK encUnary)
        encUnary := ComputableTidilyInPolyTime.unary_sub.comp (hi.prod (ComputableTidilyInPolyTime.const 1))
    have s1 := statesP_tp' hP hkb hi1
    have s2 := statesP_tp' hP hkb hi
    have l1 := ComputableTidilyInPolyTime.unary_to_binary.comp
      ((ComputableTidilyInPolyTime.length_list encE).comp (ComputableTidilyInPolyTime.snd' s1))
    have l2 := ComputableTidilyInPolyTime.unary_to_binary.comp
      ((ComputableTidilyInPolyTime.length_list encE).comp (ComputableTidilyInPolyTime.snd' s2))
    exact ComputableTidilyInPolyTime.binary_le'
      (ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.binary_sub' hkb one_tp) l1)
      (ComputableTidilyInPolyTime.binary_mul' hkb l2)
  have hfind := ComputableTidilyInPolyTime.findWithInput
    (list := fun x : Par × ℕ => (List.range (x.2 ^ 2)).map fun i => 2 + i)
    (test := fun (x : Par × ℕ) (i : ℕ) => decide ((x.2 - 1) * (statesP (x.1, x.2, i - 1)).2.length ≤
        x.2 * (statesP (x.1, x.2, i)).2.length)) (hmap.comp hrange) htest
  have hdef : ComputableTidilyInPolyTime (fun x : Par × ℕ => x.2 ^ 2 + 1) encPK encUnary :=
    ComputableTidilyInPolyTime.unary_add.comp (hk2.prod (ComputableTidilyInPolyTime.const 1))
  exact ComputableTidilyInPolyTime.optionGetDWithInput hfind hdef
@[fun_prop] theorem max_tp {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a enc encNat) (hb : ComputableTidilyInPolyTime b enc encNat) :
    ComputableTidilyInPolyTime (fun x => max (a x) (b x)) enc encNat := by
  have : (fun x => max (a x) (b x)) = fun x => if a x ≤ b x then b x else a x := by
    funext x; exact max_def _ _
  rw [this]
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' ha hb) hb ha
theorem horizonL_tp : ComputableTidilyInPolyTime horizonL encJD encNat := by
  unfold horizonL
  have hstep : ComputableTidilyInPolyTime (fun p : (List (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) => max p.1.2 p.2.2.2)
      (encPair (encPair encJD encNat) encT) encNat := max_tp (by fun_prop) (by fun_prop)
  refine ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (encA := encT) (encL := encJD)
    (list := fun jd : List (ℕ × ℕ × ℕ) => jd) (init := fun _ => 0)
    (step := fun _ acc t => max acc t.2.2) (ComputableTidilyInPolyTime.const 0)
    ⟨by fun_prop, hstep, inferInstance, inferInstance⟩ (growth := fun jd => (encJD jd).length)
    ⟨PolyBounded.of_forall_le 1 1 (fun jd => by nlinarith), ?_⟩
  intro jd acc t ht
  simp only [len_encNat]
  have h1 : Nat.size (max acc t.2.2) ≤ Nat.size acc + Nat.size t.2.2 := by
    rcases le_total acc t.2.2 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have h2 := elem_le encT ht
  have h3 : (encT t).length = 2 * Nat.size t.1 + 1 + (2 * Nat.size t.2.1 + 1 + Nat.size t.2.2) := by
    show (encPair encNat (encPair encNat encNat) t).length = _
    rw [length_encPair, length_encPair, len_encNat, len_encNat, len_encNat]
  change _ ≤ (encJD jd).length at h2
  omega
theorem corP2_tp : ComputableTidilyInPolyTime corP2 (encPair encNat Alg.encL) (encList encNat) := by
  unfold corP2
  have hk : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List (ℕ × ℕ × ℕ) => x.1)
      (encPair encNat Alg.encL) encNat := by fun_prop
  have hm : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List (ℕ × ℕ × ℕ) => x.2.1)
      (encPair encNat Alg.encL) encNat := by fun_prop
  have hjd : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List (ℕ × ℕ × ℕ) => x.2.2)
      (encPair encNat Alg.encL) encJD := by fun_prop
  have hnu := (ComputableTidilyInPolyTime.length_list encT).comp hjd
  have hnb := ComputableTidilyInPolyTime.unary_to_binary.comp hnu
  have hcond := ComputableTidilyInPolyTime.binary_le'
    (ComputableTidilyInPolyTime.binary_pow' hk (ComputableTidilyInPolyTime.const 3)) hnb
  have hP : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List (ℕ × ℕ × ℕ) =>
      ((x.2.1, horizonL x.2.2, x.2.2) : Par)) (encPair encNat Alg.encL) encPar :=
    hm.prod ((horizonL_tp.comp hjd).prod hjd)
  have hkku : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × List (ℕ × ℕ × ℕ) => min x.2.2.length x.1)
      (encPair encNat Alg.encL) encUnary :=
    ComputableInPolyTime.binary_min_unary.tidy.comp (hnu.prod hk)
  have hkkb := ComputableTidilyInPolyTime.unary_to_binary.comp hkku
  have hstop := stopP_tp.comp (hP.prod hkku)
  have hst := statesP_tp' hP hkkb hstop
  have hsnd : ComputableTidilyInPolyTime (fun l : List (ℕ × ℕ) => l.map Prod.snd) encEL (encList encNat) :=
    ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.snd encNat encNat)
  have hy := ComputableTidilyInPolyTime.cons' zero_tp (hsnd.comp (ComputableTidilyInPolyTime.fst' hst))
  have hn : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ × List (ℕ × ℕ × ℕ) => [0])
      (encPair encNat Alg.encL) (encList encNat) := ComputableTidilyInPolyTime.const [0]
  exact ComputableTidilyInPolyTime.ite_decide hcond hy hn
theorem corPtsP_poly : ComputableInPolyTime corPtsP (encPair encNat Alg.encL) (encList encNat) := by
  rw [← corP2_eq]
  exact ComputableInPolyTime.of_tidy corP2_tp
open Struct Alg in
theorem exists_cor' : ∃ (corPtsL : ℕ × LInst → List ℕ),
    CorSpec (fun k I => corPtsL (k, ofInst I)) (fun k => 4 * k ^ (k ^ 2 + 3)) ∧
    ComputableInPolyTime corPtsL (encPair encNat encL) (encList encNat) :=
  exists_cor_of_poly corPtsP_poly
end CoordBoundaries.Throughput.StructCOR
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Struct
open Alg
theorem exists_cor : ∃ (corPtsL : ℕ × LInst → List ℕ),
    CorSpec (fun k I => corPtsL (k, ofInst I)) (fun k => 4 * k ^ (k ^ 2 + 3)) ∧
    ComputableInPolyTime corPtsL (encPair encNat encL) (encList encNat) := by
  first
  | exact @CoordBoundaries.Throughput.StructCOR.exists_cor'
  | exact CoordBoundaries.Throughput.StructCOR.exists_cor'
  | (apply CoordBoundaries.Throughput.StructCOR.exists_cor' <;> assumption)
end CoordBoundaries.Throughput.Struct
end


