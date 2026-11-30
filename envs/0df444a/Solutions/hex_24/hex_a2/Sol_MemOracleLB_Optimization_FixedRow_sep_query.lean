-- Prove2me | solution 1 for MemOracleLB.Optimization.FixedRow.sep_query
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:59:39.177723+00:00
-- url     : https://prove2.me/submissions/53637c7d-fd5b-41a2-b657-830ba75c2741

import Mathlib
import Definitions.hex_92.hex_17.Def_MemOracleLB_Optimization_FixedRow
import Theorems.hex_58.hex_f3.Thm_MemOracleLB_Optimization_lemma_1_5

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.K1Proof

open MemOracleLB.Optimization

abbrev Resp (m : ℕ) := Option (Fin m × Bool)

variable {m : ℕ}

noncomputable def lin (q : E (m+1)) : E (m+1) →ₗ[ℝ] ℝ where
  toFun a := ⟪a, (1/2:ℝ) • q⟫
  map_add' a b := inner_add_left _ _ _
  map_smul' c a := by simp [real_inner_smul_left]

lemma lin_apply (q a : E (m+1)) : lin q a = ⟪a, (1/2:ℝ) • q⟫ := rfl

lemma lin_measurable (q : E (m+1)) : Measurable (lin q) :=
  (LinearMap.continuous_of_finiteDimensional _).measurable

noncomputable def rowSet (q : E (m+1)) : Resp m → Fin m → Set (E (m+1))
  | none, _ => lin q ⁻¹' Set.Icc (-1) 1
  | some (j, s), i => if i < j then lin q ⁻¹' Set.Icc (-1) 1 else if i = j then
      (if s then lin q ⁻¹' Set.Ioi 1 else lin q ⁻¹' Set.Iio (-1)) else Set.univ

lemma rowSet_convex (q : E (m+1)) (r : Resp m) (i : Fin m) : Convex ℝ (rowSet q r i) := by
  rcases r with _ | ⟨j, s⟩
  · exact (convex_Icc _ _).linear_preimage _
  · simp only [rowSet]
    split_ifs
    · exact (convex_Icc _ _).linear_preimage _
    · exact (convex_Ioi _).linear_preimage _
    · exact (convex_Iio _).linear_preimage _
    · exact convex_univ

lemma rowSet_meas (q : E (m+1)) (r : Resp m) (i : Fin m) : MeasurableSet (rowSet q r i) := by
  have hm := lin_measurable q
  rcases r with _ | ⟨j, s⟩
  · exact hm measurableSet_Icc
  · simp only [rowSet]
    split_ifs
    · exact hm measurableSet_Icc
    · exact hm measurableSet_Ioi
    · exact hm measurableSet_Iio
    · exact MeasurableSet.univ

open Classical in
noncomputable def badRows (A : Fin m → E (m+1)) (q : E (m+1)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => lin q (A i) ∉ Set.Icc (-1:ℝ) 1)

open Classical in
noncomputable def respOf (A : Fin m → E (m+1)) (q : E (m+1)) : Resp m :=
  if h : (badRows A q).Nonempty then
    some ((badRows A q).min' h, decide (1 < lin q (A ((badRows A q).min' h))))
  else none

lemma respOf_eq_iff (A : Fin m → E (m+1)) (q : E (m+1)) (r : Resp m) :
    respOf A q = r ↔ ∀ i, A i ∈ rowSet q r i := by
  classical
  unfold respOf
  split_ifs with h
  · set j0 := (badRows A q).min' h with hj0def
    have hj0 : j0 ∈ badRows A q := Finset.min'_mem _ h
    have hmin : ∀ i, i < j0 → lin q (A i) ∈ Set.Icc (-1:ℝ) 1 := by
      intro i hi
      by_contra hc
      have : i ∈ badRows A q := by
        simp only [badRows, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc
      exact absurd (Finset.min'_le _ _ this) (not_le.mpr hi)
    have hbad : lin q (A j0) ∉ Set.Icc (-1:ℝ) 1 := by simpa [badRows] using hj0
    rcases r with _ | ⟨j, s⟩
    · simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨j0, hbad⟩
    · constructor
      · intro heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        intro i
        simp only [rowSet]
        split_ifs with h1 h2 h3
        · exact hmin i h1
        · subst h2
          simp only [decide_eq_true_eq] at h3
          exact h3
        · subst h2
          simp only [decide_eq_true_eq] at h3
          simp only [Set.mem_preimage, Set.mem_Iio]
          simp only [Set.mem_Icc, not_and_or, not_le] at hbad
          rcases hbad with hb | hb
          · exact hb
          · exact absurd hb h3
        · trivial
      · intro H
        have hjc : lin q (A j) ∉ Set.Icc (-1:ℝ) 1 := by
          have := H j
          simp only [rowSet, lt_irrefl, if_false, if_true] at this
          split_ifs at this
          · simp only [Set.mem_preimage, Set.mem_Ioi] at this
            simp only [Set.mem_Icc, not_and_or, not_le]; right; exact this
          · simp only [Set.mem_preimage, Set.mem_Iio] at this
            simp only [Set.mem_Icc, not_and_or, not_le]; left; exact this
        have hjmem : j ∈ badRows A q := by
          simp only [badRows, Finset.mem_filter, Finset.mem_univ, true_and]; exact hjc
        have hle : j0 ≤ j := Finset.min'_le _ _ hjmem
        have hjj : j0 = j := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · exfalso
            have := H j0
            simp only [rowSet, hlt, if_true] at this
            exact hbad this
          · exact heq
        subst hjj
        have := H j0
        simp only [rowSet, lt_irrefl, if_false, if_true] at this
        cases s
        · simp only [Bool.false_eq_true, if_false, Set.mem_preimage, Set.mem_Iio] at this
          simp only [Option.some.injEq, Prod.mk.injEq, true_and]
          simp only [decide_eq_false_iff_not, not_lt]
          linarith
        · simp only [if_true, Set.mem_preimage, Set.mem_Ioi] at this
          simp [this]
  · have hall : ∀ i, lin q (A i) ∈ Set.Icc (-1:ℝ) 1 := by
      intro i; by_contra hc
      exact h ⟨i, by simp only [badRows, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc⟩
    rcases r with _ | ⟨j, s⟩
    · simp only [true_iff]
      intro i; exact hall i
    · simp only [reduceCtorEq, false_iff, not_forall]
      refine ⟨j, ?_⟩
      simp only [rowSet, lt_irrefl, if_false, if_true]
      have := hall j
      simp only [Set.mem_Icc] at this
      split_ifs
      · simp only [Set.mem_preimage, Set.mem_Ioi, not_lt]; exact this.2
      · simp only [Set.mem_preimage, Set.mem_Iio, not_lt]; exact this.1

lemma respOf_none_iff (A : Fin m → E (m+1)) (q : E (m+1)) :
    respOf A q = none ↔ ∀ i, lin q (A i) ∈ Set.Icc (-1:ℝ) 1 :=
  (respOf_eq_iff A q none).trans (by simp [rowSet])

section Sim
variable (act : List Bool → Sum (E (m+1)) ℝ) (L : ℝ)

open Classical in
noncomputable def bitOf (q : E (m+1)) (r : Resp m) : Bool :=
  decide (r = none ∧ |⟪eLast m, (1/2:ℝ) • q⟫| ≤ 1 * L)

noncomputable def stepB (oh : Option (List Bool)) (r : Resp m) : Option (List Bool) :=
  oh.bind fun h => match act h with
    | .inl q => some (h ++ [bitOf L q r])
    | .inr _ => none

noncomputable def bitsOf (ρ : List (Resp m)) : Option (List Bool) := ρ.foldl (stepB act L) (some [])

noncomputable def qOf (ρ : List (Resp m)) : Option (E (m+1)) :=
  (bitsOf act L ρ).bind fun h => match act h with | .inl q => some q | .inr _ => none

noncomputable def nextResp (A : Fin m → E (m+1)) (ρ : List (Resp m)) : Resp m :=
  match qOf act L ρ with | some q => respOf A q | none => none

noncomputable def respList (A : Fin m → E (m+1)) : ℕ → List (Resp m)
  | 0 => []
  | k+1 => respList A k ++ [nextResp act L A (respList A k)]

lemma mem_scaledHardBody (A : Fin m → E (m+1)) (b : ℝ) (q : E (m+1)) :
    q ∈ scaledHardBody A L b ↔
      (∀ i, lin q (A i) ∈ Set.Icc (-1:ℝ) 1) ∧ |⟪eLast m, (1/2:ℝ) • q⟫| ≤ b * L := by
  have h2 : ∀ x : E (m+1), (1/2:ℝ) • (2:ℝ) • x = x := fun x => by rw [smul_smul]; norm_num
  simp only [scaledHardBody, Set.mem_image, hardBody, Set.mem_ofPred_eq, fixedRows,
    Fin.snoc_castSucc, Fin.snoc_last, lin_apply, Set.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨x, ⟨h1, h3⟩, rfl⟩
    rw [h2]; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨(1/2:ℝ) • q, ⟨h1, h3⟩, ?_⟩
    rw [smul_smul]; norm_num

lemma oracle_eq (A : Fin m → E (m+1)) (q : E (m+1)) :
    membershipOracle (scaledHardBody A L 1) q = bitOf L q (respOf A q) := by
  unfold membershipOracle bitOf
  rw [decide_eq_decide, mem_scaledHardBody, respOf_none_iff]

lemma run_eq (A : Fin m → E (m+1)) (k : ℕ) :
    runHistory act (membershipOracle (scaledHardBody A L 1)) k =
      bitsOf act L (respList act L A k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hb : bitsOf act L (respList act L A (k+1)) =
        stepB act L (bitsOf act L (respList act L A k)) (nextResp act L A (respList act L A k)) := by
      simp only [respList, bitsOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hb, runHistory, ih]
    cases hh : bitsOf act L (respList act L A k) with
    | none => rfl
    | some h =>
      cases ha : act h with
      | inl q =>
        simp [stepB, ha, nextResp, qOf, hh, oracle_eq]
      | inr z => simp [stepB, ha]

lemma queryAt_eq (A : Fin m → E (m+1)) (k : ℕ) :
    queryAt act (membershipOracle (scaledHardBody A L 1)) k = qOf act L (respList act L A k) := by
  rw [queryAt, run_eq, qOf]
  cases bitsOf act L (respList act L A k) with
  | none => rfl
  | some h => cases ha : act h <;> simp [ha]

lemma length_respList (A : Fin m → E (m+1)) (k : ℕ) : (respList act L A k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [respList, ih]

lemma take_respList (A : Fin m → E (m+1)) {k T : ℕ} (h : k ≤ T) :
    (respList act L A T).take k = respList act L A k := by
  induction T with
  | zero => obtain rfl : k = 0 := by omega
            rfl
  | succ T ih =>
    rcases Nat.lt_or_ge k (T+1) with hk | hk
    · rw [respList, List.take_append_of_le_length (by rw [length_respList]; omega), ih (by omega)]
    · obtain rfl : k = T + 1 := by omega
      exact List.take_of_length_le (by rw [length_respList])

lemma respList_eq_ofFn (A : Fin m → E (m+1)) (T : ℕ) :
    respList act L A T = List.ofFn (fun j : Fin T => nextResp act L A (respList act L A j)) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [respList, ih, List.ofFn_succ', List.concat_eq_append]
    simp [Fin.val_last, ih]

noncomputable def condSet (oq : Option (E (m+1))) (r : Resp m) (i : Fin m) : Set (E (m+1)) :=
  match oq with | some q => rowSet q r i | none => {_a | r = none}

lemma condSet_convex (oq : Option (E (m+1))) (r : Resp m) (i : Fin m) : Convex ℝ (condSet oq r i) := by
  cases oq with
  | some q => exact rowSet_convex q r i
  | none =>
    by_cases hr : r = none
    · simp [condSet, hr, convex_univ]
    · simp [condSet, hr, convex_empty]

lemma condSet_meas (oq : Option (E (m+1))) (r : Resp m) (i : Fin m) : MeasurableSet (condSet oq r i) := by
  cases oq with
  | some q => exact rowSet_meas q r i
  | none =>
    by_cases hr : r = none
    · simp [condSet, hr]
    · simp [condSet, hr]

lemma nextResp_eq_iff (hm : 0 < m) (A : Fin m → E (m+1)) (σ : List (Resp m)) (r : Resp m) :
    nextResp act L A σ = r ↔ ∀ i, A i ∈ condSet (qOf act L σ) r i := by
  unfold nextResp
  cases qOf act L σ with
  | some q => exact respOf_eq_iff A q r
  | none =>
    simp only [condSet, Set.mem_ofPred_eq]
    constructor
    · rintro rfl _; rfl
    · intro h; exact (h ⟨0, hm⟩).symm

noncomputable def factor (T : ℕ) (f : Fin T → Resp m) (i : Fin m) : Set (E (m+1)) :=
  ⋂ j : Fin T, condSet (qOf act L ((List.ofFn f).take j)) (f j) i

lemma mem_pi_factor (hm : 0 < m) (T : ℕ) (A : Fin m → E (m+1)) (f : Fin T → Resp m) :
    A ∈ Set.pi Set.univ (factor act L T f) ↔ respList act L A T = List.ofFn f := by
  have key : A ∈ Set.pi Set.univ (factor act L T f) ↔
      ∀ j : Fin T, nextResp act L A ((List.ofFn f).take j) = f j := by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, factor, Set.mem_iInter]
    rw [forall_comm]
    exact forall_congr' fun j => (nextResp_eq_iff act L hm A _ _).symm
  rw [key]
  constructor
  · intro H
    have claim : ∀ k, k ≤ T → respList act L A k = (List.ofFn f).take k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [respList, ih (by omega), List.take_add_one, List.getElem?_ofFn, dif_pos (by omega)]
        have := H ⟨k, by omega⟩
        simp only at this
        rw [this]; rfl
    rw [claim T le_rfl, List.take_of_length_le (by simp)]
  · intro H j
    have h1 : (List.ofFn f).take j = respList act L A j := by
      rw [← H, take_respList act L A (by omega)]
    have h2 : f j = nextResp act L A (respList act L A j) := by
      have hg := List.ofFn_injective ((respList_eq_ofFn act L A T).symm.trans H)
      exact (congrFun hg j).symm
    rw [h1, h2]

noncomputable def thePart (hm : 0 < m) (T : ℕ) : ConvexProductPartition (Fin T → Resp m) m (m+1) where
  factor := factor act L T
  convex_factor f i := convex_iInter fun j => condSet_convex _ _ _
  disjoint_parts f g hfg := by
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro A hf hg
    rw [mem_pi_factor act L hm] at hf hg
    exact hfg (List.ofFn_injective (hf.symm.trans hg))
  covers A := ⟨fun j => nextResp act L A (respList act L A j), by
    rw [mem_pi_factor act L hm, ← respList_eq_ofFn]⟩

lemma thePart_meas (hm : 0 < m) (T : ℕ) (f : Fin T → Resp m) :
    MeasurableSet ((thePart act L hm T).part f) :=
  MeasurableSet.univ_pi fun i => MeasurableSet.iInter fun j => condSet_meas _ _ _

end Sim

section Geom

lemma unit_unit {n : ℕ} (x : E n) : unit (unit x) = unit x := by
  by_cases hx : x = 0
  · simp [unit, hx]
  have h1 : ‖unit x‖ = 1 := by
    simp only [unit, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  show ‖unit x‖⁻¹ • unit x = unit x
  rw [h1, inv_one, one_smul]

lemma norm_unit_of_ne {n : ℕ} (x : E n) (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  simp only [unit, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

lemma norm_unit_sub_unit_le {n : ℕ} (x y : E n) (hy : y ≠ 0) :
    ‖unit x - unit y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simp only [unit, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv,
      norm_norm]
    rw [inv_mul_cancel₀ hyn.ne', mul_div_assoc, div_self hyn.ne']; norm_num
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have e : unit x - unit y = (‖x‖⁻¹ - ‖y‖⁻¹) • x + ‖y‖⁻¹ • (x - y) := by
    simp only [unit]; rw [sub_smul, smul_sub]; abel
  rw [e]
  have h2 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  have h1 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by
    rw [show ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by field_simp, abs_div,
      abs_of_pos (mul_pos hxn hyn)]
    field_simp
  calc _ ≤ ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ + ‖‖y‖⁻¹ • (x - y)‖ := norm_add_le _ _
    _ = |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ + ‖y‖⁻¹ * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_inv, norm_norm]
    _ ≤ ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ := by
        rw [h1, inv_mul_eq_div]; gcongr
    _ = 2 * ‖x - y‖ / ‖y‖ := by ring

lemma unit_smul_eq {n : ℕ} (t : ℝ) (ht : t ≠ 0) (s : E n) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ unit (t • s) = σ • unit s := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [unit, norm_smul, Real.norm_eq_abs, abs_of_neg h, smul_smul, mul_inv]
    congr 1; field_simp
  · refine ⟨1, Or.inl rfl, ?_⟩
    simp only [unit, norm_smul, Real.norm_eq_abs, abs_of_pos h, smul_smul, mul_inv]
    congr 1; field_simp

lemma inner_eq_sum {n : ℕ} (x y : E n) : ⟪x, y⟫ = ∑ j, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

lemma inner_cof (A : Fin m → E (m+1)) (v : E (m+1)) :
    ⟪cofactorNormal A, v⟫ =
      (Matrix.of fun i j => (Fin.cons v A : Fin (m+1) → E (m+1)) i j).det := by
  rw [Matrix.det_succ_row_zero, inner_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cofactorNormal, Matrix.of_apply, Fin.cons_zero, Matrix.submatrix]
  simp only [Fin.cons_succ]
  rw [show (Matrix.of fun i k => (A i).ofLp (j.succAbove k)) =
    (fun i k => (A i).ofLp (j.succAbove k)) from rfl]
  ring

lemma cof_orth (A : Fin m → E (m+1)) (i : Fin m) : ⟪A i, cofactorNormal A⟫ = 0 := by
  rw [real_inner_comm, inner_cof]
  apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
  funext j
  simp [Fin.cons_zero, Fin.cons_succ]

lemma good_kernel {C₀ : ℝ} {A : Fin m → E (m+1)} (hA : A ∈ goodSet C₀ m) (w : E (m+1))
    (hw : ∀ i, ⟪A i, w⟫ = 0) (he : ⟪eLast m, w⟫ = 0) : w = 0 := by
  obtain ⟨-, s, -, -, -, -, hy⟩ := hA
  by_contra hw0
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set K := C₀ * ((m:ℝ) + 1) ^ (3 / 2 : ℝ)
  have := hy (((|K| + 1) / ‖w‖) • w) (fun i => by simp [inner_smul_right, hw i])
  simp only [inner_smul_right, he, mul_zero, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs] at this
  rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hwn.ne'] at this
  have := le_abs_self K
  linarith

lemma cof_e_ne {C₀ : ℝ} {A : Fin m → E (m+1)} (hA : A ∈ goodSet C₀ m) :
    ⟪cofactorNormal A, eLast m⟫ ≠ 0 := by
  rw [inner_cof]
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hW := good_kernel hA (WithLp.toLp 2 w) (fun i => by
      have := congrFun hw i.succ
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at this
      rw [inner_eq_sum]; simpa using this)
    (by
      have := congrFun hw 0
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_zero, Pi.zero_apply] at this
      rw [inner_eq_sum]; simpa using this)
  apply hw0
  have := congrArg WithLp.ofLp hW
  simpa using this

lemma normal_eq {C₀ : ℝ} {A : Fin m → E (m+1)} (hA : A ∈ goodSet C₀ m) (s : E (m+1))
    (hs0 : ∀ i, ⟪A i, s⟫ = 0) (hs1 : ⟪eLast m, s⟫ = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ normal A = σ • unit s := by
  set c := ⟪cofactorNormal A, eLast m⟫
  have hc : c ≠ 0 := cof_e_ne hA
  have hcs : cofactorNormal A = c • s := by
    have := good_kernel hA (cofactorNormal A - c • s)
      (fun i => by rw [inner_sub_right, inner_smul_right, cof_orth, hs0]; ring)
      (by rw [inner_sub_right, inner_smul_right, hs1, real_inner_comm]; ring)
    exact sub_eq_zero.mp this
  rw [normal, hcs]
  exact unit_smul_eq c hc s

lemma rpow_three_halves (n : ℝ) (hn : 0 < n) : n ^ (3/2 : ℝ) = n * Real.sqrt n := by
  rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hn, Real.rpow_one]

lemma loc {C₀ ℓ : ℝ} (hC : 0 < C₀) (hℓ : 0 < ℓ) {A : Fin m → E (m+1)} (hA : A ∈ goodSet C₀ m)
    (x : E (m+1)) (hx : ∀ i, |⟪A i, x⟫| ≤ 1) (hn : ℓ * ((m:ℝ) + 1) < |⟪eLast m, x⟫|) :
    projectiveDistance (normal A) x ≤ 2 * C₀ ^ 2 / ℓ := by
  obtain ⟨-, s, hs0, hs1, hslo, -, hy⟩ := id hA
  set t := ⟪eLast m, x⟫ with ht
  have hn1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have htpos : 0 < |t| := lt_of_le_of_lt (by positivity) hn
  have ht0 : t ≠ 0 := abs_pos.mp htpos
  have hs : s ≠ 0 := by rintro rfl; simp at hs1
  set y := t • s with hydef
  have hy0 : y ≠ 0 := smul_ne_zero ht0 hs
  have hxy : ‖x - y‖ ≤ C₀ * ((m:ℝ)+1) * Real.sqrt ((m:ℝ)+1) := by
    have := hy x hx; rw [rpow_three_halves _ hn1] at this; rw [mul_assoc]; exact this
  have hyn : ℓ * ((m:ℝ)+1) * Real.sqrt ((m:ℝ)+1) ≤ C₀ * ‖y‖ := by
    rw [hydef, norm_smul, Real.norm_eq_abs]
    have h1 : Real.sqrt ((m:ℝ)+1) ≤ C₀ * ‖s‖ := by
      rw [div_le_iff₀ hC] at hslo; linarith
    have hsq : 0 ≤ Real.sqrt ((m:ℝ)+1) := Real.sqrt_nonneg _
    calc ℓ * ((m:ℝ)+1) * Real.sqrt ((m:ℝ)+1) ≤ |t| * (C₀ * ‖s‖) :=
          mul_le_mul hn.le h1 hsq (abs_nonneg _)
      _ = C₀ * (|t| * ‖s‖) := by ring
  have hynpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hbound : ‖unit x - unit y‖ ≤ 2 * C₀ ^ 2 / ℓ := by
    refine (norm_unit_sub_unit_le x y hy0).trans ?_
    rw [div_le_div_iff₀ hynpos hℓ]
    have hR : 0 ≤ ((m:ℝ)+1) * Real.sqrt ((m:ℝ)+1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hxy hℓ.le, mul_le_mul_of_nonneg_left hyn hC.le]
  obtain ⟨σ, hσ, hσe⟩ := normal_eq hA s hs0 hs1
  obtain ⟨τ, hτ, hτe⟩ := unit_smul_eq t ht0 s
  rw [← hydef] at hτe
  have hnorm : unit (normal A) = normal A := unit_unit _
  unfold projectiveDistance
  rw [hnorm, hσe]
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · refine (min_le_left _ _).trans ?_
    rw [one_smul] at hτe ⊢; rw [← hτe, norm_sub_rev]; exact hbound
  · refine (min_le_right _ _).trans ?_
    rw [one_smul, show unit s = -unit y by rw [hτe]; simp]
    rw [show -unit y + unit x = unit x - unit y by abel]; exact hbound
  · refine (min_le_right _ _).trans ?_
    rw [one_smul] at hτe
    rw [← hτe, show (-1:ℝ) • unit y + unit x = unit x - unit y by simp; abel]; exact hbound
  · refine (min_le_left _ _).trans ?_
    rw [show (-1:ℝ) • unit s = unit y by rw [hτe]] 
    rw [norm_sub_rev]; exact hbound

end Geom

section Count

lemma count_bound {a : ℝ} (ha : 0 < a) (m : ℕ) (hm : 1 ≤ m) (hma : 6 / a ≤ (m:ℝ) + 1) (T : ℕ)
    (hT : (T:ℝ) ≤ a / 4 * ((m:ℝ) + 1) ^ 2 / (Real.log ((m:ℝ) + 1)) ^ 2) :
    (2 * (m:ℝ) + 1) ^ T * Real.exp (-a * ((m:ℝ) + 1) ^ 2 / Real.log ((m:ℝ) + 1)) < 1 / 16 := by
  set n : ℝ := (m:ℝ) + 1 with hn
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : 2 ≤ n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have h2m : 0 < 2 * (m:ℝ) + 1 := by positivity
  have hlog2 : Real.log (2 * (m:ℝ) + 1) ≤ 2 * Real.log n := by
    rw [show 2 * Real.log n = Real.log (n ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log h2m (by nlinarith)
  have hpow : (2 * (m:ℝ) + 1) ^ T = Real.exp (T * Real.log (2 * (m:ℝ) + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log h2m]
  rw [hpow, ← Real.exp_add]
  have hTlog : (T:ℝ) * Real.log (2 * (m:ℝ) + 1) ≤ a / 2 * n ^ 2 / Real.log n := by
    have hlog2' : 0 ≤ Real.log (2 * (m:ℝ) + 1) := Real.log_nonneg (by linarith)
    calc (T:ℝ) * Real.log (2 * (m:ℝ) + 1) ≤ (a / 4 * n ^ 2 / (Real.log n) ^ 2) * (2 * Real.log n) :=
          mul_le_mul hT hlog2 hlog2' (by positivity)
      _ = a / 2 * n ^ 2 / Real.log n := by field_simp; ring
  have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hbig : 3 ≤ a / 2 * n ^ 2 / Real.log n := by
    rw [le_div_iff₀ hlog]
    have h6 : 6 ≤ a * n := by rw [div_le_iff₀ ha] at hma; linarith
    nlinarith
  have hexp : T * Real.log (2 * (m:ℝ) + 1) + -a * n ^ 2 / Real.log n ≤ -3 := by
    have : -a * n ^ 2 / Real.log n = -(2 * (a / 2 * n ^ 2 / Real.log n)) := by ring
    linarith
  calc Real.exp (T * Real.log (2 * (m:ℝ) + 1) + -a * n ^ 2 / Real.log n) ≤ Real.exp (-3) :=
        Real.exp_le_exp.mpr hexp
    _ < 1 / 16 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have he := Real.exp_one_gt_d9
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283:ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [this]; norm_num at h3 ⊢; linarith

end Count

instance (n : ℕ) : IsProbabilityMeasure (scaledGaussian n) := by
  unfold scaledGaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)

instance (m n : ℕ) : IsProbabilityMeasure (rowLaw m n) := by
  unfold rowLaw; infer_instance

section Key

lemma sum_inter_le {ι : Type} {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (P : ι → Set α) (hP : ∀ i, MeasurableSet (P i)) (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (B : Set α) : ∑ i ∈ s, μ (P i ∩ B) ≤ μ B := by
  set B' := toMeasurable μ B
  calc ∑ i ∈ s, μ (P i ∩ B) ≤ ∑ i ∈ s, μ (P i ∩ B') :=
        Finset.sum_le_sum fun i _ => measure_mono (Set.inter_subset_inter_right _ (subset_toMeasurable μ B))
    _ = μ (⋃ i ∈ s, (P i ∩ B')) := by
        rw [measure_biUnion_finset]
        · intro i _ j _ hij
          exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
        · intro i _; exact (hP i).inter (measurableSet_toMeasurable μ B)
    _ ≤ μ B' := measure_mono (Set.iUnion₂_subset fun i _ => Set.inter_subset_right)
    _ = μ B := measure_toMeasurable B

theorem key (hm : 0 < m) {a c C₀ ℓ : ℝ} (hLPP : LocalizingPartitionProperty m a c)
    (hC : 0 < C₀) (hℓ : 0 < ℓ) (hloc : 2 * C₀ ^ 2 / ℓ ≤ c * (1 / 8)) (T : ℕ)
    (hcount : (Fintype.card (Fin T → Resp m) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-a * ((m:ℝ) + 1) ^ 2 / Real.log ((m:ℝ) + 1))) <
        ENNReal.ofReal (1 / 16))
    (act : List Bool → Sum (E (m + 1)) ℝ) :
    rowLaw m (m + 1) {A | firstSep act A (ℓ * ((m:ℝ) + 1)) ≤ (T : ℕ∞)} ≤
      1 / 8 + 1024 * rowLaw m (m + 1) (goodSet C₀ m)ᶜ := by
  classical
  set L : ℝ := ℓ * ((m:ℝ) + 1) with hL
  have hLpos : 0 < L := by positivity
  set μ := rowLaw m (m + 1) with hμ
  set P := thePart act L hm T with hP
  set bad := (goodSet C₀ m)ᶜ with hbad
  have hPm : ∀ f, MeasurableSet (P.part f) := thePart_meas act L hm T
  have hdisj : Pairwise (fun f g => Disjoint (P.part f) (P.part g)) := P.disjoint_parts
  -- separating parts
  let Sep : Set (Fin T → Resp m) := {f | ∃ q : E (m+1), ∃ j : Fin T,
    qOf act L ((List.ofFn f).take j) = some q ∧ f j = none ∧
      L < |⟪eLast m, (1/2:ℝ) • q⟫| ∧ |⟪eLast m, (1/2:ℝ) • q⟫| ≤ 3 * L}
  let u : (Fin T → Resp m) → E (m+1) := fun f =>
    if h : f ∈ Sep then unit ((1/2:ℝ) • Classical.choose h) else eLast m
  let D : Set (Fin T → Resp m) := {f | f ∈ Sep ∧ μ (P.part f) < 1024 * μ (P.part f ∩ bad)}
  let S : Set (Fin T → Resp m) := {f | f ∈ Sep ∧ 1024 * μ (P.part f ∩ bad) ≤ μ (P.part f)}
  -- Step 1: covering of the event
  have hcover : {A | firstSep act A L ≤ (T : ℕ∞)} ⊆
      (⋃ f ∈ S, P.part f) ∪ (⋃ f ∈ D, P.part f) := by
    intro A hA
    simp only [Set.mem_ofPred_eq] at hA
    have hlt : firstSep act A L < ((T + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hA (by exact_mod_cast Nat.lt_succ_self T)
    unfold firstSep at hlt
    obtain ⟨t, ⟨k, q, rfl, hq, hq3, hq1⟩, htlt⟩ := sInf_lt_iff.mp hlt
    have hk : k < T := by exact_mod_cast (Nat.succ_lt_succ_iff.mp (by exact_mod_cast htlt))
    rw [queryAt_eq] at hq
    set f : Fin T → Resp m := fun j => nextResp act L A (respList act L A j) with hf
    have hAf : A ∈ P.part f := by
      show A ∈ Set.pi Set.univ (factor act L T f)
      rw [mem_pi_factor act L hm, ← respList_eq_ofFn]
    have hofn : List.ofFn f = respList act L A T := (respList_eq_ofFn act L A T).symm
    rw [mem_scaledHardBody] at hq3 hq1
    have hfS : f ∈ Sep := by
      refine ⟨q, ⟨k, hk⟩, ?_, ?_, ?_, hq3.2⟩
      · simp only
        rw [hofn, take_respList act L A hk.le]; exact hq
      · show nextResp act L A (respList act L A k) = none
        rw [nextResp, hq]; exact (respOf_none_iff A q).mpr hq3.1
      · by_contra hc; push Not at hc
        exact hq1 ⟨hq3.1, by linarith⟩
    rcases le_or_gt (1024 * μ (P.part f ∩ bad)) (μ (P.part f)) with h | h
    · exact Or.inl (Set.mem_biUnion (x := f) ⟨hfS, h⟩ hAf)
    · exact Or.inr (Set.mem_biUnion (x := f) ⟨hfS, h⟩ hAf)
  -- Step 2: discarded parts
  have hD : μ (⋃ f ∈ D, P.part f) ≤ 1024 * μ bad := by
    have hDf : D = ↑(Set.toFinite D).toFinset := (Set.Finite.coe_toFinset _).symm
    rw [hDf]
    calc μ (⋃ f ∈ ((Set.toFinite D).toFinset : Set _), P.part f)
        ≤ ∑ f ∈ (Set.toFinite D).toFinset, μ (P.part f) := measure_biUnion_finset_le _ _
      _ ≤ ∑ f ∈ (Set.toFinite D).toFinset, 1024 * μ (P.part f ∩ bad) := by
          refine Finset.sum_le_sum fun f hf => ?_
          rw [Set.Finite.mem_toFinset] at hf
          exact hf.2.le
      _ = 1024 * ∑ f ∈ (Set.toFinite D).toFinset, μ (P.part f ∩ bad) := by rw [Finset.mul_sum]
      _ ≤ 1024 * μ bad := by gcongr; exact sum_inter_le μ _ P.part hPm hdisj bad
  -- Step 3: localization on S
  have hLoc : Localizes P S u (c * (1 / 8)) := by
    intro f hfS hpos
    have hsep : f ∈ Sep := hfS.1
    have hu : u f = unit ((1/2:ℝ) • Classical.choose hsep) := dif_pos hsep
    obtain ⟨j, hqj, hfj, hlt, hle⟩ := Classical.choose_spec hsep
    set q := Classical.choose hsep
    set x := (1/2:ℝ) • q
    have hx0 : x ≠ 0 := by
      rintro hx; rw [hx, inner_zero_right, abs_zero] at hlt; linarith
    refine ⟨by rw [hu]; exact norm_unit_of_ne x hx0, ?_⟩
    set G := {A : Fin m → E (m+1) | projectiveDistance (normal A) (u f) ≤ c * (1 / 8)}
    have hsub : P.part f ⊆ (P.part f ∩ G) ∪ (P.part f ∩ bad) := by
      intro A hA
      by_cases hg : A ∈ goodSet C₀ m
      · left
        refine ⟨hA, ?_⟩
        show projectiveDistance (normal A) (u f) ≤ c * (1 / 8)
        have hrow : ∀ i, |⟪A i, x⟫| ≤ 1 := by
          intro i
          have h1 := hA i (Set.mem_univ _)
          have h2 := Set.mem_iInter.mp h1 j
          rw [hqj, hfj] at h2
          simp only [condSet, rowSet, Set.mem_preimage, lin_apply, Set.mem_Icc] at h2
          exact abs_le.mpr h2
        have := loc hC hℓ hg x hrow hlt
        rw [hu]
        unfold projectiveDistance at this ⊢
        rw [unit_unit]
        linarith
      · exact Or.inr ⟨hA, hg⟩
    have hle1 : μ (P.part f) ≤ μ (P.part f ∩ G) + μ (P.part f ∩ bad) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hfin : μ (P.part f) ≠ ⊤ := measure_ne_top _ _
    have hfin1 : μ (P.part f ∩ G) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : μ (P.part f ∩ bad) ≠ ⊤ := measure_ne_top _ _
    have hGle : μ (P.part f ∩ G) ≤ μ (P.part f) := measure_mono Set.inter_subset_left
    rw [measureReal_def, cond_apply (hPm f), ENNReal.toReal_mul, ENNReal.toReal_inv]
    have r1 := (ENNReal.toReal_le_toReal hfin (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)).mpr hle1
    rw [ENNReal.toReal_add hfin1 hfin2] at r1
    have r2 := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by norm_num) hfin2) hfin).mpr hfS.2
    rw [ENNReal.toReal_mul] at r2
    have hp : 0 < (μ (P.part f)).toReal := ENNReal.toReal_pos hpos.ne' hfin
    rw [← div_eq_inv_mul, le_div_iff₀ hp]
    norm_num at r2
    linarith
  -- Step 3': mass of S is small
  have hS : P.mass S < ENNReal.ofReal (1 / 8) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨S', -, hS'mass, hS'tiny⟩ := hLPP P S u (1 / 8) (by norm_num) (by norm_num) hcon hLoc
    have : P.mass S' ≤ (Fintype.card (Fin T → Resp m) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-a * ((m:ℝ) + 1) ^ 2 / Real.log ((m:ℝ) + 1))) := by
      calc P.mass S' = ∑' p : S', μ (P.part p) := rfl
        _ ≤ ∑' p : S', ENNReal.ofReal (Real.exp (-a * ((m:ℝ) + 1) ^ 2 / Real.log ((m:ℝ) + 1))) :=
            ENNReal.tsum_le_tsum fun p => hS'tiny p p.2
        _ ≤ ∑' p : (Fin T → Resp m), ENNReal.ofReal (Real.exp (-a * ((m:ℝ) + 1) ^ 2 / Real.log ((m:ℝ) + 1))) :=
            ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
        _ = _ := by rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    have h16 : ENNReal.ofReal (1 / 16) ≤ ENNReal.ofReal (1 / 8 / 2) := by norm_num
    exact absurd (h16.trans (hS'mass.trans this)) (not_le.mpr hcount)
  -- Step 4: combine
  have hSle : μ (⋃ f ∈ S, P.part f) ≤ P.mass S := measure_biUnion_le μ (Set.to_countable S) _
  have h8 : ENNReal.ofReal (1 / 8) = 1 / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  calc μ {A | firstSep act A L ≤ (T : ℕ∞)}
      ≤ μ ((⋃ f ∈ S, P.part f) ∪ (⋃ f ∈ D, P.part f)) := measure_mono hcover
    _ ≤ μ (⋃ f ∈ S, P.part f) + μ (⋃ f ∈ D, P.part f) := measure_union_le _ _
    _ ≤ 1 / 8 + 1024 * μ bad := by
        gcongr
        · exact hSle.trans (h8 ▸ hS.le)

end Key

end MemOracleLB.Optimization.K1Proof

open MemOracleLB.Optimization in
theorem solution (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ ℓ c₀ : ℝ, 3 < ℓ ∧ 0 < c₀ ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ m : ℕ, N ≤ m + 1 → ∀ act : List Bool → Sum (E (m + 1)) ℝ,
      rowLaw m (m + 1) {A | firstSep act A (ℓ * (m + 1)) ≤
        (⌊c₀ * (m + 1 : ℝ) ^ 2 / (Real.log (m + 1)) ^ 2⌋₊ : ℕ∞)} ≤
        1 / 8 + 1024 * rowLaw m (m + 1) (goodSet C₀ m)ᶜ := by
  obtain ⟨a, c, ha, hc, -, N₀, -, hP⟩ := lemma_1_5
  have hC : 0 < C₀ := by linarith
  refine ⟨max 4 (16 * C₀ ^ 2 / c), a / 4, by
    have := le_max_left 4 (16 * C₀ ^ 2 / c); linarith, by positivity,
    N₀ + ⌈6 / a⌉₊ + 2, by omega, ?_⟩
  intro m hm act
  have hm0 : 0 < m := by omega
  set ℓ := max 4 (16 * C₀ ^ 2 / c) with hℓdef
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hloc : 2 * C₀ ^ 2 / ℓ ≤ c * (1 / 8) := by
    rw [div_le_iff₀ hℓ]
    have h1 : 16 * C₀ ^ 2 / c ≤ ℓ := le_max_right _ _
    rw [div_le_iff₀ hc] at h1
    nlinarith
  set T := ⌊a / 4 * (m + 1 : ℝ) ^ 2 / (Real.log (m + 1)) ^ 2⌋₊ with hT
  have hcount : (Fintype.card (Fin T → K1Proof.Resp m) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-a * ((m:ℝ) + 1) ^ 2 / Real.log ((m:ℝ) + 1))) <
      ENNReal.ofReal (1 / 16) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hcard : (Fintype.card (Fin T → K1Proof.Resp m) : ℝ) = (2 * (m:ℝ) + 1) ^ T := by
      simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      push_cast; ring
    rw [hcard]
    have hma : 6 / a ≤ (m:ℝ) + 1 := by
      have h1 : 6 / a ≤ (⌈6 / a⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈6 / a⌉₊ : ℕ) : ℝ) ≤ (m:ℝ) + 1 := by exact_mod_cast (by omega : ⌈6 / a⌉₊ ≤ m + 1)
      linarith
    refine K1Proof.count_bound ha m (by omega) hma T ?_
    exact Nat.floor_le (by positivity)
  exact K1Proof.key hm0 (hP m (by omega)) hC hℓ hloc T hcount act
