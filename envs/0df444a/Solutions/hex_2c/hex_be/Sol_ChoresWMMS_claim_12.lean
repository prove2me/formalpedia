-- Prove2me | solution 1 for ChoresWMMS.claim_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:45.663695+00:00
-- url     : https://prove2.me/submissions/7656ddd1-7c3e-47fd-9fd0-19b7dd513541

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

namespace Red

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem wmms_le_of (I : Instance N M) (i : N) (hw : 0 ≤ I.w i) (A : M → N) :
    WMMS I i ≤ I.w i * unfairness I i A := by
  unfold WMMS
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ A)) hw

theorem unfairness_le (I : Instance N M) (i : N) (A : M → N) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) / I.w j ≤ c) : unfairness I i A ≤ c :=
  Finset.sup'_le _ _ (fun j _ => h j)

/-- A partition all of whose bundles satisfy `v_i(A_j) ≤ c · w_j` bounds `WMMS_i ≤ c w_i`. -/
theorem wmms_le_partition (I : Instance N M) (hw : ∀ j, 0 < I.w j) (i : N) (A : M → N) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) ≤ c * I.w j) : WMMS I i ≤ I.w i * c := by
  calc WMMS I i ≤ I.w i * unfairness I i A := wmms_le_of I i (hw i).le A
    _ ≤ I.w i * c := by
        apply mul_le_mul_of_nonneg_left _ (hw i).le
        apply unfairness_le
        intro j
        rw [div_le_iff₀ (hw j)]
        exact h j

theorem cost_nonneg (I : Instance N M) (hI : I.Valid) (i : N) (S : Finset M) : 0 ≤ I.cost i S :=
  Finset.sum_nonneg (fun e _ => hI.2 i e)

theorem cost_mono (I : Instance N M) (hI : I.Valid) (i : N) {S T : Finset M} (h : S ⊆ T) :
    I.cost i S ≤ I.cost i T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hI.2 i e)

theorem unfairness_nonneg (I : Instance N M) (hI : I.Valid) (i : N) (A : M → N) :
    0 ≤ unfairness I i A := by
  obtain ⟨j⟩ := ‹Nonempty N›
  exact le_trans (div_nonneg (cost_nonneg I hI i _) (hI.1 j).le)
    (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j))

theorem wmms_nonneg (I : Instance N M) (hI : I.Valid) (i : N) : 0 ≤ WMMS I i := by
  unfold WMMS
  apply mul_nonneg (hI.1 i).le
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  rw [hA]; exact unfairness_nonneg I hI i A

/-- Scaling weights by `a > 0` and agent `i`'s costs by `b ≥ 0`. -/
theorem unfairness_scale (I J : Instance N M) (i : N) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ j, J.w j = a * I.w j) (hv : ∀ e, J.v i e = b * I.v i e) (A : M → N) :
    unfairness J i A = (b / a) * unfairness I i A := by
  unfold unfairness
  have hmono : Monotone (fun x : ℝ => (b / a) * x) :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (div_nonneg hb ha.le)
  rw [Finset.apply_sup'_eq_sup'_comp _ _ (fun x y => Monotone.map_sup hmono x y)]
  congr 1; ext j
  simp only [Function.comp, Instance.cost, hv, hw, ← Finset.mul_sum]
  field_simp

theorem wmms_scale (I J : Instance N M) (i : N) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ j, J.w j = a * I.w j) (hv : ∀ e, J.v i e = b * I.v i e) :
    WMMS J i = b * WMMS I i := by
  unfold WMMS
  simp only [unfairness_scale I J i a b ha hb hw hv]
  have hmono : Monotone (fun x : ℝ => (b / a) * x) :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (div_nonneg hb ha.le)
  rw [show (fun A : M → N => b / a * unfairness I i A) = (fun x => b / a * x) ∘
    (fun A => unfairness I i A) from rfl,
    ← Finset.apply_inf'_eq_inf'_comp _ _ (fun x y => Monotone.map_inf hmono x y), hw i]
  field_simp

end Red

open Red

/-- Claim 11. -/
theorem claim_11' {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (α : ℝ) (hα : 1 ≤ α)
    (A : M → N) (i : N) :
    (rescale I).cost i (bundle A i) ≤ α * WMMS (rescale I) i ↔
      I.cost i (bundle A i) ≤ α * WMMS I i := by
  have hS : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hI.1 l) univ_nonempty
  set c := I.cost i univ
  have hc : 0 ≤ c := cost_nonneg I hI i univ
  have hw : ∀ j, (rescale I).w j = (∑ l, I.w l)⁻¹ * I.w j := fun j => by
    simp [rescale, div_eq_inv_mul]
  have hv : ∀ e, (rescale I).v i e = c⁻¹ * I.v i e := fun e => by
    simp [rescale, div_eq_inv_mul, c]
  have hcost : (rescale I).cost i (bundle A i) = c⁻¹ * I.cost i (bundle A i) := by
    simp only [Instance.cost, hv, ← Finset.mul_sum]
  rw [hcost, wmms_scale I (rescale I) i _ _ (inv_pos.mpr hS) (inv_nonneg.mpr hc) hw hv]
  rcases hc.lt_or_eq with hc' | hc'
  · rw [← mul_assoc, mul_comm α, mul_assoc]
    exact mul_le_mul_iff_right₀ (inv_pos.mpr hc')
  · rw [← hc', inv_zero, zero_mul, zero_mul, mul_zero]
    simp only [le_refl, true_iff]
    have h1 : I.cost i (bundle A i) ≤ c := cost_mono I hI i (Finset.subset_univ _)
    have h2 := wmms_nonneg I hI i
    rw [← hc'] at h1
    nlinarith

namespace Red

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

/-- Rounding up to a power-of-`1/2` multiple of `W`: `x ≤ W/2^p < 2x`. -/
theorem roundW_bounds (W x : ℝ) (hW : 0 < W) (hx : 0 < x) :
    x ≤ W / 2 ^ ⌊Real.logb (1 / 2) (x / W)⌋ ∧ W / 2 ^ ⌊Real.logb (1 / 2) (x / W)⌋ < 2 * x := by
  set y := x / W with hy
  have hy0 : 0 < y := div_pos hx hW
  set L := Real.logb (1 / 2) y
  set p := ⌊L⌋
  have hL : (2 : ℝ) ^ L = y⁻¹ := by
    have h1 : ((1 : ℝ) / 2) ^ L = y := Real.rpow_logb (by norm_num) (by norm_num) hy0
    rw [one_div, Real.inv_rpow (by norm_num)] at h1
    rw [← h1, inv_inv]
  have hp : (2 : ℝ) ^ p = (2 : ℝ) ^ (p : ℝ) := (Real.rpow_intCast 2 p).symm
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hle : (2 : ℝ) ^ (p : ℝ) ≤ 2 ^ L :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le L)
  have hlt : (2 : ℝ) ^ L < 2 ^ ((p : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one L)
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at hlt
  rw [← hp, hL] at hle
  rw [← hp, hL] at hlt
  have hyW : y⁻¹ = W / x := by rw [hy, inv_div]
  rw [hyW] at hle hlt
  constructor
  · rw [le_div_iff₀ h2p]
    rw [le_div_iff₀ hx] at hle
    linarith
  · rw [div_lt_iff₀ h2p]
    rw [div_lt_iff₀ hx] at hlt
    linarith

theorem wmax_ge (I : Instance N M) (j : N) : I.w j ≤ wmax I :=
  Finset.le_sup' I.w (Finset.mem_univ j)

theorem wmax_pos (I : Instance N M) (hI : I.Valid) : 0 < wmax I := by
  obtain ⟨j⟩ := ‹Nonempty N›
  exact lt_of_lt_of_le (hI.1 j) (wmax_ge I j)

theorem exists_opt (I : Instance N M) (i : N) :
    ∃ B : M → N, WMMS I i = I.w i * unfairness I i B := by
  obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  exact ⟨B, by unfold WMMS; rw [hB]⟩

end Red

/-- Claim 9. -/
theorem claim_9' {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) :
    WMMS (roundWeights I) i ≤ 2 * WMMS I i := by
  have hW := wmax_pos I hI
  have hb : ∀ j, I.w j ≤ (roundWeights I).w j ∧ (roundWeights I).w j < 2 * I.w j :=
    fun j => roundW_bounds (wmax I) (I.w j) hW (hI.1 j)
  obtain ⟨B, hB⟩ := exists_opt I i
  have hpos : ∀ j, 0 < (roundWeights I).w j := fun j => lt_of_lt_of_le (hI.1 j) (hb j).1
  calc WMMS (roundWeights I) i ≤ (roundWeights I).w i * unfairness (roundWeights I) i B :=
        wmms_le_of _ i (hpos i).le B
    _ ≤ (2 * I.w i) * unfairness I i B := by
        apply mul_le_mul (hb i).2.le _ (unfairness_nonneg _ ⟨hpos, hI.2⟩ i B) (by linarith [hI.1 i])
        apply unfairness_le
        intro j
        have h1 : (roundWeights I).cost i (bundle B j) = I.cost i (bundle B j) := rfl
        rw [h1]
        calc I.cost i (bundle B j) / (roundWeights I).w j ≤ I.cost i (bundle B j) / I.w j :=
              div_le_div_of_nonneg_left (cost_nonneg I hI i _) (hI.1 j) (hb j).1
          _ ≤ unfairness I i B :=
              Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j)
    _ = 2 * WMMS I i := by rw [hB]; ring

namespace Red

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem cost_filter_inl {X : Type} [Fintype X] (v : M ⊕ X → ℝ) (A : M ⊕ X → N) (i : N)
    (hv : ∀ x, 0 ≤ v (Sum.inr x)) :
    ∑ e ∈ univ.filter (fun e => A (Sum.inl e) = i), v (Sum.inl e) ≤
      ∑ x ∈ univ.filter (fun x => A x = i), v x := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
  have : 0 ≤ ∑ x : X, if A (Sum.inr x) = i then v (Sum.inr x) else 0 :=
    Finset.sum_nonneg (fun x _ => by split_ifs; exacts [hv x, le_refl 0])
  linarith

end Red

theorem comp_nonneg {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (i j : N) :
    I.cost i (bundle (B i) j) ≤ WMMS I i / I.w i * I.w j := by
  have := hB i j
  rwa [div_le_iff₀ (hI.1 j)] at this

/-- Claim 10. -/
theorem claim_10' {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (α : ℝ) (hα : 1 ≤ α)
    (A : M ⊕ (N × N) → N) (i : N)
    (h : (addWMMSCompensation I B).cost i (bundle A i) ≤
      α * WMMS (addWMMSCompensation I B) i) :
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ α * WMMS I i := by
  set J := addWMMSCompensation I B
  have h1 : I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ J.cost i (bundle A i) := by
    unfold Instance.cost bundle
    apply cost_filter_inl (fun x => J.v i x) A i
    rintro ⟨i', j⟩
    simp only [J, addWMMSCompensation]
    split_ifs with h
    · subst h; linarith [comp_nonneg I hI B hB i' j]
    · exact le_refl 0
  have h2 : WMMS J i ≤ WMMS I i := by
    have := wmms_le_partition J hI.1 i (fun x => match x with
      | Sum.inl e => B i e
      | Sum.inr (_, j) => j) (WMMS I i / I.w i) (fun j => by
        unfold Instance.cost bundle
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [J, addWMMSCompensation]
        have : ∀ x : N, (∑ y : N, if y = j then (if x = i then WMMS I i / I.w i * I.w y -
            I.cost i (bundle (B i) y) else 0) else 0) =
            if x = i then WMMS I i / I.w i * I.w j - I.cost i (bundle (B i) j) else 0 := by
          intro x; rw [Finset.sum_ite_eq' univ j]; simp
        simp only [this, Finset.sum_ite_eq' univ i, Finset.mem_univ, if_true]
        have hc : ∑ e, (if B i e = j then I.v i e else 0) = I.cost i (bundle (B i) j) := by
          unfold Instance.cost bundle; rw [Finset.sum_filter]
        rw [hc]; simp [J, addWMMSCompensation])
    have hwi : J.w i = I.w i := rfl
    rw [hwi] at this
    rw [mul_div_cancel₀ _ (hI.1 i).ne'] at this
    exact this
  calc _ ≤ J.cost i (bundle A i) := h1
    _ ≤ α * WMMS J i := h
    _ ≤ α * WMMS I i := mul_le_mul_of_nonneg_left h2 (by linarith)

namespace Red

theorem roundDown_bounds (w₁ x : ℝ) (hw : 0 < w₁) (hx : 0 ≤ x) :
    0 ≤ roundDownCost w₁ x ∧ roundDownCost w₁ x ≤ x ∧ x ≤ 2 * roundDownCost w₁ x := by
  unfold roundDownCost
  rcases hx.lt_or_eq with hx' | hx'
  · rw [if_neg hx'.ne']
    set y := x / w₁ with hy
    have hy0 : 0 < y := div_pos hx' hw
    set L := Real.logb (1 / 2) y
    set q := ⌈L⌉
    have hL : (2 : ℝ) ^ L = y⁻¹ := by
      have h1 : ((1 : ℝ) / 2) ^ L = y := Real.rpow_logb (by norm_num) (by norm_num) hy0
      rw [one_div, Real.inv_rpow (by norm_num)] at h1
      rw [← h1, inv_inv]
    have hq : (2 : ℝ) ^ q = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_intCast 2 q).symm
    have h2q : (0 : ℝ) < 2 ^ q := by positivity
    have hle : (2 : ℝ) ^ L ≤ 2 ^ (q : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil L)
    have hlt : (2 : ℝ) ^ (q : ℝ) < 2 ^ (L + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.ceil_lt_add_one L)
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at hlt
    rw [← hq, hL] at hle
    rw [← hq, hL] at hlt
    have hyW : y⁻¹ = w₁ / x := by rw [hy, inv_div]
    rw [hyW] at hle hlt
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ h2q]
      rw [div_le_iff₀ hx'] at hle
      linarith
    · rw [mul_div_assoc', le_div_iff₀ h2q]
      rw [div_mul_eq_mul_div, lt_div_iff₀ hx'] at hlt
      linarith
  · subst hx'; simp

end Red

/-- Claim 12. -/
theorem claim_12' {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (qs : N → N → List ℕ)
    (hqs : IsRoundingCompensation I B qs) (α : ℝ) (hα : 1 ≤ α)
    (A : RoundedItems N M qs → N) (i : N)
    (h : (roundValues I qs).cost i (bundle A i) ≤ α * WMMS (roundValues I qs) i) :
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ 2 * α * WMMS I i := by
  set J := roundValues I qs
  have hW := wmax_pos I hI
  have hrd := fun e => roundDown_bounds (wmax I) (I.v i e) hW (hI.2 i e)
  have h1 : I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ 2 * J.cost i (bundle A i) := by
    calc I.cost i (univ.filter fun e => A (Sum.inl e) = i)
        ≤ 2 * ∑ e ∈ univ.filter (fun e => A (Sum.inl e) = i), J.v i (Sum.inl e) := by
          unfold Instance.cost
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro e _
          exact (hrd e).2.2
      _ ≤ 2 * J.cost i (bundle A i) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          unfold Instance.cost bundle
          apply cost_filter_inl (fun x => J.v i x) A i
          rintro ⟨⟨i', j⟩, t⟩
          simp only [J, roundValues]
          split_ifs
          · positivity
          · exact le_refl 0
  have h2 : WMMS J i ≤ WMMS I i := by
    have := wmms_le_partition J hI.1 i (fun x => match x with
      | Sum.inl e => B i e
      | Sum.inr ⟨(_, j), _⟩ => j) (WMMS I i / I.w i) (fun j => by
        unfold Instance.cost bundle
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
        rw [Finset.sum_eq_single (i, j)]
        · simp only [J, roundValues, if_true]
          simp only [List.get_eq_getElem]
          rw [Fin.sum_univ_fun_getElem (qs i j) (fun q => wmax I / 2 ^ q)]
          have hq := (hqs i j).2
          have hc : ∑ e, (if B i e = j then roundDownCost (wmax I) (I.v i e) else 0) =
              ∑ e ∈ bundle (B i) j, roundDownCost (wmax I) (I.v i e) := by
            unfold bundle; rw [Finset.sum_filter]
          rw [hc, hq]
          have := comp_nonneg I hI B hB i j
          linarith
        · rintro ⟨i', j'⟩ _ hne
          apply Finset.sum_eq_zero
          intro t _
          simp only [J, roundValues]
          by_cases hj : j' = j
          · subst hj
            have : i' ≠ i := fun h => hne (by rw [h])
            simp [this]
          · simp [hj]
        · simp)
    have hwi : J.w i = I.w i := rfl
    rw [hwi, mul_div_cancel₀ _ (hI.1 i).ne'] at this
    exact this
  calc _ ≤ 2 * J.cost i (bundle A i) := h1
    _ ≤ 2 * (α * WMMS J i) := by linarith
    _ ≤ 2 * (α * WMMS I i) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 2 * α * WMMS I i := by ring

end ChoresWMMS

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining I i (B i)) (qs : N → N → List ℕ)
    (hqs : IsRoundingCompensation I B qs) (α : ℝ) (hα : 1 ≤ α)
    (A : RoundedItems N M qs → N) (i : N)
    (h : (roundValues I qs).cost i (bundle A i) ≤ α * WMMS (roundValues I qs) i) :
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ 2 * α * WMMS I i :=
  claim_12' I hI B hB qs hqs α hα A i h
