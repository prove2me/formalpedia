-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:19:57.768546+00:00
-- url     : https://prove2.me/submissions/c6c99dd3-e34c-4a10-a353-4210e8b8c742

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor
import Theorems.hex_77.hex_19.Thm_LabelSymmetricCollision215_Collision_claim_4_12

open LabelSymmetricCollision215.Collision

namespace L411

attribute [local instance] Classical.propDecidable

variable {N s : ℕ} [NeZero N]

/-- The adjoint of `P_W P_F − P_∩` is `P_F P_W − P_∩`. -/
lemma adjoint_eq :
    (freeTensor N s).starProjection.comp (wTensor N s).starProjection -
        (intersection N s).starProjection = ContinuousLinearMap.adjoint (projectionError N s) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [projectionError, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, inner_sub_right]
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right]

/-- The pointwise bound `‖E u‖² ≤ (2s−2)/N ‖u‖²`. -/
lemma pointwise (hs : 1 ≤ s) (hN : 2 * s ≤ N) (u : H (Tuple N s)) :
    ‖projectionError N s u‖ ^ 2 ≤ (2 * (s : ℝ) - 2) / N * ‖u‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  set PW := (wTensor N s).starProjection
  set PF := (freeTensor N s).starProjection
  set PI := (intersection N s).starProjection
  set v := projectionError N s u with hv
  have hvdef : v = PW (PF u) - PI u := rfl
  have hIW : intersection N s ≤ wTensor N s := inf_le_right
  have hIF : intersection N s ≤ freeTensor N s := inf_le_left
  -- `v ∈ W`
  have hWv : PW v = v := by
    rw [hvdef, map_sub]
    congr 1
    · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    · exact Submodule.starProjection_eq_self_iff.mpr
        (hIW (Submodule.starProjection_apply_mem _ _))
  -- `v ⊥ ∩`
  have hIv : PI v = 0 := by
    have h1 : PI (PW (PF u)) = PI u := by
      have e1 := Submodule.starProjection_comp_starProjection_of_le hIW
      have e2 := Submodule.starProjection_comp_starProjection_of_le hIF
      calc PI (PW (PF u)) = (PI.comp PW) (PF u) := rfl
        _ = PI (PF u) := by rw [e1]
        _ = (PI.comp PF) u := rfl
        _ = PI u := by rw [e2]
    have h2 : PI (PI u) = PI u :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    rw [hvdef, map_sub, h1, h2, sub_self]
  -- `‖v‖² = Re ⟪P_F v, u⟫`
  have hinner : (inner ℂ v v : ℂ) = inner ℂ (PF v) u := by
    calc (inner ℂ v v : ℂ) = inner ℂ v (PW (PF u)) - inner ℂ v (PI u) := by
          rw [← inner_sub_right, ← hvdef]
      _ = inner ℂ (PW v) (PF u) - inner ℂ (PI v) u := by
          rw [Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right]
      _ = inner ℂ v (PF u) := by rw [hWv, hIv, inner_zero_left, sub_zero]
      _ = inner ℂ (PF v) u := by rw [Submodule.inner_starProjection_left_eq_right]
  have hv2 : ‖v‖ ^ 2 ≤ ‖PF v‖ * ‖u‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ) (PF v) u
    rw [← hinner] at h
    rw [inner_self_eq_norm_sq_to_K] at h
    have : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [this] using h
  -- the angle bound `N ‖P_F v‖² ≤ (2s−2) ‖v‖²`
  have hz : (N : ℝ) * ‖PF v‖ ^ 2 ≤ (2 * (s : ℝ) - 2) * ‖v‖ ^ 2 := by
    rcases Nat.lt_or_ge s 2 with hs1 | hs2
    · -- `s = 1`: the free tensors are everything, so `v = 0`
      have hs1' : s = 1 := by omega
      subst hs1'
      have htop : freeTensor N 1 = ⊤ := by
        rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
        intro w hw
        ext y
        have hy : basis y ∈ freeTensor N 1 :=
          Submodule.subset_span ⟨⟨y, fun a b _ => Subsingleton.elim a b⟩, rfl⟩
        have h0 := hw (basis y) hy
        simp [basis, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
        simpa using h0
      have hv0 : v = 0 := by
        have hPF : PF = ContinuousLinearMap.id ℂ _ := by
          simp only [PF, htop, Submodule.starProjection_top]
        have hint : intersection N 1 = wTensor N 1 := by
          simp only [intersection, htop, top_inf_eq]
        rw [hvdef, hPF]
        simp only [ContinuousLinearMap.id_apply, PI, PW, hint, sub_self]
      rw [hv0, map_zero, norm_zero]
      simp
    · have h := claim_4_12 N s hs2 hN u
      simp only at h
      have hpy : ‖v‖ ^ 2 = ‖PF v‖ ^ 2 + ‖v - PF v‖ ^ 2 := by
        have horth : inner ℂ (PF v) (v - PF v) = 0 := by
          rw [← inner_conj_symm, Submodule.starProjection_inner_eq_zero _ _
            (Submodule.starProjection_apply_mem _ _), map_zero]
        have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (PF v) (v - PF v) horth
        rw [add_sub_cancel] at this
        nlinarith [this]
      rw [hpy]
      nlinarith [h]
  -- combine
  have hfac : 0 ≤ (2 * (s : ℝ) - 2) / N := by
    apply div_nonneg _ hNpos.le
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · rw [← h0]
    have : 0 ≤ (2 * (s : ℝ) - 2) / N * ‖u‖ ^ 2 := mul_nonneg hfac (sq_nonneg _)
    simpa using this
  · -- `‖v‖⁴ ≤ ‖P_F v‖² ‖u‖² ≤ (2s−2)/N ‖v‖² ‖u‖²`
    have h4 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ (2 * (s : ℝ) - 2) / N * ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
      have e1 : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖PF v‖ ^ 2 * ‖u‖ ^ 2 := by
        have := mul_self_le_mul_self (by positivity) hv2
        nlinarith [this]
      have e2 : ‖PF v‖ ^ 2 ≤ (2 * (s : ℝ) - 2) / N * ‖v‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
        linarith
      nlinarith [e1, e2, sq_nonneg ‖u‖]
    have hv2pos : 0 < ‖v‖ ^ 2 := by positivity
    have := le_of_mul_le_mul_left (by linarith [h4] : ‖v‖ ^ 2 * ‖v‖ ^ 2 ≤
      ‖v‖ ^ 2 * ((2 * (s : ℝ) - 2) / N * ‖u‖ ^ 2)) hv2pos
    exact this

end L411

open L411 in
/-- Magniez–Zur, Lemma 4.11, PDF 27 / printed 25. -/
theorem solution (N s : ℕ) [NeZero N] (hs : 1 ≤ s) (hN : 2*s ≤ N) :
    ‖(freeTensor N s).starProjection.comp (wTensor N s).starProjection -
        (intersection N s).starProjection‖^2 = ‖projectionError N s‖^2 ∧
    ‖projectionError N s‖^2 ≤ (2*(s : ℝ)-2) / N ∧
    (∀ u : H (Tuple N s), u ∈ (intersection N s)ᗮ →
      ‖(freeTensor N s).starProjection ((wTensor N s).starProjection u)‖^2 ≤
        (2*(s : ℝ)-2) / N * ‖u‖^2) := by
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hfac : 0 ≤ (2 * (s : ℝ) - 2) / N := by
    apply div_nonneg _ hNpos.le
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have h1 : ‖(freeTensor N s).starProjection.comp (wTensor N s).starProjection -
      (intersection N s).starProjection‖ = ‖projectionError N s‖ := by
    rw [adjoint_eq]
    exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _
  have h2 : ‖projectionError N s‖ ≤ Real.sqrt ((2 * (s : ℝ) - 2) / N) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    have e : Real.sqrt ((2 * (s : ℝ) - 2) / N * ‖u‖ ^ 2) =
        Real.sqrt ((2 * (s : ℝ) - 2) / N) * ‖u‖ := by
      rw [Real.sqrt_mul hfac, Real.sqrt_sq (norm_nonneg _)]
    have h' := Real.sqrt_le_sqrt (pointwise hs hN u)
    rwa [Real.sqrt_sq (norm_nonneg _), e] at h'
  have h2' : ‖projectionError N s‖ ^ 2 ≤ (2 * (s : ℝ) - 2) / N := by
    calc ‖projectionError N s‖ ^ 2 ≤ (Real.sqrt ((2 * (s : ℝ) - 2) / N)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = (2 * (s : ℝ) - 2) / N := Real.sq_sqrt hfac
  refine ⟨by rw [h1], h2', ?_⟩
  intro u hu
  have hPI : (intersection N s).starProjection u = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hu
  have e : (freeTensor N s).starProjection ((wTensor N s).starProjection u) =
      ((freeTensor N s).starProjection.comp (wTensor N s).starProjection -
        (intersection N s).starProjection) u := by
    simp [hPI]
  rw [e]
  have hb := ContinuousLinearMap.le_opNorm ((freeTensor N s).starProjection.comp
    (wTensor N s).starProjection - (intersection N s).starProjection) u
  rw [h1] at hb
  calc ‖((freeTensor N s).starProjection.comp (wTensor N s).starProjection -
        (intersection N s).starProjection) u‖ ^ 2
      ≤ (‖projectionError N s‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = ‖projectionError N s‖ ^ 2 * ‖u‖ ^ 2 := by ring
    _ ≤ (2 * (s : ℝ) - 2) / N * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2' (sq_nonneg _)
