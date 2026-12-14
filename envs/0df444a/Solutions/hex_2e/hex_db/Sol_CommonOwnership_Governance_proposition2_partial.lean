-- Prove2me | solution 1 for CommonOwnership.Governance.proposition2_partial
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:43.404513+00:00
-- url     : https://prove2.me/submissions/4f456c1e-e36e-4657-bb17-ee005a91eea6

import Mathlib
import Definitions.hex_12.hex_9b.Def_CommonOwnership_Governance_Model

open CommonOwnership.Governance Set Filter
open scoped Topology

-- A stake that matches marginal cost implements the given monitoring level,
-- including the endpoint m = 0.
private lemma implements_monitoring {C mstar : ℝ → ℝ} {ξ β t m : ℝ}
    (hcv : StrictConvexOn ℝ (Icc (0 : ℝ) 1) C) (hd : Differentiable ℝ C)
    (hm : IsOptMonitoring C ξ β mstar) (ht : t ∈ Icc 0 β) (hx : m ∈ Icc 0 1)
    (he : deriv C m = t * ξ) : mstar t = m := by
  obtain ⟨hy, hopt⟩ := hm t ht
  have h := hopt m hx
  unfold monitorObj at h
  rcases lt_trichotomy (mstar t) m with hlt | heq | hgt
  · have hs := hcv.slope_lt_deriv hy hx hlt (hd m)
    rw [slope_def_field, he, div_lt_iff₀ (sub_pos.mpr hlt)] at hs
    linarith only [hs, h]
  · exact heq
  · have hs := hcv.deriv_lt_slope hx hy hgt (hd m)
    rw [slope_def_field, he, lt_div_iff₀ (sub_pos.mpr hgt)] at hs
    linarith only [hs, h]

private lemma buyout_weight {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    lam θ β β = 1 ∧ HasDerivAt (lam θ β) 0 β := by
  have hn : θ * β ^ 2 ≠ 0 := by positivity
  constructor
  · simp [lam, div_self hn]
  · have hi := hasDerivAt_id' β
    have ha := (hi.pow 2).const_mul θ
    have hb := ((hi.const_sub β).pow 2).add ha
    have hh := ha.div hb (by simpa using hn)
    simpa [Pi.div_def, Pi.add_def, Pi.pow_def, mul_comm] using! hh

-- Parametrize ownership by monitoring. The profit factor is stationary at zero.
private lemma surplus_derivative {C P u : ℝ → ℝ} {θ β ξ d : ℝ}
    (hθ : 0 < θ) (hβ : 0 < β) (hC : HasDerivAt C 0 0)
    (hPd : DifferentiableAt ℝ P 1) (hu : HasDerivAt u d 0) (hu0 : u 0 = β) :
    HasDerivAt (fun m => monitorObj C ξ β m * P (lam θ β (u m))) (β * ξ * P 1) 0 := by
  obtain ⟨hl, hdl⟩ := buyout_weight hθ hβ
  have hp : HasDerivAt (P ∘ lam θ β) 0 β := by
    simpa using hPd.hasDerivAt.comp_of_eq β hdl hl.symm
  have hpu : HasDerivAt (fun m => P (lam θ β (u m))) 0 0 := by
    simpa [Function.comp_def] using hp.comp_of_eq 0 hu hu0.symm
  have hv : HasDerivAt (monitorObj C ξ β) (β * ξ) 0 := by
    have hi := hasDerivAt_id' (0 : ℝ)
    simpa [Pi.sub_def] using!
      (((((hi.const_sub 1).const_mul ξ).const_sub 1).const_mul β).sub hC)
  simpa [Pi.mul_def, hu0, hl] using hv.mul hpu

theorem solution (θ β ξ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (C : ℝ → ℝ) (hC : ContDiff ℝ 2 C) (hC0 : C 0 = 0) (hC'0 : deriv C 0 = 0)
    (hC'1 : ξ < deriv C 1) (hC'' : ∀ m ∈ Set.Icc (0:ℝ) 1, 0 < deriv (deriv C) m)
    (mstar : ℝ → ℝ) (hm : IsOptMonitoring C ξ β mstar)
    (P : ℝ → ℝ) (hPd : DifferentiableAt ℝ P 1) (hP1 : 0 < P 1)
    (s : ℝ) (hs : IsEqOwnership (jointSurplus C mstar P θ β ξ) β s) : 0 ≤ s ∧ s < β := by
  refine ⟨hs.1.1, lt_of_le_of_ne hs.1.2 ?_⟩
  intro heq
  subst s
  have hd : Differentiable ℝ C := hC.differentiable (by norm_num)
  have hcv : StrictConvexOn ℝ (Icc (0 : ℝ) 1) C :=
    strictConvexOn_of_deriv2_pos' (convex_Icc ..) hC.continuous.continuousOn hC''
  let t := fun m => deriv C m / ξ
  let u := fun m => β - t m
  let F := fun m => monitorObj C ξ β m * P (lam θ β (u m))
  have ht0 : t 0 = 0 := by simp [t, hC'0]
  have hu0 : u 0 = β := by simp [u, ht0]
  have ht : HasDerivAt t (deriv (deriv C) 0 / ξ) 0 :=
    (hC.differentiable_deriv_two 0).hasDerivAt.div_const ξ
  have hF : HasDerivAt F (β * ξ * P 1) 0 :=
    surplus_derivative hθ hβ (by simpa [hC'0] using (hd 0).hasDerivAt)
      hPd (ht.const_sub β) hu0
  have hrep (m : ℝ) (hm' : m ∈ Icc 0 1) (ht' : t m ∈ Icc 0 β) :
      jointSurplus C mstar P θ β ξ (u m) = F m := by
    have he := implements_monitoring hcv hd hm ht' hm' (div_mul_cancel₀ _ hξ.ne').symm
    unfold jointSurplus nuStar
    rw [show β - u m = t m by simp [u], he]
    rfl
  have hsmall : ∀ᶠ m in 𝓝[>] (0 : ℝ), t m < β :=
    (ht.continuousAt.eventually (gt_mem_nhds (ht0.trans_lt hβ))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < slope F 0 m :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hF).2.eventually
      (lt_mem_nhds (by positivity))
  have hi : ∀ᶠ m in 𝓝[>] (0 : ℝ), m ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨m, hmi, htm, hfm⟩ := (hi.and (hsmall.and hpos)).exists
  have hm' : m ∈ Icc (0 : ℝ) 1 := ⟨hmi.1.le, hmi.2.le⟩
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have htm0 : 0 < t m := by
    have hc := hcv.strictMonoOn_deriv (fun x _ => hd x) hz hm' hmi.1
    rw [hC'0] at hc
    exact div_pos hc hξ
  have hle := hs.2 (u m) ⟨sub_nonneg.mpr htm.le, sub_le_self _ htm0.le⟩
  have hzero := hrep 0 hz (by rw [ht0]; exact ⟨le_rfl, hβ.le⟩)
  rw [hu0] at hzero
  rw [hrep m hm' ⟨htm0.le, htm.le⟩, hzero] at hle
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hmi.1)] at hfm
  linarith only [hle, hfm]
