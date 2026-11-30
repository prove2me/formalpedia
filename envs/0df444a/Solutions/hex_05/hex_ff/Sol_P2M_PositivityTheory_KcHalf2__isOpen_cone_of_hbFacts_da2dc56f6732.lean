-- Prove2me | solution 1 for P2M_PositivityTheory_KcHalf2__isOpen_cone_of_hbFacts_da2dc56f6732
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:19.272515+00:00
-- url     : https://prove2.me/submissions/9a8263e0-cb31-46a3-a89a-b2dbc9e98562

import Mathlib
import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_c0.hex_e4.Def_PositivityTheory_Representations_BoundaryCones_ArchimedeanCones_ConeOverlaps_OpenConeCriteria_OpenConeFormulation_IsOpenConeInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff ComplexOrder
open PositivityTheory PositivityTheory.KcHalf2₂
open PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgTw (Mat hb)
namespace PositivityTheory.KcHalf2₂
theorem _root_.solution {n : ℕ} (hH : HbFacts) : IsOpen (cone n) := by
  rw [isOpen_iff_mem_nhds]
  intro v₀ hv₀
  have hpd : (hOf v₀).PosDef := hv₀
  have hc : Continuous fun p : (Fin n × Fin n → ℝ) × (Fin n → ℂ) =>
      (star p.2 ⬝ᵥ (hOf p.1 *ᵥ p.2)).re := by
    unfold hOf
    fun_prop
  have hK : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ x ∈ Metric.sphere (0 : Fin n → ℂ) 1, 0 < (star x ⬝ᵥ (hOf v *ᵥ x)).re := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hx
      exact zero_ne_one hx
    have h0 : 0 < (star x ⬝ᵥ (hOf v₀ *ᵥ x)).re := (Complex.pos_iff.1 (hpd.dotProduct_mulVec_pos hx0)).1
    exact hc.continuousAt (x := (v₀, x)) |>.eventually (lt_mem_nhds h0)
  filter_upwards [hev] with v hv
  show (hOf v).PosDef
  have hherm : (hOf v).IsHermitian := (hH n).2.2.2.2.1 v
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : Fin n → ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hu
  have hus : u ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnx.ne']
  have hxu : x = ((‖x‖ : ℝ) : ℂ) • u := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnx.ne', Complex.ofReal_one, one_smul]
  have hq : star x ⬝ᵥ (hOf v *ᵥ x) = ((‖x‖ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (hOf v *ᵥ u)) := by
    conv_lhs => rw [hxu]
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [Complex.pos_iff]
  refine ⟨?_, ?_⟩
  · rw [hq, Complex.re_ofReal_mul]
    exact mul_pos (by positivity) (hv u hus)
  · have h := hherm.im_star_dotProduct_mulVec_self x
    exact h.symm
end PositivityTheory.KcHalf2₂
