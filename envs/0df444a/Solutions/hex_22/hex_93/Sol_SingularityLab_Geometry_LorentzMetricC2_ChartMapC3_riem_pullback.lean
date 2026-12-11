-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:20:22.241495+00:00
-- url     : https://prove2.me/submissions/bae1a4d1-a4bc-4479-b0d5-c15cfe0da14e

import Mathlib
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}













variable [FiniteDimensional ℝ E]



















private theorem differentiableAt_Γ (hx : x ∈ M.U) : DifferentiableAt ℝ M.Γ x :=
  (M.contDiffAt_Γ hx).differentiableAt (by simp)







end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2



namespace ChartMapC3







variable {M : LorentzMetricC2 E} (C : M.ChartMapC3) {y : E}











/-- `D²φ` is `C¹` near every point of `V`. -/
private theorem contDiffAt_fderiv_fderiv (hy : y ∈ C.V) :
    ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ C.φ)) y :=
  (C.contDiffAt_fderiv hy).fderiv_right (by norm_num)

private theorem differentiableAt_fderiv_fderiv (hy : y ∈ C.V) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ C.φ)) y :=
  (C.contDiffAt_fderiv_fderiv hy).differentiableAt (by norm_num)





/-- `D³φ` is symmetric in its first two slots (`Dφ ∈ C²`); no fourth derivative is used. -/
private theorem D3φ_symm (hy : y ∈ C.V) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y v u w := by
  rw [(C.contDiffAt_fderiv hy).isSymmSndFDerivAt (by simp) u v]











variable [FiniteDimensional ℝ E]





end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}



namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}

















/-- **Tensoriality of the curvature**: `Dφ (R'(u,v)w) = R(Dφ u, Dφ v)(Dφ w)`. -/
private theorem __p2m_sourceProof_e3d02e3a395a54c0 (hy : y ∈ C.V) (u v w : E) :
    fderiv ℝ C.φ y (C.pullback.riem y u v w) =
      M.riem (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by
  have hx := C.maps y hy
  have hφd : DifferentiableAt ℝ C.φ y := (C.contDiffAt_φ hy).differentiableAt (by norm_num)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) y :=
    (C.contDiffAt_fderiv hy).differentiableAt (by norm_num)
  have hD2d : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ C.φ)) y := C.differentiableAt_fderiv_fderiv hy
  have hΓ' : DifferentiableAt ℝ C.pullback.Γ y := C.pullback.differentiableAt_Γ hy
  have hΓ : DifferentiableAt ℝ M.Γ (C.φ y) := M.differentiableAt_Γ hx
  have key : ∀ z a b : E, fderiv ℝ (fderiv ℝ C.φ) y z (C.pullback.Γ y a b) +
      fderiv ℝ C.φ y (fderiv ℝ C.pullback.Γ y z a b) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y z a b +
        fderiv ℝ M.Γ (C.φ y) (fderiv ℝ C.φ y z) (fderiv ℝ C.φ y a) (fderiv ℝ C.φ y b) +
        M.Γ (C.φ y) (fderiv ℝ (fderiv ℝ C.φ) y z a) (fderiv ℝ C.φ y b) +
        M.Γ (C.φ y) (fderiv ℝ C.φ y a) (fderiv ℝ (fderiv ℝ C.φ) y z b) := by
    intro z a b
    have dL := hasDerivAt_lineC3 hLd z
    have dΓ' := hasDerivAt_lineC3 ((hΓ'.clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)) z
    rw [fderiv_apply₂ hΓ'] at dΓ'
    have dD2 := hasDerivAt_lineC3 ((hD2d.clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)) z
    rw [fderiv_apply₂ hD2d] at dD2
    have dφ := hasDerivAt_lineC3 hφd z
    have dΓφ : HasDerivAt (fun s : ℝ => M.Γ (C.φ (y + s • z)))
        (fderiv ℝ M.Γ (C.φ y) (fderiv ℝ C.φ y z)) 0 := by
      have h := hΓ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) dφ (by simp)
      exact h
    have dLa := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const a)) z
    have dLb := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const b)) z
    rw [fderiv_apply_const hLd] at dLa dLb
    have lhs := dL.clm_apply dΓ'
    have rhs := dD2.fun_add ((dΓφ.clm_apply dLa).clm_apply dLb)
    have heq : (fun s : ℝ => fderiv ℝ C.φ (y + s • z) (C.pullback.Γ (y + s • z) a b)) =ᶠ[𝓝 0]
        fun s => fderiv ℝ (fderiv ℝ C.φ) (y + s • z) a b +
          M.Γ (C.φ (y + s • z)) (fderiv ℝ C.φ (y + s • z) a) (fderiv ℝ C.φ (y + s • z) b) := by
      have hc : ContinuousAt (fun s : ℝ => y + s • z) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      filter_upwards [hc.preimage_mem_nhds (by simpa using C.isOpen_V.mem_nhds hy)] with s hs
      exact C.Γ_pullback_apply hs a b
    have := (lhs.congr_of_eventuallyEq heq.symm).unique rhs
    simp only [_root_.add_apply, zero_smul, add_zero] at this
    rw [this]
    abel
  have hD3 : fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y v u w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y u v w := C.D3φ_symm hy v u w
  have kuvw := key u v w
  have kvuw := key v u w
  have g1 := C.Γ_pullback_apply hy u (C.pullback.Γ y v w)
  have g2 := C.Γ_pullback_apply hy v (C.pullback.Γ y u w)
  have g3 := C.Γ_pullback_apply hy v w
  have g4 := C.Γ_pullback_apply hy u w
  rw [hD3, C.D2φ_symm hy v u] at kvuw
  simp only [riem, map_sub, map_add]
  rw [g1, g2]
  rw [g3, map_add] at g1
  rw [g4] at g2
  simp only [g3, g4, map_add]
  linear_combination (norm := module) kuvw - kvuw



end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.__p2m_sourceProof_e3d02e3a395a54c0) := @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.__p2m_sourceProof_e3d02e3a395a54c0
