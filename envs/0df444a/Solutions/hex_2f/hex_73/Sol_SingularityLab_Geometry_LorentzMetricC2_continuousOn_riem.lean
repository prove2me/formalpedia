-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:20:30.106196+00:00
-- url     : https://prove2.me/submissions/d6a95c7e-de52-4fab-8bfd-832bf930b607

import Mathlib
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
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
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk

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

private theorem continuousAt_Γ (hx : x ∈ M.U) : ContinuousAt M.Γ x :=
  (M.differentiableAt_Γ hx).continuousAt

/-- `DΓ` is continuous at every point of `U`. -/
private theorem continuousAt_fderiv_Γ (hx : x ∈ M.U) : ContinuousAt (fderiv ℝ M.Γ) x :=
  (M.contDiffAt_Γ hx).continuousAt_fderiv (by simp)



end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}







/-- **Joint continuity of the Riemann tensor** on `U × E × E × E`. -/
private theorem __p2m_sourceProof_088c398a31e193b7 :
    ContinuousOn (fun p : E × E × E × E => M.riem p.1 p.2.1 p.2.2.1 p.2.2.2) (M.U ×ˢ univ) := by
  rintro p ⟨hp, -⟩
  apply ContinuousAt.continuousWithinAt
  have hD : ContinuousAt (fun p : E × E × E × E => fderiv ℝ M.Γ p.1) p :=
    (M.continuousAt_fderiv_Γ hp).comp continuousAt_fst
  have hG : ContinuousAt (fun p : E × E × E × E => M.Γ p.1) p :=
    (M.continuousAt_Γ hp).comp continuousAt_fst
  have hu : ContinuousAt (fun p : E × E × E × E => p.2.1) p := continuousAt_snd.fst
  have hv : ContinuousAt (fun p : E × E × E × E => p.2.2.1) p := continuousAt_snd.snd.fst
  have hw : ContinuousAt (fun p : E × E × E × E => p.2.2.2) p := continuousAt_snd.snd.snd
  simp only [riem]
  exact ((((hD.clm_apply hu).clm_apply hv).clm_apply hw).sub
    (((hD.clm_apply hv).clm_apply hu).clm_apply hw)).add
      ((hG.clm_apply hu).clm_apply ((hG.clm_apply hv).clm_apply hw)) |>.sub
      ((hG.clm_apply hv).clm_apply ((hG.clm_apply hu).clm_apply hw))





end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_088c398a31e193b7) := @SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_088c398a31e193b7
