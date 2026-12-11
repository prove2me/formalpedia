-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzMetricC2.continuousOn_ricci
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:21:14.394192+00:00
-- url     : https://prove2.me/submissions/5b9e9799-70ad-4d1e-ac4f-13f5c3032655

import Mathlib
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Theorems.hex_2f.hex_73.Thm_SingularityLab_Geometry_LorentzMetricC2_continuousOn_riem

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

variable [FiniteDimensional ℝ E] (M : LorentzMetricC2 E)









@[simp] private theorem riemOp_apply (x v w u : E) : M.riemOp x v w u = M.riem x u v w := rfl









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









/-- The trace expanded in the basis `Module.finBasis` (used only for continuity). -/
private theorem ricci_eq_sum_basis (x v w : E) :
    M.ricci x v w = ∑ i, (Module.finBasis ℝ E).coord i (M.riem x (Module.finBasis ℝ E i) v w) := by
  rw [ricci, LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E)]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]

/-- **Joint continuity of the Ricci tensor** on `U × E × E`. -/
private theorem __p2m_sourceProof_cc78377a0dcf2990 :
    ContinuousOn (fun p : E × E × E => M.ricci p.1 p.2.1 p.2.2) (M.U ×ˢ univ) := by
  have e : (fun p : E × E × E => M.ricci p.1 p.2.1 p.2.2) = fun p =>
      ∑ i, (Module.finBasis ℝ E).coord i (M.riem p.1 (Module.finBasis ℝ E i) p.2.1 p.2.2) :=
    funext fun p => M.ricci_eq_sum_basis p.1 p.2.1 p.2.2
  rw [e]
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hc : Continuous ((Module.finBasis ℝ E).coord i) :=
    LinearMap.continuous_of_finiteDimensional _
  have hr : ContinuousOn (fun p : E × E × E => M.riem p.1 (Module.finBasis ℝ E i) p.2.1 p.2.2)
      (M.U ×ˢ univ) := by
    have hm : MapsTo (fun p : E × E × E => (p.1, Module.finBasis ℝ E i, p.2.1, p.2.2))
        (M.U ×ˢ univ) (M.U ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
    have hcm : Continuous (fun p : E × E × E => (p.1, Module.finBasis ℝ E i, p.2.1, p.2.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.fst.prodMk continuous_snd.snd))
    exact (M.continuousOn_riem.comp hcm.continuousOn hm).congr fun p _ => rfl
  exact hc.comp_continuousOn hr

end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_cc78377a0dcf2990) := @SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_cc78377a0dcf2990
