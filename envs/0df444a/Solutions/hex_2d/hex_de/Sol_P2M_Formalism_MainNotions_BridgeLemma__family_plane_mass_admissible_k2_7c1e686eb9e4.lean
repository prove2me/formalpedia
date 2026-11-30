-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__family_plane_mass_admissible_k2_7c1e686eb9e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:41:40.567984+00:00
-- url     : https://prove2.me/submissions/6213847b-3414-47c3-80af-95ab85cd8271

import Definitions.hex_9e.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_TraceInnerPosOfOrthonormalPair
import Definitions.hex_ef.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsSmallMemFractionalIdeal
import Definitions.hex_8f.hex_8c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_8b.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PlaneMassBoundOfFacts
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Theorems.hex_fc.hex_76.Thm_P2M_Formalism_MainNotions_BridgeLemma__plane_mass_bound_K2_0dd2880c5e70
import Theorems.hex_a5.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__plane_mass_constant_le_sq_ab738e56b31c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution : LatticeIndexAndWeightTheory.FamilyRankTwoMassHyp Fm := fun _ _ _ _ _ _ =>
  ⟨55 * max 1 (1 / sCl Fm), 0, fun _ _ _ => plane_mass_bound_K2 _ _ _ _ _ _ _ _ _ _ _ (plane_mass_constant_le_sq _)⟩
end Formalism.MainNotions.BridgeLemma₂
