-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Germ.isLowUni_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:08.180976+00:00
-- url     : https://prove2.me/submissions/cae40d93-eb7f-4300-bbb2-e141f99a3015

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_21.hex_52.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_mk_diag
import Theorems.hex_61.hex_75.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_mk_neg
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_50.hex_b4.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_mk_diag
import Theorems.hex_c2.hex_a1.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_mk_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open scoped Topology
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Germ
variable {K : Type} [CommRing K] {n : ℕ}
namespace Formalism.MainNotions.LocalOrbitGerms.Germ
theorem _root_.solution (P : Fin n × Fin n → Prop) [DecidablePred P] (hP : ∀ p, P p → p.2 < p.1)
    (x : {p // P p} → K) : IsLowUni (mk P x) := by
  refine ⟨fun i j hij => ?_, mk_diag P x⟩
  have hij' : i < j := hij
  exact mk_neg P x hij'.ne (fun hp => lt_asymm hij' (hP (i, j) hp))
end Formalism.MainNotions.LocalOrbitGerms.Germ
