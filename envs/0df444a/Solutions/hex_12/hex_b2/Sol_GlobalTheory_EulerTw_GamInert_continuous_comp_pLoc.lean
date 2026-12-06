-- Prove2me | solution 1 for GlobalTheory.EulerTw.GamInert.continuous_comp_pLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:48:05.232709+00:00
-- url     : https://prove2.me/submissions/687377f2-28ee-4625-bb6a-46f8d0a0f6f9

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_3a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnitaryGroupIsoGl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_QNorm_NormOpen_continuous_eval
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.EulerTw
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw GlobalTheory.EulerTw.GamInert
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
omit [IsCMField E]
namespace GlobalTheory.EulerTw.GamInert
theorem _root_.solution (w : Pl E) :
    Continuous (GeneralLinearGroup.map (n := Fin n) (pLoc E w)) :=
  Continuous.units_map _ (continuous_id.matrix_map
    (RestrictedProduct.continuous_eval (R := fun v : Pl E => v.adicCompletion E) w))
end GlobalTheory.EulerTw.GamInert
