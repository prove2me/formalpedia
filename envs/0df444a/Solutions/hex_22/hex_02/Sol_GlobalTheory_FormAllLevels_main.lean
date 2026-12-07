-- Prove2me | solution 1 for GlobalTheory.FormAllLevels.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:11:40.523645+00:00
-- url     : https://prove2.me/submissions/36d6981d-636f-4b5d-ad06-030061aeeaa1

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ISupIndepOfPairwiseOrthogonalDefiniteStatement
import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvariantFormBoundedCongruenceStatement
import Definitions.hex_a7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormAtEachLocation
import Theorems.hex_0e.hex_95.Thm_GlobalTheory_FormAllLevels_main_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_54.hex_c3.Thm_GlobalTheory_T_exists_pos_classSum_eq_mul_invariantForm
import Theorems.hex_95.hex_02.Thm_GlobalTheory_T_invariant_form_bounded_congruence
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FormAllLevels
namespace GlobalTheory.FormAllLevels
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), ∀ (X : GlobalTheory.NJoin.RealAt D P.cf P.C P.tp) (_ : GlobalTheory.NJoin.Agree X P.M P.rep), ∀ i, MtForm D P.M i :=
  main_of GlobalTheory.T.exists_pos_classSum_eq_mul_invariantForm GlobalTheory.T.invariant_form_bounded_congruence
end GlobalTheory.FormAllLevels
