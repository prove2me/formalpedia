-- Prove2me | solution 2 for GlobalTheory.T.depthZeroAdmissible_all_pending_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:41:24.330257+00:00
-- url     : https://prove2.me/submissions/aa20ebd4-036c-4674-8b31-a1b0f4a3ca3a

import Mathlib
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroAdmissibleAllPendingData
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_ae.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroAdmissibleAllPendingDataStatement
import Theorems.hex_df.hex_51.Thm_GlobalTheory_AdmDepthZero_main
import Theorems.hex_50.hex_59.Thm_GlobalTheory_PrimCentIdem_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), PairedCharacterCondition.RT.AdmDepthZeroTypes (D := D) → PairedCharacterCondition.admDZ P := by
  first | exact @GlobalTheory.AdmDepthZero.main | exact GlobalTheory.AdmDepthZero.main | (intros; apply GlobalTheory.AdmDepthZero.main <;> assumption)
end _root_.GlobalTheory.T
