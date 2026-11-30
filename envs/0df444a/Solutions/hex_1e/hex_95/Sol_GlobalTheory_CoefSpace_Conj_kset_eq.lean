-- Prove2me | solution 1 for GlobalTheory.CoefSpace.Conj.kset_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:13:25.793953+00:00
-- url     : https://prove2.me/submissions/99b71afd-8e94-42dc-bfd1-6f7ec88b4ae1

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
import Theorems.hex_b5.hex_d9.Thm_GlobalTheory_CoefSpace_Conj_ujset_eq
import Theorems.hex_e1.hex_18.Thm_GlobalTheory_DefiniteCheck_kset_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open GlobalTheory GlobalTheory.CoefSpace GlobalTheory.CoefSpace.Conj
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.CoefSpace.Conj
theorem _root_.solution (k : ℕ) : Formalism.REAL.Kset (allPos k) = (Matrix.unitaryGroup (Fin k) ℂ : Set _) :=
  (GlobalTheory.DefiniteCheck.kset_const k true).trans (ujset_eq k)
end GlobalTheory.CoefSpace.Conj
