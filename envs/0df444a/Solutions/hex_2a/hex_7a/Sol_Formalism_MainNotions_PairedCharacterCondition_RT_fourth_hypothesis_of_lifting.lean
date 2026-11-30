-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.fourth_hypothesis_of_lifting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:28.766134+00:00
-- url     : https://prove2.me/submissions/77af7c1a-b7b3-419c-a7c4-af7cc34cccd8

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_48.hex_00.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_admTY_of_retyped

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution (D : D7) (hLP : LPMs D.nd D.naut) (h : AdmTypeTheory D.nd D.naut) : Formalism.MainNotions.SumRepresentations.ArchimedeanSignatureMatching D := by
  first
  | exact admTY_of_retyped D.nd D.naut hLP h
  | (unfold Formalism.MainNotions.SumRepresentations.ArchimedeanSignatureMatching; exact admTY_of_retyped D.nd D.naut hLP h)
end Formalism.MainNotions.PairedCharacterCondition.RT
