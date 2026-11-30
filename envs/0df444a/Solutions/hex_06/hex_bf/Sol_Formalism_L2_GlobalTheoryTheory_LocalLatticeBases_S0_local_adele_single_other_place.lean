-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_adele_single_other_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:41:47.928029+00:00
-- url     : https://prove2.me/submissions/671ddabe-7322-4fb6-b068-69e3d442ad7e

import Definitions.hex_ad.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdelicFunctionRightTranslateDiamond
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_36.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_ComplementSmulLocalExtensionMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (v w : HeightOneSpectrum (𝓞 F)) (h : w ≠ v) (x : v.adicCompletion F) : (localAdeleSingle v x) w = 0 := by
  show RestrictedProduct.single _ v x w = 0
  exact RestrictedProduct.single_eq_of_ne _ _ h
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
