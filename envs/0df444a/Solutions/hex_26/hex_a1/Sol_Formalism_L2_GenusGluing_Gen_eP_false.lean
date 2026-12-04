-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.eP_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:12:01.406063+00:00
-- url     : https://prove2.me/submissions/a0704dec-759d-4e57-91b5-faaab2cdaa3b

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Theorems.hex_06.hex_2c.Thm_Formalism_L2_DIV_idemAd_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : eP E (fun _ : HeightOneSpectrum (𝓞 F) => False) = 0 := by
  have h0 : ((Formalism.L2.DIV.idemAd (fun _ : HeightOneSpectrum (𝓞 F) => False) : Formalism.UG.intAd F)
      : Formalism.L2.Herm.Af F) = 0 := by
    ext v
    rw [Formalism.L2.DIV.idemAd_neg (P := fun _ : HeightOneSpectrum (𝓞 F) => False) (v := v) (fun h => h)]
    rfl
  rw [eP, h0, TensorProduct.tmul_zero]
end Formalism.L2.GenusGluing.Gen
