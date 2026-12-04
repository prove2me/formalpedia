-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.asm_iota_OF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:29:10.136471+00:00
-- url     : https://prove2.me/submissions/19e14615-2030-402a-ac57-eabcc6c7dae2

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
import Theorems.hex_58.hex_0b.Thm_Formalism_L2_GenusGluing_Gen_asm_iota_OF
import Theorems.hex_c7.hex_33.Thm_Formalism_L2_GenusGluing_Gen_asm_iota_OE_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (r : 𝓞 F) : iA F E (algebraMap (𝓞 F) E r) ∈ Formalism.L2.Herm.intAf F E := by
  rw [asm_iota_OF]
  exact asm_iota_OE_mem _
end Formalism.L2.GenusGluing.Gen
