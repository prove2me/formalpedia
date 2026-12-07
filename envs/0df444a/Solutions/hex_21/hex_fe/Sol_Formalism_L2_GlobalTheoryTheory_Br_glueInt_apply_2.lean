-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Br.glueInt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:39:47.220402+00:00
-- url     : https://prove2.me/submissions/91c7f1c5-9f2c-4378-8e6b-dcf2fea60d1d

import Definitions.hex_de.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
import Definitions.hex_d5.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_AdelicLocalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
theorem solution (r : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (hr : ∀ v, r v ∈ v.adicCompletionIntegers F) (v : HeightOneSpectrum (𝓞 F)) :
    glueInt r hr v = r v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
