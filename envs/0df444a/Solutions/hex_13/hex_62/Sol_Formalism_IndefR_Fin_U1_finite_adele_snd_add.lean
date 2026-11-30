-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.finite_adele_snd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:19.808428+00:00
-- url     : https://prove2.me/submissions/a8e8310f-98e8-419f-862c-81ac30838888

import Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (x y : AF F) (v : HeightOneSpectrum (𝓞 F)) : (x + y).2 v = x.2 v + y.2 v := rfl
end Formalism.IndefR.Fin.U1
