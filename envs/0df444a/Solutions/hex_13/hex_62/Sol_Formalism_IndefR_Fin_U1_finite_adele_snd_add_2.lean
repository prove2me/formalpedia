-- Prove2me | solution 2 for Formalism.IndefR.Fin.U1.finite_adele_snd_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:25:56.830522+00:00
-- url     : https://prove2.me/submissions/6e416fc4-4dac-4aa1-843b-450158484e4a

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
theorem solution (x y : AF F) (v : HeightOneSpectrum (𝓞 F)) : (x + y).2 v = x.2 v + y.2 v := by 
  first | rfl | exact map_add _ _ _ | (ext; rfl) | (ext _ _; rfl)
