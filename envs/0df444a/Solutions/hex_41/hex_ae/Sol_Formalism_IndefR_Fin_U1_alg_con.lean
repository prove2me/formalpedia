-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.alg_con
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:54:30.347166+00:00
-- url     : https://prove2.me/submissions/90faeeab-d85d-4050-b865-10e3cc7e9c25

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (Δ P R : F) (h : P * P - Δ * (R * R) = 1) :
    algebraMap F (AF F) P * algebraMap F (AF F) P -
      algebraMap F (AF F) Δ * (-algebraMap F (AF F) R * -algebraMap F (AF F) R) = 1 := by
  rw [neg_mul_neg, ← map_mul, ← map_mul, ← map_mul, ← map_sub, h, map_one]
end Formalism.IndefR.Fin.U1
