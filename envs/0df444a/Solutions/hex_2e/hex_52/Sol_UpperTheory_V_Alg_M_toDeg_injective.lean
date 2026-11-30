-- Prove2me | solution 1 for UpperTheory.V.Alg.M.toDeg_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:50.427847+00:00
-- url     : https://prove2.me/submissions/52e3972e-0732-4590-a829-202b77e5abc3

import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Formalism.MainNotions.V.Pf.V2.Calc
open UpperTheory UpperTheory.V UpperTheory.V.Alg UpperTheory.V.Alg.M
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A] {k : ℕ} (N : Fin k → Submodule B A)
namespace UpperTheory.V.Alg.M
theorem _root_.solution : Function.Injective (toDeg (k := k)) := fun m m' h =>
  Finsupp.ext fun i => Int.ofNat_inj.1 (congrFun h i)
end UpperTheory.V.Alg.M
