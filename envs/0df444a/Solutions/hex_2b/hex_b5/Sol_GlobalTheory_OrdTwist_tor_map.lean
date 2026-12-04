-- Prove2me | solution 1 for GlobalTheory.OrdTwist.tor_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:20.455704+00:00
-- url     : https://prove2.me/submissions/1702dad0-2eed-423e-b4e0-7152fc63d9f4

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_8d.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsTypeAndIsLocallyCrystallineRz
import Definitions.hex_ef.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ContinuousUnitsInvOfContinuousCoeFiniteQpAlgebra
import Definitions.hex_fa.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineTwistByUnramifiedCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
noncomputable section
open GlobalTheory GlobalTheory.OrdTwist
namespace GlobalTheory.OrdTwist
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : Rˣ) :
    Matrix.GeneralLinearGroup.map f (tor R t) = tor S (Units.map (f : R →* S) t) := by
  apply Units.ext
  change (Matrix.diagonal _).map f = Matrix.diagonal _
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1
  funext a
  exact congrArg Units.val (map_zpow (Units.map (f : R →* S)) _ _)
end GlobalTheory.OrdTwist
