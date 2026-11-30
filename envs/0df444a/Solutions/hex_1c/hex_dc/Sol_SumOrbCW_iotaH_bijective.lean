-- Prove2me | solution 1 for SumOrbCW.iotaH_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:16.4225+00:00
-- url     : https://prove2.me/submissions/75b1edd7-9039-436c-aecc-bd49f286dd11

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3d.hex_2f.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OrderOfThreeUnitsTwoPow
import Definitions.hex_a1.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitSumCount_TauPlBijective
import Theorems.hex_83.hex_57.Thm_Formalism_TwoAdicCyclotomicDecomposition_quotCyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open SumOrbCW
namespace SumOrbCW
theorem _root_.solution (e : ℕ) : Function.Bijective (iotaH e) := by
  obtain ⟨-, hcard, hord, -⟩ := Formalism.TwoAdicCyclotomicDecomposition.quotCyclic e
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  have hinj : Function.Injective (iotaH e) := by
    intro a b hab
    have ha : a.val < orderOf (hcl e (Formalism.TwoAdicCyclotomicDecomposition.u5 (e + 2))) := by
      rw [show hcl e (Formalism.TwoAdicCyclotomicDecomposition.u5 (e + 2)) = QuotientGroup.mk (s := Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ))
        (Formalism.TwoAdicCyclotomicDecomposition.u5 (e + 2)) from rfl, hord]; exact ZMod.val_lt a
    have hb : b.val < orderOf (hcl e (Formalism.TwoAdicCyclotomicDecomposition.u5 (e + 2))) := by
      rw [show hcl e (Formalism.TwoAdicCyclotomicDecomposition.u5 (e + 2)) = QuotientGroup.mk (s := Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ))
        (Formalism.TwoAdicCyclotomicDecomposition.u5 (e + 2)) from rfl, hord]; exact ZMod.val_lt b
    exact ZMod.val_injective _ (pow_injOn_Iio_orderOf ha hb hab)
  refine hinj.bijective_of_nat_card_le ?_
  rw [hcard, Nat.card_zmod]
end SumOrbCW
