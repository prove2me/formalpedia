-- Prove2me | solution 1 for GlobalTheory.ChiGrid.leastSplitAuxiliaryPrime_ne_typePrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:08:06.404998+00:00
-- url     : https://prove2.me/submissions/7e82f830-d379-4372-ab15-25989d91426f

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Theorems.hex_bb.hex_db.Thm_GlobalTheory_ChiGrid_rPr_spec
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_ChiGrid_leastSplitAuxiliaryPrimeThetaChain_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
namespace GlobalTheory.ChiGrid
theorem _root_.solution : q0 D ≠ D.host.pde ∧ q0 D ≠ D.host.pde' := by
  have h := (leastSplitAuxiliaryPrimeThetaChain_spec D).2.1
  have h1 : Formalism.MainNotions.rPrAv D ∣ q0 D - 1 := by
    have := Nat.div_add_mod (q0 D) (Formalism.MainNotions.rPrAv D * LevelStarExponents.condE D)
    rw [h] at this
    rw [← this, Nat.add_sub_cancel, mul_assoc]
    exact dvd_mul_right _ _
  have h2 := (rPr_spec D).2
  constructor <;> intro e <;> rw [e] at h1 <;> apply h2
  · exact ((h1.mul_left _).mul_right _).mul_right _
  · exact (h1.mul_left _).mul_right _
end GlobalTheory.ChiGrid
