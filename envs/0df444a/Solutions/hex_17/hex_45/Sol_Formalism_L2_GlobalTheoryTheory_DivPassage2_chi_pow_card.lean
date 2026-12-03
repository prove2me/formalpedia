-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.chi_pow_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:10:04.83634+00:00
-- url     : https://prove2.me/submissions/650d5cd6-2f39-4cab-a075-ec3e77deca69

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ]
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (H : Subgroup Γ) (χ : H →* Kˣ) (h : H) : ((χ h : Kˣ) : K) ^ Nat.card H = 1 := by
  have e : h ^ Nat.card H = 1 := pow_card_eq_one'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, e, map_one, Units.val_one]
end Formalism.L2.GlobalTheoryTheory.DivPassage2
