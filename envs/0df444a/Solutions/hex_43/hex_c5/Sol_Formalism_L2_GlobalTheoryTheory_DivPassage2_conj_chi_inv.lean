-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.conj_chi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:38:28.007155+00:00
-- url     : https://prove2.me/submissions/d2d7671a-de9d-45e9-9417-4322691fe010

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_17.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_chi_pow_card
import Theorems.hex_72.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_star_eq_inv_of_pow_one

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
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
  (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (H : Subgroup Γ) (χ : H →* Kˣ) (v : InfinitePlace K) (h : H) :
    starRingEnd ℂ (v.embedding (((χ h)⁻¹ : Kˣ) : K)) = v.embedding ((χ h : Kˣ) : K) := by
  have hp : (v.embedding ((χ h : Kˣ) : K)) ^ Nat.card H = 1 := by rw [← map_pow, chi_pow_card, map_one]
  have hinv : (((χ h)⁻¹ : Kˣ) : K) = ((χ h : Kˣ) : K)⁻¹ := Units.val_inv_eq_inv_val _
  have hs : ∀ w : ℂ, starRingEnd ℂ w = star w := fun _ => rfl
  rw [hinv, map_inv₀, map_inv₀, hs, star_eq_inv_of_pow_one (Nat.card_pos (α := H)) hp, inv_inv]
end Formalism.L2.GlobalTheoryTheory.DivPassage2
