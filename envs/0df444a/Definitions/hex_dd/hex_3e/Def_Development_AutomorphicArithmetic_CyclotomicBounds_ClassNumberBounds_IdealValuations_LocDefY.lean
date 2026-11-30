-- Prove2me | Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:54:23.507182+00:00
-- url     : https://prove2.me/theorems/dd3ee30d-487d-5092-97e1-7cc140353fdd
-- title:
--   Loc Def Y
-- statement:
--   Definitions and structural lemmas for Loc Def Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocDefY.lean

import Definitions.hex_c5.hex_e4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable (l : ℕ) [Fact l.Prime]
def locInertia : Subgroup Gal(PadicAlgCl l/ℚ_[l]) where
  carrier := {g | ∀ (m : ℕ) (ζ : PadicAlgCl l), ¬ l ∣ m → ζ ^ m = 1 → g ζ = ζ}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' := fun {g h} hg hh m ζ h1 h2 => by
    rw [AlgEquiv.mul_apply, hh m ζ h1 h2, hg m ζ h1 h2]
  inv_mem' := fun {g} hg m ζ h1 h2 => by
    conv_lhs => rw [← hg m ζ h1 h2]
    exact g.symm_apply_apply ζ
def IsResTrivial (g : Gal(PadicAlgCl l/ℚ_[l])) : Prop :=
  ∀ x : PadicAlgCl l, ‖x‖ ≤ 1 → ‖g x - x‖ < 1
def IsLocFrob (σ : Gal(PadicAlgCl l/ℚ_[l])) : Prop :=
  ∀ (m : ℕ) (ζ : PadicAlgCl l), ¬ l ∣ m → ζ ^ m = 1 → σ ζ = ζ ^ l
noncomputable def unramField (k : ℕ) : IntermediateField ℚ_[l] (PadicAlgCl l) :=
  adjoinRoots ℚ_[l] (l ^ k - 1)
noncomputable def towerField (k s : ℕ) : IntermediateField ℚ_[l] (PadicAlgCl l) :=
  unramField l k ⊔ adjoinRoots ℚ_[l] (l ^ s)
variable {l} in

noncomputable def complField {E : Type*} [Field E] (j : E →+* PadicAlgCl l) :
    IntermediateField ℚ_[l] (PadicAlgCl l) :=
  IntermediateField.adjoin ℚ_[l] (Set.range j)
example : IsResTrivial l 1 := fun x _ => by simp
end KStar.IdealValuations


