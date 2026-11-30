-- Prove2me | Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:01:12.69229+00:00
-- url     : https://prove2.me/theorems/530170e2-9672-47af-9f96-bb2a6f90334e
-- title:
--   Has Pres
-- statement:
--   Definitions and structural lemmas for Has Pres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/HasPres.lean

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
namespace UpperTheory.KN
variable {G O : Type} (LL : Type) [Group G] [CommRing O] [Field LL] [Algebra O LL]
def actN {ι : Type} {n : ℕ} (N : ι → (G →* Matrix (Fin n) (Fin n) O)) (g : G) (v : ι → Fin n → LL) :
    ι → Fin n → LL := fun j => ((N j g).map (algebraMap O LL)).mulVec (v j)
def HasPres {X : Type} {n : ℕ} (N : X → (G →* Matrix (Fin n) (Fin n) O)) {Q : Type} [AddCommGroup Q] [Module O Q]
    (actQ : G → Q → Q) (f : G → Q) : Prop :=
  ∃ (a : ℕ) (x : Fin a → X) (E : Fin a → Fin n → LL) (Y : Submodule O (Fin a → Fin n → LL)) (_ : Y.FG)
    (hst : ∀ g, ∀ y ∈ Y, actN LL (fun j => N (x j)) g y ∈ Y)
    (hE : ∀ g, actN LL (fun j => N (x j)) g E - E ∈ Y) (φ : ↥Y →ₗ[O] Q),
    (∀ (g : G) (y : ↥Y), φ ⟨_, hst g y.1 y.2⟩ = actQ g (φ y)) ∧ ∀ g, f g = φ ⟨_, hE g⟩
end UpperTheory.KN
end


