-- Prove2me | Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:18:58.010279+00:00
-- url     : https://prove2.me/theorems/b0e75e28-2eb8-5622-a5da-949b83630000
-- title:
--   Orth Basis Lat Of
-- statement:
--   Definitions and structural lemmas for Orth Basis Lat Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthBasisLatOf.lean

import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_23.hex_ac.Def_Lemmata_B1962s_FreeLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial
def FreeLat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : Type) (L : Submodule ℤ_[p] (MvPolynomial σ ℚ_[p]))
    (W : Submodule ℚ_[p] (MvPolynomial σ ℚ_[p])),
    FiniteDimensional ℚ_[p] W → (∀ x ∈ L, x ∈ W) → L.FG →
    ∃ (m : ℕ) (f : Fin m → MvPolynomial σ ℚ_[p]), (∀ a, f a ∈ L) ∧ LinearIndependent ℤ_[p] f ∧
      Submodule.span ℤ_[p] (Set.range f) = L
def OrthSplit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : Type) (B : MvPolynomial σ ℚ_[p] → MvPolynomial σ ℚ_[p] → ℚ_[p])
    (L : Submodule ℤ_[p] (MvPolynomial σ ℚ_[p])) (W : Submodule ℚ_[p] (MvPolynomial σ ℚ_[p])),
    p ≠ 2 → FiniteDimensional ℚ_[p] W → (∀ x ∈ L, x ∈ W) → L.FG →
    (∀ (c : ℚ_[p]) u v, B (c • u) v = c * B u v) → (∀ u u' v, B (u + u') v = B u v + B u' v) →
    (∀ u ∈ L, ∀ v ∈ L, B u v = B v u) → (∃ u ∈ L, ∃ v ∈ L, B u v ≠ 0) →
    ∃ x ∈ L, ∃ L' : Submodule ℤ_[p] (MvPolynomial σ ℚ_[p]), L' ≤ L ∧ L'.FG ∧
      Module.finrank ℤ_[p] L' < Module.finrank ℤ_[p] L ∧
      (∀ u ∈ L', B x u = 0) ∧ Submodule.span ℤ_[p] {x} ⊔ L' = L ∧
      (∀ (c : ℤ_[p]) (y : MvPolynomial σ ℚ_[p]), y ∈ L' → c • x + y = 0 → c = 0)
end Formalism.MainNotions.G.SymmetricFormBlocks
end


