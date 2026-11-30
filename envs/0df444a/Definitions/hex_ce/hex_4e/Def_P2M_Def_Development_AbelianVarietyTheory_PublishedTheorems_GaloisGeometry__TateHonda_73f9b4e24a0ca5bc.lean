-- Prove2me | Definitions.hex_ce.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateHonda_73f9b4e24a0ca5bc
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateHonda_73f9b4e24a0ca5bc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:56.779401+00:00
-- url     : https://prove2.me/theorems/ce4ec5ea-d844-5b21-84b8-eed96abbc9fc
-- title:
--   Tate Honda
-- statement:
--   Definitions and structural lemmas for Tate Honda, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/TateHonda.lean

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open scoped TensorProduct DirectSum
namespace GlobalTheory.Published
open ReciprocityTheory.ChartRestriction.G.Semi in

def TateHonda : Prop :=
  ∀ (k Ω : Type) [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (φ : Ω ≃ₐ[k] Ω), (∀ x, φ x = x ^ Nat.card k) →
    (∀ (l : ℕ) [Fact l.Prime], (l : k) ≠ 0 → ∀ (A B : Over (Spec (CommRingCat.of k))) [GrpObj A] [GrpObj B]
      [IsAbelianScheme A] [IsAbelianScheme B],
      (∀ f : H ℚ_[l] 1 (geom Ω B.hom) →ₗ[ℚ_[l]] H ℚ_[l] 1 (geom Ω A.hom),
        (∀ σ, f ∘ₗ gal ℚ_[l] Ω B.hom 1 σ = gal ℚ_[l] Ω A.hom 1 σ ∘ₗ f) →
        f ∈ Submodule.span ℚ_[l] {g | ∃ u : A ⟶ B, IsMonHom u ∧ g = pull ℚ_[l] 1 (geomMap Ω A.hom u.left (Over.w u))}) ∧
      ∀ [Module.Finite ℚ_[l] (H ℚ_[l] 1 (geom Ω A.hom))] [Module.Finite ℚ_[l] (H ℚ_[l] 1 (geom Ω B.hom))],
        (gal ℚ_[l] Ω A.hom 1 φ⁻¹).charpoly = (gal ℚ_[l] Ω B.hom 1 φ⁻¹).charpoly →
        ∃ u : A ⟶ B, IsMonHom u ∧ IsFinite u.left ∧ Surjective u.left) ∧
    ∀ P : Polynomial ℤ, P.Monic → Irreducible P → (∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ ^ 2 = (Nat.card k : ℝ)) →
      ∃ (A : Over (Spec (CommRingCat.of k))) (_ : GrpObj A) (_ : IsAbelianScheme A) (e : ℕ), 1 ≤ e ∧
        ∀ (l : ℕ) [Fact l.Prime], (l : k) ≠ 0 → ∀ [Module.Finite ℚ_[l] (H ℚ_[l] 1 (geom Ω A.hom))],
          (gal ℚ_[l] Ω A.hom 1 φ⁻¹).charpoly = (P ^ e).map (Int.castRingHom ℚ_[l])
end GlobalTheory.Published
end


