-- Prove2me | Definitions.hex_49.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameB
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T02:59:08.747163+00:00
-- url     : https://prove2.me/theorems/49a586ea-af9a-5cea-9408-299f4bc810a8
-- title:
--   An Frame B
-- statement:
--   Definitions and structural lemmas for An Frame B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/AnFrameB.lean

import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_f3.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubeSymmetricSwapFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Opposite ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.TB.ValAt ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Z : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Z ⟶ X)) (ε : K → ℤ)
  {N : ℕ} (q : (Fin N → ℂ) → (Sp ℂ ⟶ Z))
def IsFrameFam (fr : K → L.ι → (Fin N → ℂ) → ℂ) : Prop :=
  ∀ k, (∀ i, DifferentiableOn ℂ (fr k i) {z | ⊤ ≤ (q z ≫ φ k) ⁻¹ᵁ L.U i}) ∧
    (∀ i z, ⊤ ≤ (q z ≫ φ k) ⁻¹ᵁ L.U i → fr k i z ≠ 0) ∧
    (∀ i i' z, ⊤ ≤ (q z ≫ φ k) ⁻¹ᵁ (L.U i ⊓ L.U i') →
      fr k i z = valAt' (q z ≫ φ k) (L.U i ⊓ L.U i') (L.g i i').val * fr k i' z)
def evidence (t : LB.Gen (LB.LinComb L φ ε)) (fr : K → L.ι → (Fin N → ℂ) → ℂ) (j : K → L.ι)
    (z : Fin N → ℂ) : ℂ :=
  valAt' (q z) (LB.wchart L φ j) (t.s j).val * ∏ k, fr k (j k) z ^ (-ε k)
end ReciprocityTheory.ChartRestriction.G.PullbackSections


