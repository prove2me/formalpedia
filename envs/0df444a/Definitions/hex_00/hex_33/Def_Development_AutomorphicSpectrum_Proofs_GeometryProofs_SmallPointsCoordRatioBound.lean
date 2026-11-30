-- Prove2me | Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:57:58.844862+00:00
-- url     : https://prove2.me/theorems/0033ad1a-cdbc-5e65-a982-9d3930fc80c3
-- title:
--   Small Points Coord Ratio Bound
-- statement:
--   Definitions and structural lemmas for Small Points Coord Ratio Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmallPointsCoordRatioBound.lean

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
section Forms
variable {σ : Type} [Fintype σ]
variable {Ω : Type} [Field Ω]
def IsFormQuot (x : σ → Ω) (i : σ) (b : Ω) : Prop :=
  ∃ (N n : ℕ) (G : MvPolynomial σ ℤ), N ≠ 0 ∧ G.IsHomogeneous n ∧
    MvPolynomial.aeval x G = (N : Ω) * x i ^ n * b
end Forms
section Germs
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end Germs
end GlobalTheory.CompanionTheory.Ar.BlockRatio


