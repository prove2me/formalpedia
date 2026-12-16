-- Prove2me | Definitions.hex_76.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelEqKN
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:04.421018+00:00
-- url     : https://prove2.me/theorems/761f3add-024a-5a8e-97fd-7a823d7d35c3
-- title:
--   Exists Level Eq KN
-- statement:
--   Definitions and structural lemmas for Exists Level Eq KN, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelEqKN.lean

import Mathlib
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Classify
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped TensorProduct
open scoped Classical
open scoped RestrictedProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ]
abbrev bA (b : Module.Basis κ ℤ D.La) : Module.Basis κ (AfP p) (AfP p ⊗[ℚ] VQ D) :=
  Algebra.TensorProduct.basis (AfP p) (Algebra.TensorProduct.basis ℚ b)
variable {G : HTGroup p}
def matL (b : Module.Basis κ ℤ D.La) (L : Link D G) : (AfP p ⊗[ℚ] G.C) →ₗ[AfP p] Matrix κ κ (AfP p) :=
  (LinearMap.toMatrix (bA b) (bA b)).toLinearMap ∘ₗ (actOn L.rep (AfP p)).toLinearMap
end GlobalTheory.LKGeo.KNLevel
namespace GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ] {G : HTGroup p}
end GlobalTheory.LKGeo.KNLevel
namespace GlobalTheory.LKGeo.KNLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Fintype κ] [DecidableEq κ] {G : HTGroup p}
section Top
local instance instTopT : TopologicalSpace (AfP p ⊗[ℚ] G.C) := moduleTopology (AfP p) _
local instance instModTopT : IsModuleTopology (AfP p) (AfP p ⊗[ℚ] G.C) := ⟨rfl⟩
local instance instTopRingT : IsTopologicalRing (AfP p ⊗[ℚ] G.C) := IsModuleTopology.isTopologicalRing (AfP p) _
end Top
end GlobalTheory.LKGeo.KNLevel


