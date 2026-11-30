-- Prove2me | Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:26:12.853995+00:00
-- url     : https://prove2.me/theorems/d5bba7a5-7da7-485e-a9f8-0145811588b4
-- title:
--   Similitudes Correspond
-- statement:
--   Definitions and structural lemmas for Similitudes Correspond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
namespace GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
def mulSub (D : Datum H) (n : ℕ) : Submodule Zhat (Lhat D) := LinearMap.range (LinearMap.lsmul Zhat (Lhat D) n)
def Matches (g : Sim D) (u : Lhat D ≃ₗ[Zhat] Lhat D) : Prop :=
  ∀ n, 0 < n → ∀ a, u (1 ⊗ₜ a) - 1 ⊗ₜ g.f n a ∈ mulSub D n
def IsSimil (u : Lhat D ≃ₗ[Zhat] Lhat D) (ν : Zhatˣ) : Prop :=
  (∀ c x, u (hatMul D c x) = hatMul D c (u x)) ∧ ∀ x y, hatForm D (u x) (u y) = ν * hatForm D x y
section Geometry
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
section
variable {B : Type} [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
end
end Geometry
end GlobalTheory.LevelCompare


