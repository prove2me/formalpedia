-- Prove2me | Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:32:59.953372+00:00
-- url     : https://prove2.me/theorems/1be755b2-4e50-556f-b0ff-e330a12b65b3
-- title:
--   Norm Val FUnit
-- statement:
--   Definitions and structural lemmas for Norm Val FUnit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.Ex.UnitNorm
section Values
variable {C : Type} [NormedField C] {X Y : Scheme.{0}}
end Values
section Geo
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [NormedField C] [Algebra (FractionRing R) C]
  {N : NumD C} {ν : NumOf D C N} {S : ValuationSubring C} {s : Sp S ⟶ Sp R}
end Geo
section Num
variable {C : Type} [NormedField C]
def oneU (C : Type) [NormedField C] : Subgroup Cˣ where
  carrier := {x | ‖(x : C)‖ = 1}
  mul_mem' {a b} ha hb := by
    change ‖((a * b : Cˣ) : C)‖ = 1
    rw [Units.val_mul, norm_mul, ha, hb, _root_.mul_one]
  one_mem' := norm_one
  inv_mem' {a} ha := by
    change ‖((a⁻¹ : Cˣ) : C)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]
variable (N : NumD C) (hθ : ∀ x y u, N.θ x y u ∈ oneU C) (hσ : ∀ x, N.σ x ∈ oneU C) (hψ : ∀ χ, N.ψ χ ∈ oneU C)
include hθ
include hσ
include hψ
end Num
end GlobalTheory.Ex.UnitNorm
end


