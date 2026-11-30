-- Prove2me | Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:28:57.849356+00:00
-- url     : https://prove2.me/theorems/555637a2-f375-5e2a-966d-b32ae630cdba
-- title:
--   Exists Is Ob UNe Zero
-- statement:
--   Definitions and structural lemmas for Exists Is Ob UNe Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsObUNeZero.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul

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
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
namespace GlobalTheory.LBObs.Model
section Alg
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R₀}
variable (hI : I ^ 2 = 0)
end Alg
section Example
@[reducible] def cstF (R₀ : Type) [CommRing R₀] (C : Type) [Category.{0} C] : C ⥤ CommAlgCat.{0} R₀ where
  obj _ := CommAlgCat.of R₀ R₀
  map _ := CommAlgCat.ofHom (AlgHom.id R₀ R₀)
  map_id _ := rfl
  map_comp _ _ := rfl
@[reducible] def cstPre {R R₀ : Type} [CommRing R] [CommRing R₀] {π : R →+* R₀} (hs : Function.Surjective π)
    (C : Type) [Category.{0} C] : Pre (RingHom.ker π) π (cstF R₀ C) where
  B _ := CommAlgCat.of R R
  p _ := π
  semi _ r b := map_mul π r b
  surj _ := hs
  ker _ b := by
    change π b = 0 ↔ b ∈ (RingHom.ker π).map (RingHom.id R)
    rw [Ideal.map_id, RingHom.mem_ker]
  smooth _ := (⟨inferInstance, inferInstance⟩ : Algebra.Smooth R R)
  ρ _ := AlgHom.id R R
  nat _ _ := rfl
abbrev red : ZMod 16 →+* ZMod 8 := ZMod.castHom (show 8 ∣ 16 by norm_num) (ZMod 8)
end Example
section Geo
variable {X : Scheme.{0}} {C : Type} [Category.{0} C]
def Ch (L : LB X) : Type := {p : X.affineOpens × L.ι // p.1.1 ≤ L.U p.2}
instance (L : LB X) : Preorder (Ch L) := Preorder.lift fun p ↦ OrderDual.toDual p.1.1
def chG (L : LB X) : Ch L ⥤ AffOp X where
  obj p := Opposite.op p.1.1
  map a := (homOfLE (leOfHom a)).op
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {s₀ : X ⟶ Sp R₀}
end Geo
end GlobalTheory.LBObs.Model


