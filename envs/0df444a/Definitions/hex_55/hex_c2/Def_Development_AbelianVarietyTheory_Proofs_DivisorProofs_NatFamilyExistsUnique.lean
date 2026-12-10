-- Prove2me | Definitions.hex_55.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatFamilyExistsUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatFamilyExistsUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T08:33:23.418191+00:00
-- url     : https://prove2.me/theorems/55c2d9d1-317f-5ccd-a599-4804470cd0fc
-- title:
--   Nat Family Exists Unique
-- statement:
--   Definitions and structural lemmas for Nat Family Exists Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatFamilyExistsUnique.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PtExt
abbrev locAlg (R : Type) [CommRing R] {D : Type} [CommRing D] [Algebra R D] (s : D) :
    D →ₐ[R] Localization.Away s :=
  IsScalarTower.toAlgHom R D (Localization.Away s)
end GlobalTheory.PtExt
namespace GlobalTheory.PtExt
def awR (R : Type) [CommRing R] {D : Type} [CommRing D] [Algebra R D] (a b : D) :
    Localization.Away a →ₐ[R] Localization.Away (a * b) where
  toRingHom := IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * b)) a b
  commutes' r := by
    change IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * b)) a b (algebraMap R _ r) = _
    rw [IsScalarTower.algebraMap_apply R D (Localization.Away a),
      IsLocalization.Away.awayToAwayRight_eq, ← IsScalarTower.algebraMap_apply]
def awL (R : Type) [CommRing R] {D : Type} [CommRing D] [Algebra R D] (a b : D) :
    Localization.Away b →ₐ[R] Localization.Away (a * b) where
  toRingHom := IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a * b)) b a
  commutes' r := by
    change IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a * b)) b a (algebraMap R _ r) = _
    rw [IsScalarTower.algebraMap_apply R D (Localization.Away b),
      IsLocalization.Away.awayToAwayLeft_eq, ← IsScalarTower.algebraMap_apply]
end GlobalTheory.PtExt
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt


