-- Prove2me | Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:54:11.030898+00:00
-- url     : https://prove2.me/theorems/a131bf77-9d1d-4cc6-aa85-1456412cbfd3
-- title:
--   Surjective Cube Of Generic
-- statement:
--   Definitions and structural lemmas for Surjective Cube Of Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SurjectiveCubeOfGeneric.lean

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.EvenTriv
section Alg
variable {A B A₁ U : Type} [CommGroup A] [CommGroup B] [CommGroup A₁] [CommGroup U]
structure Compat (θ : A → A → A → U) (sy : A → U) (a b : B → A) (u : B → U) : Prop where
  cube : ∀ x y v, θ (a x * a y) (a v) (b x * b y * b v) * θ (a x) (a y) (b x * b y * b v) *
      θ (a x) (b x * b y) (b v) * θ (a x) (b x) (b y) * θ (a y) (b x * b y) (b v) * θ (a y) (b x) (b y) *
      θ (a v) (b x * b y) (b v) * θ (a v) (b x) (b y) * u (x * y) * u (x * v) * u (y * v) =
    θ (a x) (a y) (a v) * θ (a x) (a y) (b x * b y) * θ (a x) (b x) (b y) * θ (a y) (b x) (b y) *
      θ (a x) (a v) (b x * b v) * θ (a x) (b x) (b v) * θ (a v) (b x) (b v) *
      θ (a y) (a v) (b y * b v) * θ (a y) (b y) (b v) * θ (a v) (b y) (b v) * u (x * y * v) * u x * u y * u v
  even : ∀ x, u x⁻¹ * sy (a x) * θ (a x)⁻¹ (b x) (b x)⁻¹ = u x * θ (a x) (a x)⁻¹ (b x)
variable {θ : A → A → A → U} {sy : A → U} (a b : B →* A) {u : B → U} {s : B → A → U}
end Alg
open GlobalTheory.PairingLevels
section Rigid
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
def uφ {Y : Over S} (a b : Y ⟶ G) : Fin 4 → (Y.left ⟶ G.left) := ![(a * b).left, a.left, b.left, (1 : Y ⟶ G).left]
def uε : Fin 4 → ℤ := ![1, -2, -1, 2]
variable {L : LB G.left} {Y : Over S}
end Rigid
section Transfer
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
def postHom (i : H ⟶ G) [IsMonHom i] (T : Over S) : (T ⟶ H) →* (T ⟶ G) :=
  MonoidHom.mk' (· ≫ i) fun _ _ => MonObj.mul_comp _ _ _
end Transfer
end GlobalTheory.EvenTriv


