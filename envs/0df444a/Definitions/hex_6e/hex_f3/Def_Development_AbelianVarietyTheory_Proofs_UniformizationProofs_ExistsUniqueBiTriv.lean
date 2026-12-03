-- Prove2me | Definitions.hex_6e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueBiTriv
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueBiTriv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:46:22.97989+00:00
-- url     : https://prove2.me/theorems/6ef3dbdd-5324-5b28-859e-accb17c9bf9b
-- title:
--   Exists Unique Bi Triv
-- statement:
--   Definitions and structural lemmas for Exists Unique Bi Triv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniqueBiTriv.lean

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_5a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitRatio
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveAppTopOfInjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.EvenCub
section Alg
variable {A A' B U : Type} [CommGroup A] [CommGroup A'] [CommGroup B] [CommGroup U]
def diff₃ (k : A → U) (x y u : A) : U :=
  k (x * y * u) * (k (x * y))⁻¹ * (k (x * u))⁻¹ * (k (y * u))⁻¹ * k x * k y * k u * (k 1)⁻¹
def diffQ (k : A → U) (x a : A) : U := k (x * a) * (k x)⁻¹ * (k x)⁻¹ * (k a)⁻¹ * k 1 * k 1
def diffS (k : A → U) (x : A) : U := k x⁻¹ * (k x)⁻¹
def cubeDefect (θ : A → A → A → U) (υ : A → U) (x y u a b d : A) : U :=
  θ (x * y) u (a * b * d) * θ (x * y) (a * b) d * θ u (a * b) d * θ x y d * θ u a b * υ (x * y) * υ (x * u) *
    υ (y * u) * (θ x u (a * d) * θ x a d * θ u a d * θ y u (b * d) * θ y b d * θ u b d * θ x y u * υ (x * y * u) *
      υ x * υ y * υ u)⁻¹
def evenDefect (σ υ : A → U) (x a : A) : U := υ x⁻¹ * σ x * σ x * σ a * (σ (x * a) * υ x)⁻¹
end Alg
section Rep
variable {S X : Scheme.{0}} {L : LB X} {Y : Over S}
def Rep (L : LB X) (Y : Over S) (F : ∀ (U : Type) [CommGroup U], ((Y.left ⟶ X) → U) → U)
    (v : ∀ (T : Over S), (T ⟶ Y) → ∀ z : T.left, ((T.left ⟶ X) → L.ι) → (T.left.presheaf.stalk z)ˣ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (φ : K → (Y.left ⟶ X)) (ε : K → ℤ) (t : LB.Gen (LB.LinComb L φ ε)), t.IsGen ∧
    (∀ (U : Type) [CommGroup U] (h : (Y.left ⟶ X) → U), ∏ k, h (φ k) ^ ε k = F U h) ∧
    ∀ (T : Over S) (σ : T ⟶ Y) (z : T.left) (J), Good L z J → val t σ.left z J = v T σ z J
variable {F F' : ∀ (U : Type) [CommGroup U], ((Y.left ⟶ X) → U) → U}
  {v v' : ∀ (T : Over S), (T ⟶ Y) → ∀ z : T.left, ((T.left ⟶ X) → L.ι) → (T.left.presheaf.stalk z)ˣ}
end Rep
section Quad
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
abbrev quadφ (w : G ⟶ G) : Fin 4 → (G.left ⟶ G.left) :=
  ![(𝟙 G * w).left, 𝟙 G.left, w.left, (1 : G ⟶ G).left]
def postHom {H : Over S} [GrpObj H] (i : H ⟶ G) [IsMonHom i] (T : Over S) : (T ⟶ H) →* (T ⟶ G) :=
  MonoidHom.mk' (· ≫ i) fun _ _ => MonObj.mul_comp _ _ _
def QuadId (P : CP G) (w : G ⟶ G) (u : LB.Gen (LB.LinComb P.L.L (quadφ w) ![1, -2, -1, 2])) : Prop :=
  ∀ (T : Over S) (z : T.left) (J), Good P.L.L z J →
    (∀ x y v : T ⟶ G, cubeDefect (cubV P.c z J) (fun p => val u p.left z J) x y v (x ≫ w) (y ≫ w) (v ≫ w) = 1) ∧
    ∀ x : T ⟶ G, evenDefect (fun p : T ⟶ G => val P.sym p.left z J) (fun p => val u p.left z J) x (x ≫ w) = 1
variable {H : Over S} [GrpObj H] [IsCommMonObj H] {P : CP G} {i : H ⟶ G} [IsMonHom i]
end Quad
section DVR
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
  [Smooth G.hom] [IsSeparated G.hom] [GeometricallyConnected G.hom]
end DVR
end GlobalTheory.EvenCub
end


