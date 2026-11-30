-- Prove2me | Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:21:49.24033+00:00
-- url     : https://prove2.me/theorems/88c985c4-9917-5c65-938b-6f8044259c15
-- title:
--   Same Id Iff
-- statement:
--   Definitions and structural lemmas for Same Id Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SameIdIff.lean

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DualCon
variable {S : Scheme.{0}} (A : Over S)
def Same {T U Y : Over S} (N : LB (A ⊗ T).left) (M : LB (A ⊗ U).left) (y : Y ⟶ T) (u : Y ⟶ U) : Prop :=
  LBIso (ev N (fst A Y) (snd A Y ≫ y)) (ev M (fst A Y) (snd A Y ≫ u))
def Inj {U : Over S} (M : LB (A ⊗ U).left) : Prop :=
  ∀ (Y : Over S) (u u' : Y ⟶ U), Same A M M u u' → u = u'
def FibInj {U : Over S} (M : LB (A ⊗ U).left) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Sp K ⟶ S) (Y : Over S) (_ : Y ⟶ Over.mk s) (u u' : Y ⟶ U),
    Same A M M u u' → u = u'
def ChartAt {U T : Over S} (M : LB (A ⊗ U).left) (N : LB (A ⊗ T).left) : Prop :=
  ∃ W : T.left.Opens, ∀ (Y : Over S) (y : Y ⟶ T), (∃ u : Y ⟶ U, Same A N M y u) ↔ ∀ z, y.left z ∈ W
structure Good (g : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop where
  proper : IsProper f
  smooth : SmoothOfRelativeDimension g f
  conn : GeometricallyConnected f
def FinAff (X : Scheme.{0}) : Prop :=
  ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U
def DimLe (B : Over S) : Prop :=
  ∀ (g : ℕ) (T : Scheme.{0}) (t : T ⟶ S),
    SmoothOfRelativeDimension g (pullback.snd A.hom t) → SmoothOfRelativeDimension g (pullback.snd B.hom t)
variable [GrpObj A]
structure Fam {T : Over S} (N : LB (A ⊗ T).left) : Prop where
  isLB : N.IsLB
  add : IsAdditive N
structure IsChart {U : Over S} (M : LB (A ⊗ U).left) : Prop where
  fam : Fam A M
  inj : Inj A M
  chart : ∀ (T : Over S) (N : LB (A ⊗ T).left), Fam A N → ChartAt A M N
structure Rep {B S' : Over S} (b : B ⟶ S') (P : LB (A ⊗ B).left) : Prop where
  fam : Fam A P
  univ : ∀ (T : Over S) (t : T ⟶ S') (N : LB (A ⊗ T).left), Fam A N →
    ∃! x : T ⟶ B, x ≫ b = t ∧ LBIso N (ev P (fst A T) (snd A T ≫ x))
def HasRep (g : ℕ) (S' : Over S) : Prop :=
  ∃ (B : Over S) (b : B ⟶ S') (P : LB (A ⊗ B).left), Rep A b P ∧ Good g b.left
def HasRepAF (g : ℕ) (S' : Over S) : Prop :=
  ∃ (B : Over S) (b : B ⟶ S') (P : LB (A ⊗ B).left), Rep A b P ∧ Good g b.left ∧ FinAff B.left
def LiftAt (g : ℕ) {B S' : Over S} (b : B ⟶ S') (P : LB (A ⊗ B).left) (x : B.left) : Prop :=
  ∃ (U : Over S) (M : LB (A ⊗ U).left) (j : U ⊗ S' ⟶ B), Fam A M ∧ SmoothOfRelativeDimension g U.hom ∧
    j ≫ b = snd U S' ∧ IsOpenImmersion j.left ∧ x ∈ Set.range j.left ∧ Same A M P (fst U S') j
variable {A}
end GlobalTheory.DualCon


