-- Prove2me | Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:36:13.804128+00:00
-- url     : https://prove2.me/theorems/21bc206c-1757-5606-ab58-7f1f634e4881
-- title:
--   Retraction Two Projection One
-- statement:
--   Definitions and structural lemmas for Retraction Two Projection One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RetractionTwoProjectionOne.lean

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Theorems.hex_84.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isLocalRing_dual
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
namespace PositivityTheory.Xgf.TwoTangentVectors
abbrev D2 : Type := DualNumber (DualNumber ℂ)
def i1 : DualNumber ℂ →+* D2 := algebraMap (DualNumber ℂ) D2
def i2 : DualNumber ℂ →+* D2 := dualMap (algebraMap ℂ (DualNumber ℂ))
def r1 : D2 →+* DualNumber ℂ := (TrivSqZeroExt.fstHom (DualNumber ℂ) (DualNumber ℂ) (DualNumber ℂ)).toRingHom
def r2 : D2 →+* DualNumber ℂ := dualMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
def q : D2 →+* DualNumber ℂ where
  toFun x := x.fst + TrivSqZeroExt.inr x.snd.fst
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring
theorem algebraMap_doubleDual_apply (a : ℂ) : algebraMap ℂ D2 a = TrivSqZeroExt.inl (TrivSqZeroExt.inl a) := rfl
theorem inclusion_one_algebraMap : i1.comp (algebraMap ℂ (DualNumber ℂ)) = algebraMap ℂ D2 := by
  ext a <;> simp [i1, TrivSqZeroExt.algebraMap_eq_inl, algebraMap_doubleDual_apply]
theorem inclusion_two_algebraMap : i2.comp (algebraMap ℂ (DualNumber ℂ)) = algebraMap ℂ D2 := by
  ext a <;> simp [i2, dualMap, TrivSqZeroExt.algebraMap_eq_inl, algebraMap_doubleDual_apply]
theorem q_alg : q.comp (algebraMap ℂ D2) = algebraMap ℂ (DualNumber ℂ) := by
  ext a <;> simp [q, TrivSqZeroExt.algebraMap_eq_inl, algebraMap_doubleDual_apply]
theorem retraction_one_algebraMap : r1.comp (algebraMap ℂ D2) = algebraMap ℂ (DualNumber ℂ) := by
  ext a <;> simp [r1, TrivSqZeroExt.algebraMap_eq_inl, algebraMap_doubleDual_apply]
theorem retraction_two_algebraMap : r2.comp (algebraMap ℂ D2) = algebraMap ℂ (DualNumber ℂ) := by
  ext a <;> simp [r2, dualMap, TrivSqZeroExt.algebraMap_eq_inl, algebraMap_doubleDual_apply]
instance : IsLocalRing (DualNumber ℂ) := LieTangent.isLocalRing_dual
instance : IsLocalRing D2 := LieTangent.isLocalRing_dual
instance : IsLocalHom q :=
  ⟨fun a ha => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at ha
    have : (q a).fst = a.fst.fst := by simp [q]
    rw [this] at ha
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha⟩
section Sch
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
abbrev W2 : Over X := Over.mk (spMap (algebraMap ℂ D2) ≫ x)
def p1 : W2 x ⟶ epsAt x := Over.homMk (spMap i1) (by
  show spMap i1 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ x = spMap (algebraMap ℂ D2) ≫ x
  rw [← Category.assoc, LieTangent.spec_comp, inclusion_one_algebraMap])
def p2 : W2 x ⟶ epsAt x := Over.homMk (spMap i2) (by
  show spMap i2 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ x = spMap (algebraMap ℂ D2) ≫ x
  rw [← Category.assoc, LieTangent.spec_comp, inclusion_two_algebraMap])
def mQ : epsAt x ⟶ W2 x := Over.homMk (spMap q) (by
  show spMap q ≫ spMap (algebraMap ℂ D2) ≫ x = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ x
  rw [← Category.assoc, LieTangent.spec_comp, q_alg])
def retractionOne : epsAt x ⟶ W2 x := Over.homMk (spMap r1) (by
  show spMap r1 ≫ spMap (algebraMap ℂ D2) ≫ x = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ x
  rw [← Category.assoc, LieTangent.spec_comp, retraction_one_algebraMap])
def retractionTwo : epsAt x ⟶ W2 x := Over.homMk (spMap r2) (by
  show spMap r2 ≫ spMap (algebraMap ℂ D2) ≫ x = Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ x
  rw [← Category.assoc, LieTangent.spec_comp, retraction_two_algebraMap])
def V2 (v v' : epsAt x ⟶ G) : W2 x ⟶ G := (p1 x ≫ v) * (p2 x ≫ v')
end Sch
end PositivityTheory.Xgf.TwoTangentVectors


