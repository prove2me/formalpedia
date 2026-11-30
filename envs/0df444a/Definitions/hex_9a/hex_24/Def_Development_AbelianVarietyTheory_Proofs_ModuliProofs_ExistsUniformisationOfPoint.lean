-- Prove2me | Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:14:57.90591+00:00
-- url     : https://prove2.me/theorems/9a245c68-59d4-5a48-a097-2a3b79648a61
-- title:
--   Exists Uniformisation Of Point
-- statement:
--   Definitions and structural lemmas for Exists Uniformisation Of Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniformisationOfPoint.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
namespace GlobalTheory.PointUnif
section Linear
open GlobalTheory.EigenSplit
variable {E : Type} [Field E] [NumberField E]
def diagRep {g : ℕ} (ty : Fin g → (E →+* ℂ)) : 𝓞 E →+* Module.End ℂ (Fin g → ℂ) :=
  (Algebra.lsmul ℂ ℂ (A := Fin g → ℂ) (Fin g → ℂ)).toRingHom.comp
    (Pi.ringHom fun i => (ty i).comp (algebraMap (𝓞 E) E))
end Linear
section Exp
open GlobalTheory.TangentOrigin GlobalTheory.LieEtale GlobalTheory.EigenSplit
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp ℂ ⟶ S} {g g' : ℕ}
def IsExp (e : (Fin g → ℂ) → (Over.mk y ⟶ G)) : Prop :=
  (∀ z w, e (z + w) = e z * e w) ∧ Function.Surjective e ∧ IsHolTo Set.univ (fun z => (e z).left) ∧
    (∀ w, ∃! v : epsPt y ⟶ G, IsDerivAt0 (fun z => (e z).left) w v.left) ∧
    (∀ v : epsPt y ⟶ G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e 0).left →
      ∃! w, IsDerivAt0 (fun z => (e z).left) w v.left)
variable {e : (Fin g → ℂ) → (Over.mk y ⟶ G)}
theorem IsExp.zero (he : IsExp e) : e 0 = 1 := by
  have := he.1 0 0
  rw [add_zero] at this
  exact mul_eq_left.1 this.symm
theorem IsExp.nsmul (he : IsExp e) (n : ℕ) (z : Fin g → ℂ) : e ((n : ℂ) • z) = e z ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, pow_zero, he.zero]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, he.1, ih, pow_succ]
variable {O : Type} [CommRing O] (act : OAct O G)
end Exp
section Tate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}} {G : Over S} [GrpObj G]
  {y : Sp ℂ ⟶ S} {g : ℕ} {e : (Fin g → ℂ) → (Over.mk y ⟶ G)} {act : OAct (𝓞 E) G} {L : LB G.left}
  {ty : Fin g → (E →+* ℂ)}
theorem exp_div_smul {La : Type} [AddCommGroup La] [Module (𝓞 E) La] {P : La →+ (Fin g → ℂ)}
    (hP : ∀ (a : 𝓞 E) x i, P (a • x) i = ty i (a : E) * P x i)
    (hlin : ∀ (a : 𝓞 E) z, e (fun k => ty k (a : E) * z k) = e z ≫ act.act a) (c : ℂ) (a : 𝓞 E) (x : La) :
    e (c • P (a • x)) = e (c • P x) ≫ act.act a := by
  rw [← hlin]
  congr 1
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, hP]
  ring
theorem exp_div_pow {La : Type} [AddCommGroup La] {P : La →+ (Fin g → ℂ)} (he : IsExp e)
    (hker : ∀ z, e z = 1 ↔ z ∈ P.range) {n : ℕ} (hn : 0 < n) (x : La) : e ((n : ℂ)⁻¹ • P x) ^ n = 1 := by
  rw [← he.nsmul, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn.ne'), hker]
  exact ⟨x, rfl⟩
def expTateIso {D : Datum H} {P : D.La →+ (Fin g → ℂ)} (he : IsExp e) (hP : IsPeriod D ty P)
    (hker : ∀ z, e z = 1 ↔ z ∈ P.range)
    (hlin : ∀ (a : 𝓞 E) z, e (fun k => ty k (a : E) * z k) = e z ≫ act.act a)
    (hweil : ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
      Out.WeilIs G L k (e ((k : ℂ)⁻¹ • P a)) (e ((k : ℂ)⁻¹ • P b)) (unitOn c)) :
    TateIso D ℂ (Over.mk y ⟶ G) (fun a x => x ≫ act.act a) (fun n x x' c => Out.WeilIs G L n x x' (unitOn c)) where
  ζ := expNegUnit
  ζ_prim _ hn := expNegUnit_isPrimitiveRoot hn
  ζ_pow _ _ hn hm := expNegUnit_mul_pow hn hm
  ev n a := e ((n : ℂ)⁻¹ • P a)
  add n a b := by rw [map_add, smul_add, he.1]
  lin n c a := exp_div_smul hP.1 hlin _ c a
  ker n hn a := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [hker]
    refine exists_congr fun b => ?_
    rw [eq_inv_smul_iff₀ hn', Nat.cast_smul_eq_nsmul, ← map_nsmul, hP.2.1.eq_iff, eq_comm]
  onto n hn x := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := he.2.1 x
      rw [← he.nsmul, hker] at hx
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, by rw [ha, inv_smul_smul₀ hn']⟩
    · rintro ⟨a, rfl⟩
      exact exp_div_pow he hker hn a
  tower n m hn hm a := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [← he.nsmul, smul_smul]
    congr 2
    push_cast
    field_simp
  isom n hn a b := hweil n a b _ hn (expNegUnit_zpow_val n _)
end Tate
end GlobalTheory.PointUnif


