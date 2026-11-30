-- Prove2me | solution 1 for GlobalTheory.AlphaChar.char_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:45:05.665296+00:00
-- url     : https://prove2.me/submissions/0ab9fecb-62dd-4795-a8b4-8403d60785a8

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AlphaPMultiplicativeCharacterEqOne
import Theorems.hex_a1.hex_5c.Thm_GlobalTheory_AlphaChar_poly_eq_one
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaChar
open Polynomial
namespace GlobalTheory.AlphaChar
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (u : ∀ (A : Type) [CommRing A] [Algebra Ω A], A → Aˣ), (∀ (A B : Type) [CommRing A] [Algebra Ω A] [CommRing B] [Algebra Ω B] (f : A →ₐ[Ω] B) (a : A), a ^ p = 0 → u B (f a) = Units.map (f : A →* B) (u A a)) → (∀ (A : Type) [CommRing A] [Algebra Ω A] (a a' : A), a ^ p = 0 → a' ^ p = 0 → u A (a + a') = u A a * u A a') → ∀ (A : Type) [CommRing A] [Algebra Ω A] (a : A), a ^ p = 0 → u A a = 1 := by
  intro Ω _ p hp _ u hnat hadd
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : p ≠ 0 := by omega
  have hm : (X ^ p : Polynomial Ω).Monic := monic_X_pow p
  let R := AdjoinRoot (X ^ p : Polynomial Ω)
  let t : R := AdjoinRoot.root (X ^ p : Polynomial Ω)
  have ht : t ^ p = 0 := by
    have := AdjoinRoot.mk_self (f := (X ^ p : Polynomial Ω))
    rwa [map_pow, AdjoinRoot.mk_X] at this
  obtain ⟨w0, hw0⟩ := AdjoinRoot.mk_surjective (g := (X ^ p : Polynomial Ω)) (u R t : R)
  let w : Polynomial Ω := w0 %ₘ (X ^ p)
  have hwd : w.degree < p := by
    have := degree_modByMonic_lt w0 hm
    rwa [degree_X_pow] at this
  have hw : aeval t w = (u R t : R) := by
    rw [← hw0, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_mk]
    have := modByMonic_add_div w0 (X ^ p)
    exact ⟨-(w0 /ₘ X ^ p), by simp only [w]; linear_combination this⟩
  have key : ∀ (A : Type) [CommRing A] [Algebra Ω A] (a : A), a ^ p = 0 →
      (u A a : A) = aeval a w := by
    intro A _ _ a ha
    let f : R →ₐ[Ω] A := Ideal.Quotient.liftₐ (Ideal.span {(X ^ p : Polynomial Ω)}) (aeval a) (by
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hq
      simp [ha])
    have hf : f t = a := by
      change aeval a (X : Polynomial Ω) = a
      simp
    have h1 := hnat R A f t ht
    rw [hf] at h1
    rw [h1, ← hf, aeval_algHom_apply, hw]
    rfl
  have h0 : w.coeff 0 = 1 := by
    have h1 := hadd Ω 0 0 (zero_pow hp0) (zero_pow hp0)
    rw [add_zero, left_eq_mul] at h1
    have h2 := key Ω 0 (zero_pow hp0)
    rw [h1] at h2
    rw [coeff_zero_eq_aeval_zero, ← h2]; rfl
  have hder : derivative w = C ((derivative w).coeff 0) * w := by
    let D := DualNumber R
    let e : D := DualNumber.eps
    let j : R →ₐ[Ω] D := TrivSqZeroExt.inlAlgHom Ω R R
    have he : e ^ 2 = 0 := by rw [pow_two]; exact DualNumber.eps_mul_eps
    have hep : e ^ p = 0 := pow_eq_zero_of_le hp2 he
    have hs : (j t) ^ p = 0 := by rw [← map_pow, ht, map_zero]
    have hpD : (p : D) = 0 := by
      rw [← map_natCast (algebraMap Ω D), CharP.cast_eq_zero, map_zero]
    have hse : (j t + e) ^ p = 0 := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (j t) e
      rw [hr, hs, hep, hpD]; simp
    have h1 := congrArg Units.val (hadd D (j t) e hs hep)
    rw [Units.val_mul, key D _ hse, key D _ hs, key D _ hep,
      aeval_add_of_sq_eq_zero _ _ _ he] at h1
    have h2 : aeval e w = 1 + algebraMap Ω D ((derivative w).coeff 0) * e := by
      have := aeval_add_of_sq_eq_zero w 0 e he
      rw [zero_add] at this
      rw [this, ← coeff_zero_eq_aeval_zero', ← coeff_zero_eq_aeval_zero', h0, map_one]
    rw [h2, aeval_algHom_apply, aeval_algHom_apply, ← j.commutes, mul_add, _root_.mul_one,
      add_right_inj, ← _root_.mul_assoc, ← map_mul] at h1
    have hsnd : ∀ x : R, TrivSqZeroExt.snd (j x * e) = x := by
      intro x
      change TrivSqZeroExt.snd ((TrivSqZeroExt.inl x : DualNumber R) * DualNumber.eps) = x
      rw [DualNumber.snd_mul]; simp
    have h3 := congrArg TrivSqZeroExt.snd h1
    rw [hsnd, hsnd] at h3
    have h4 : aeval t (derivative w - C ((derivative w).coeff 0) * w) = 0 := by
      rw [map_sub, map_mul, aeval_C, h3]; ring
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h4
    have h5 := eq_zero_of_dvd_of_degree_lt h4 (by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt degree_derivative_le hwd
      · rw [← smul_eq_C_mul]; exact lt_of_le_of_lt (degree_smul_le _ _) hwd)
    exact sub_eq_zero.1 h5
  have hone := poly_eq_one p w _ hwd h0 hder
  intro A _ _ a ha
  ext
  rw [key A a ha, hone]; simp
end GlobalTheory.AlphaChar
