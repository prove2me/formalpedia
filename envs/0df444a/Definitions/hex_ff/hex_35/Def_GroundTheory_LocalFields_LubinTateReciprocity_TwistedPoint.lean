-- Prove2me | Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
-- name    : GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:45:11.61813+00:00
-- url     : https://prove2.me/theorems/ff35c65c-44d1-5e8e-9e98-da66902ec2a0
-- title:
--   Twisted Point
-- statement:
--   Definitions and structural lemmas for Twisted Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_a3.hex_ea.Thm_GroundTheory_LocalField_FormalGroup_coeff_zero_ltPolyIter
import Theorems.hex_6b.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_irreducible_algebraMap
import Theorems.hex_6f.hex_01.Thm_GroundTheory_LocalField_FormalGroup_isEisensteinAt_ltEisenstein
import Theorems.hex_42.hex_33.Thm_GroundTheory_LocalField_FormalGroup_ltEisenstein_monic
import Theorems.hex_d2.hex_15.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_succ
import Theorems.hex_b1.hex_71.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_zero
import Theorems.hex_c4.hex_9b.Thm_GroundTheory_LocalField_FormalGroup_lubinTateHom_self_uniformizer
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_73.hex_ea.Thm_GroundTheory_LocalField_eq_zero_of_mul_eq_zero_of_pow_eq
import Theorems.hex_aa.hex_87.Thm_GroundTheory_LocalField_isUnit_rootEval
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_c4.hex_a2.Thm_GroundTheory_LocalField_rootEval_coe
import Theorems.hex_9e.hex_27.Thm_GroundTheory_LocalField_rootEval_self
import Theorems.hex_11.hex_bb.Thm_GroundTheory_LocalField_rootEval_subst_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X


set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
namespace GroundTheory.LocalField
section Series
variable {R : Type*} [CommRing R]
theorem coe_comp_eq_subst (p q : Polynomial R) (hq : q.coeff 0 = 0) :
    ((p.comp q : Polynomial R) : R⟦X⟧) = subst (q : R⟦X⟧) (p : R⟦X⟧) := by
  rw [subst_coe (HasSubst.of_constantCoeff_zero' (by rw [Polynomial.constantCoeff_coe, hq])),
    Polynomial.comp_eq_aeval]
  have h := Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom R) q p
  simp only [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, map_id] at h
  exact h.symm
theorem map_coe_polynomial {S : Type*} [CommRing S] (φ : R →+* S) (p : Polynomial R) :
    PowerSeries.map φ (p : R⟦X⟧) = ((p.map φ : Polynomial S) : S⟦X⟧) := by
  ext n
  simp
theorem constantCoeff_subst_of_constantCoeff_eq_zero {G : R⟦X⟧} (hG : constantCoeff G = 0)
    (F : R⟦X⟧) : constantCoeff (subst G F : R⟦X⟧) = constantCoeff F := by
  have hs := HasSubst.of_constantCoeff_zero' hG
  conv_lhs => rw [F.eq_X_mul_shift_add_const]
  rw [← coe_substAlgHom hs, map_add, map_mul, coe_substAlgHom hs, subst_X hs, subst_C]
  change constantCoeff (G * _ + PowerSeries.C _) = _
  rw [map_add, map_mul, hG, zero_mul, zero_add, constantCoeff_C]
theorem exists_subst_eq_mul {G W : R⟦X⟧} (hG : constantCoeff G = 0) (hW : constantCoeff W = 0) :
    ∃ V : R⟦X⟧, (subst G W : R⟦X⟧) = G * V ∧ constantCoeff V = coeff 1 W := by
  obtain ⟨W', rfl⟩ := PowerSeries.X_dvd_iff.mpr hW
  have hs := HasSubst.of_constantCoeff_zero' hG
  refine ⟨subst G W', ?_, ?_⟩
  · rw [← coe_substAlgHom hs, map_mul, coe_substAlgHom hs, subst_X hs]
  · rw [constantCoeff_subst_of_constantCoeff_eq_zero hG, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_succ_X_mul]
end Series
section Iterates
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
theorem ltPolyIter_succ_eq_mul (π : 𝒪[K]) (k : ℕ) :
    ltPolyIter π (k + 1) = ltPolyIter π k * ltEisenstein π k := by
  have hq := one_lt_card_residueField' K
  rw [ltPolyIter_succ, ltPoly, ltEisenstein, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.X_pow_comp, mul_add, ← pow_succ',
    Nat.sub_add_cancel hq.le]
  ring
variable (hπ : Irreducible π)
theorem coe_ltPolyIter (k : ℕ) :
    ((ltPolyIter π k : Polynomial 𝒪[K]) : 𝒪[K]⟦X⟧) =
      (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π)
        (π ^ k)).toPowerSeries := by
  induction k with
  | zero =>
    rw [pow_zero, lubinTateHom_self_one, Hom.toPowerSeries_id, ltPolyIter_zero, Polynomial.coe_X]
  | succ k ih =>
    rw [ltPolyIter_succ, coe_comp_eq_subst _ _ (coeff_zero_ltPolyIter π k), ih, pow_succ',
      lubinTateHom_mul hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π)
        (isLubinTateSeries_ltPoly π), Hom.toPowerSeries_comp, lubinTateHom_self_uniformizer]
variable (B : Type*) [CommRing B] [Algebra 𝒪[K] B]
def ltSeries (a : 𝒪[K]) : B⟦X⟧ :=
  PowerSeries.map (algebraMap 𝒪[K] B)
    (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π) a).toPowerSeries
variable {B}
theorem constantCoeff_ltSeries (a : 𝒪[K]) : constantCoeff (ltSeries hπ B a) = 0 := by
  rw [ltSeries, powerSeries_constantCoeff_map, Hom.constantCoeff_eq_zero, map_zero]
theorem coeff_one_ltSeries (a : 𝒪[K]) : coeff 1 (ltSeries hπ B a) = algebraMap 𝒪[K] B a := by
  rw [ltSeries, coeff_map, coeff_one_lubinTateHom]
theorem subst_ltSeries (a b : 𝒪[K]) :
    (subst (ltSeries hπ B b) (ltSeries hπ B a) : B⟦X⟧) = ltSeries hπ B (a * b) := by
  rw [ltSeries, ltSeries, ltSeries, lubinTateHom_mul hπ (isLubinTateSeries_ltPoly π)
    (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π), Hom.toPowerSeries_comp]
  exact (map_subst (HasSubst.of_constantCoeff_zero' (Hom.constantCoeff_eq_zero _)) _).symm
theorem ltSeries_uniformizer_pow (k : ℕ) :
    ltSeries hπ B (π ^ k) = (((ltPolyIter π k).map (algebraMap 𝒪[K] B) : Polynomial B) : B⟦X⟧) := by
  rw [ltSeries, ← coe_ltPolyIter hπ, map_coe_polynomial]
end Iterates
section Root
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π)
  {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra 𝒪[K] B]
  (hunr : (maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] B) = maximalIdeal B)
variable (π B) in

abbrev ltEisB (m : ℕ) : Polynomial B :=
  (ltEisenstein π m).map (algebraMap 𝒪[K] B)
variable (π B) in
omit [IsDomain B] [IsDiscreteValuationRing B] in
theorem monic_ltEisB (m : ℕ) : (ltEisB π B m).Monic :=
  (ltEisenstein_monic π m).1.map _
omit [IsDomain B] [IsDiscreteValuationRing B] in
theorem ltEisB_eq (m : ℕ) :
    ltEisB π B m = Polynomial.C (algebraMap 𝒪[K] B π) +
      ((ltPolyIter π m).map (algebraMap 𝒪[K] B)) ^ (Nat.card 𝓀[K] - 1) := by
  rw [ltEisB, ltEisenstein, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow]
include hπ hunr in

theorem isDistinguishedAt_ltEisB (m : ℕ) : (ltEisB π B m).IsDistinguishedAt (maximalIdeal B) := by
  have hmon := (ltEisenstein_monic π m).1
  refine ⟨⟨fun {n} hn => ?_⟩, hmon.map _⟩
  rw [hmon.natDegree_map] at hn
  rw [Polynomial.coeff_map, ← hunr]
  exact Ideal.mem_map_of_mem _ ((isEisensteinAt_ltEisenstein hπ m).mem hn)
include hπ hunr in

theorem algebraMap_uniformizer_mul_eq_zero {c : B} (h : algebraMap 𝒪[K] B π * c = 0) : c = 0 := by
  have hπB := irreducible_algebraMap hunr hπ
  exact (mul_eq_zero.mp h).resolve_left hπB.ne_zero
end Root
section Coordinates
variable {B : Type*} [CommRing B] {P : Polynomial B}
end Coordinates
section Twist
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π)
  {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra 𝒪[K] B]
  [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] B) = maximalIdeal B) (m : ℕ)
include hπ hunr
theorem rootEval_subst_ltSeries_uniformizer_pow_succ {F : B⟦X⟧} (hF : constantCoeff F = 0) :
    rootEval (isDistinguishedAt_ltEisB hπ hunr m) (subst (ltSeries hπ B (π ^ (m + 1))) F) = 0 := by
  obtain ⟨V, hV, -⟩ := exists_subst_eq_mul (constantCoeff_ltSeries hπ (π ^ (m + 1))) hF
  rw [hV, map_mul, ltSeries_uniformizer_pow, ltPolyIter_succ_eq_mul, Polynomial.map_mul,
    Polynomial.coe_mul, map_mul, rootEval_self, mul_zero, zero_mul]
omit hπ hunr [IsDomain B] [IsDiscreteValuationRing B] [IsAdicComplete (maximalIdeal B) B] in

theorem aeval_root_ltPolyIter_pow :
    Polynomial.aeval (AdjoinRoot.root (ltEisB π B m)) ((ltPolyIter π m).map (algebraMap 𝒪[K] B)) ^ (Nat.card 𝓀[K] - 1) =
      AdjoinRoot.of (ltEisB π B m) (-algebraMap 𝒪[K] B π) := by
  have h : Polynomial.aeval (AdjoinRoot.root (ltEisB π B m))
      (Polynomial.C (algebraMap 𝒪[K] B π) +
        ((ltPolyIter π m).map (algebraMap 𝒪[K] B)) ^ (Nat.card 𝓀[K] - 1)) = 0 := by
    rw [← ltEisB_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [map_add, Polynomial.aeval_C, map_pow] at h
  rw [map_neg, eq_neg_of_add_eq_zero_right h]
  rfl
omit [IsAdicComplete (maximalIdeal B) B] in

theorem eq_zero_of_aeval_root_ltPolyIter_mul {z : AdjoinRoot (ltEisB π B m)}
    (h : Polynomial.aeval (AdjoinRoot.root (ltEisB π B m)) ((ltPolyIter π m).map (algebraMap 𝒪[K] B)) * z = 0) : z = 0 := by
  have hq := one_lt_card_residueField' K
  refine eq_zero_of_mul_eq_zero_of_pow_eq (monic_ltEisB π B m)
    (b := -algebraMap 𝒪[K] B π) (fun c hc => ?_) (by omega)
    (aeval_root_ltPolyIter_pow m) h
  rw [neg_mul, neg_eq_zero] at hc
  exact algebraMap_uniformizer_mul_eq_zero hπ hunr hc
theorem eq_zero_of_rootEval_subst_mul {W : B⟦X⟧} (hW : constantCoeff W = 0)
    (hW1 : IsUnit (coeff 1 W)) {z : AdjoinRoot (ltEisB π B m)}
    (h : rootEval (isDistinguishedAt_ltEisB hπ hunr m) (subst (ltSeries hπ B (π ^ m)) W) * z = 0) : z = 0 := by
  obtain ⟨V, hV, hV0⟩ := exists_subst_eq_mul (constantCoeff_ltSeries hπ (π ^ m)) hW
  rw [hV, map_mul, ltSeries_uniformizer_pow, rootEval_coe, ← AdjoinRoot.aeval_eq] at h
  have hu : IsUnit (rootEval (isDistinguishedAt_ltEisB hπ hunr m) V) := isUnit_rootEval _ (hV0 ▸ hW1)
  have h' := eq_zero_of_aeval_root_ltPolyIter_mul hπ hunr m (z := rootEval (isDistinguishedAt_ltEisB hπ hunr m) V * z) (by rw [← mul_assoc, h])
  exact (hu.mul_right_eq_zero).mp h'
theorem aeval_rootEval_ltSeries_eq_zero {a : 𝒪[K]} (ha : IsUnit a) :
    Polynomial.aeval (rootEval (isDistinguishedAt_ltEisB hπ hunr m) (ltSeries hπ B a)) (ltEisB π B m) = 0 := by
  have hs := constantCoeff_ltSeries (B := B) hπ a
  have h1 : Polynomial.aeval (rootEval (isDistinguishedAt_ltEisB hπ hunr m) (ltSeries hπ B a))
      ((ltPolyIter π (m + 1)).map (algebraMap 𝒪[K] B)) = 0 := by
    rw [← rootEval_subst_coe _ hs, ← ltSeries_uniformizer_pow hπ, subst_ltSeries, mul_comm,
      ← subst_ltSeries]
    exact rootEval_subst_ltSeries_uniformizer_pow_succ hπ hunr m hs
  have h2 : Polynomial.aeval (rootEval (isDistinguishedAt_ltEisB hπ hunr m) (ltSeries hπ B a)) ((ltPolyIter π m).map (algebraMap 𝒪[K] B)) =
      rootEval (isDistinguishedAt_ltEisB hπ hunr m) (subst (ltSeries hπ B (π ^ m)) (ltSeries hπ B a)) := by
    rw [← rootEval_subst_coe _ hs, ← ltSeries_uniformizer_pow hπ, subst_ltSeries, subst_ltSeries,
      mul_comm]
  rw [ltPolyIter_succ_eq_mul, Polynomial.map_mul, map_mul, h2] at h1
  exact eq_zero_of_rootEval_subst_mul hπ hunr m (constantCoeff_ltSeries hπ a)
    (by rw [coeff_one_ltSeries]; exact ha.map _) h1
omit hπ hunr [IsDomain B] [IsDiscreteValuationRing B] [IsAdicComplete (maximalIdeal B) B] in

theorem map_map_ltEisB (φ : B →ₐ[𝒪[K]] B) :
    (ltEisB π B m).map (φ : B →+* B) = ltEisB π B m := by
  rw [ltEisB, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
variable (φ : B →ₐ[𝒪[K]] B) (u : 𝒪[K]ˣ)
def twistFrob : AdjoinRoot (ltEisB π B m) →+* AdjoinRoot (ltEisB π B m) :=
  AdjoinRoot.lift ((AdjoinRoot.of (ltEisB π B m)).comp (φ : B →+* B)) (rootEval (isDistinguishedAt_ltEisB hπ hunr m) (ltSeries hπ B ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K])))
    (by
      rw [← Polynomial.eval₂_map, map_map_ltEisB (K := K) (π := π) m φ]
      exact aeval_rootEval_ltSeries_eq_zero hπ hunr m (Units.isUnit _))
end Twist
section Theta
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π)
  {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra 𝒪[K] B]
  [IsAdicComplete (maximalIdeal B) B] [IsAlgClosed (ResidueField B)]
  (hunr : (maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] B) = maximalIdeal B) (m : ℕ)
  (φ : B →ₐ[𝒪[K]] B) (hφ : ∀ x : B, residue B (φ x) = residue B x ^ Nat.card 𝓀[K])
  (u : 𝒪[K]ˣ)
end Theta
end GroundTheory.LocalField


