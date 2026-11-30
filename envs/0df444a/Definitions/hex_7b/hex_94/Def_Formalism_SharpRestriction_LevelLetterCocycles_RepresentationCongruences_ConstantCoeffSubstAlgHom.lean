-- Prove2me | Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:14:18.173664+00:00
-- url     : https://prove2.me/theorems/7b947bf3-ba28-4917-9c9c-1c664d91f536
-- title:
--   Constant Coeff Subst Alg Hom
-- statement:
--   Definitions and structural lemmas for Constant Coeff Subst Alg Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffSubstAlgHom.lean

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
section Ext
variable {R S : Type*} [CommRing R] [CommRing S]
theorem X_pow_dvd_pow_of_nil (a : S⟦X⟧) (ha : IsNilpotent (constantCoeff a)) (m : ℕ) :
    ∃ N, (X : S⟦X⟧) ^ m ∣ a ^ N := by
  obtain ⟨n, hn⟩ := ha
  refine ⟨n * m, ?_⟩
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (by rw [_root_.map_pow, hn])) m
theorem ringHom_ext_nil {h₁ h₂ : R⟦X⟧ →+* S⟦X⟧} (hC : ∀ r, h₁ (C r) = h₂ (C r)) (hX : h₁ X = h₂ X)
    (hnil : IsNilpotent (constantCoeff (h₁ X))) : h₁ = h₂ := by
  have hpoly : ∀ p : Polynomial R, h₁ (p : R⟦X⟧) = h₂ (p : R⟦X⟧) := by
    intro p
    refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a _ => ?_)
    · rw [Polynomial.coe_C]
      exact hC a
    · rw [Polynomial.coe_add, _root_.map_add, _root_.map_add, hp, hq]
    · rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
        _root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_pow, hC, hX]
  refine RingHom.ext fun F => sub_eq_zero.mp (PowerSeries.ext fun m => ?_)
  obtain ⟨N, hN⟩ := X_pow_dvd_pow_of_nil (h₁ X) hnil (m + 1)
  obtain ⟨G, hG⟩ : (X : R⟦X⟧) ^ N ∣ F - (PowerSeries.trunc N F : R⟦X⟧) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [_root_.map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hi, sub_self]
  have hd : h₁ F - h₂ F = h₁ X ^ N * (h₁ G - h₂ G) := by
    have hF : F = (PowerSeries.trunc N F : R⟦X⟧) + X ^ N * G := by rw [← hG]; ring
    rw [hF]
    simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, hpoly, ← hX]
    ring
  have hdvd : (X : S⟦X⟧) ^ (m + 1) ∣ h₁ F - h₂ F := by
    rw [hd]
    exact dvd_mul_of_dvd_left hN _
  rw [_root_.map_zero]
  exact PowerSeries.X_pow_dvd_iff.mp hdvd m (Nat.lt_succ_self m)
end Ext
section Inj
variable {R : Type*} [CommRing R] [IsDomain R]
theorem powerSeries_algHom_C {R : Type*} [CommRing R] (ψ : R⟦X⟧ →ₐ[R] R⟦X⟧) (c : R) :
    ψ (C c) = C c := by
  have h := ψ.commutes c
  rwa [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
theorem substAlgHom_X_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a : S⟦X⟧} (ha : HasSubst a) : (substAlgHom ha : R⟦X⟧ →ₐ[R] S⟦X⟧) X = a := by
  first
  | exact substAlgHom_X ha
  | exact subst_X ha
  | (rw [coe_substAlgHom]; exact subst_X ha)
  | (rw [substAlgHom_apply]; exact subst_X ha)
  | simp [coe_substAlgHom, subst_X ha]
end Inj
theorem algC {R : Type*} [CommRing R] (ψ : R⟦X⟧ →ₐ[R] R⟦X⟧) (c : R) : ψ (C c) = C c :=
  powerSeries_algHom_C ψ c
section Shift
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
abbrev Qk (O : Type*) [CommRing O] [IsLocalRing O] (k : ℕ) : Type _ :=
  O ⧸ (IsLocalRing.maximalIdeal O) ^ k
abbrev mkk (k : ℕ) : O →+* Qk O k := Ideal.Quotient.mk _
omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
theorem smod_iff {a : ℕ} {x y : O} :
    x ≡ y [SMOD ((IsLocalRing.maximalIdeal O) ^ a • ⊤ : Submodule O O)] ↔ mkk a x = mkk a y := by
  first
  | (rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq.symm)
  | (rw [SModEq.sub_mem, Ideal.smul_top_eq_map]; simp [Ideal.Quotient.eq])
  | simp [SModEq.sub_mem, Ideal.Quotient.eq]
theorem ext_k {G G' : O⟦X⟧} (h : ∀ k, map (mkk k) G = map (mkk k) G') : G = G' := by
  refine PowerSeries.ext fun m => ?_
  have hk : ∀ k, coeff m G ≡ coeff m G' [SMOD ((IsLocalRing.maximalIdeal O) ^ k • ⊤ : Submodule O O)] := by
    intro k
    rw [smod_iff, ← PowerSeries.coeff_map, ← PowerSeries.coeff_map, h k]
  first
  | exact (IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal O)).mpr hk
  | exact sub_eq_zero.mp (IsHausdorff.haus inferInstance _ fun k =>
      SModEq.sub_mem.mpr (by rw [sub_zero]; exact SModEq.sub_mem.mp (hk k)))
variable (t : O) (ht : t ∈ IsLocalRing.maximalIdeal O)
include ht
omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
theorem nil_k (k : ℕ) : IsNilpotent (constantCoeff ((X : (Qk O k)⟦X⟧) + C (mkk k t))) := by
  rw [_root_.map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]
  refine ⟨k, ?_⟩
  rw [← _root_.map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ht k)
omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
theorem hasSubst_k (k : ℕ) : HasSubst ((X : (Qk O k)⟦X⟧) + C (mkk k t)) := by
  first
  | exact nil_k t ht k
  | exact HasSubst.of_constantCoeff_nilpotent (nil_k t ht k)
  | exact HasSubst.of_constantCoeff_nilpotent (by simpa using nil_k t ht k)
  | (unfold HasSubst; exact nil_k t ht k)
def τk (k : ℕ) : O⟦X⟧ →ₐ[O] (Qk O k)⟦X⟧ := substAlgHom (hasSubst_k t ht k)
omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
theorem τk_X (k : ℕ) : τk t ht k X = X + C (mkk k t) := by
  show (substAlgHom (hasSubst_k t ht k) : O⟦X⟧ →ₐ[O] (Qk O k)⟦X⟧) X = _
  exact substAlgHom_X_eq _
omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
theorem τk_C (k : ℕ) (r : O) : τk t ht k (C r) = C (mkk k r) := by
  have h := (τk t ht k).commutes r
  rwa [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, Ideal.Quotient.algebraMap_eq] at h
omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
theorem τk_compat {k k' : ℕ} (hkk : k ≤ k') :
    (map (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal O) hkk))).comp
      (τk t ht k').toRingHom = (τk t ht k).toRingHom := by
  symm
  refine ringHom_ext_nil (fun r => ?_) ?_ ?_
  · show τk t ht k (C r) = map (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal O) hkk)) (τk t ht k' (C r))
    rw [τk_C, τk_C, PowerSeries.map_C]
    first
    | exact congrArg C (Ideal.Quotient.factor_mk _ r).symm
    | rfl
  · show τk t ht k X = map (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal O) hkk)) (τk t ht k' X)
    rw [τk_X, τk_X, _root_.map_add, PowerSeries.map_X, PowerSeries.map_C]
    first
    | rw [Ideal.Quotient.factor_mk]
    | rfl
  · show IsNilpotent (constantCoeff (τk t ht k X))
    rw [τk_X]
    exact nil_k t ht k
theorem exists_lim (F : O⟦X⟧) (m : ℕ) : ∃ L : O, ∀ k, mkk k L = coeff m (τk t ht k F) := by
  choose x hx using fun k => Ideal.Quotient.mk_surjective (coeff m (τk t ht k F))
  have hcompat : ∀ {a b : ℕ}, a ≤ b →
      x a ≡ x b [SMOD ((IsLocalRing.maximalIdeal O) ^ a • ⊤ : Submodule O O)] := by
    intro a b hab
    have h : coeff m (map (Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal O) hab))
        (τk t ht b F)) = coeff m (τk t ht a F) :=
      congrArg (coeff m) (RingHom.congr_fun (τk_compat t ht hab) F)
    rw [PowerSeries.coeff_map, ← hx b] at h
    rw [smod_iff]
    refine (hx a).trans (h.symm.trans ?_)
    first
    | exact Ideal.Quotient.factor_mk _ _
    | rfl
  obtain ⟨L, hL⟩ : ∃ L : O, ∀ n,
      x n ≡ L [SMOD ((IsLocalRing.maximalIdeal O) ^ n • ⊤ : Submodule O O)] := by
    first
    | exact IsPrecomplete.prec inferInstance hcompat
    | exact IsPrecomplete.prec' _ hcompat
    | exact IsPrecomplete.prec inferInstance (fun h => hcompat h)
  exact ⟨L, fun k => ((smod_iff.mp (hL k)).symm).trans (hx k)⟩
def shiftFun (F : O⟦X⟧) : O⟦X⟧ := mk fun m => (exists_lim t ht F m).choose
theorem map_shiftFun (k : ℕ) (F : O⟦X⟧) : map (mkk k) (shiftFun t ht F) = τk t ht k F := by
  ext m
  rw [PowerSeries.coeff_map, shiftFun, PowerSeries.coeff_mk]
  exact (exists_lim t ht F m).choose_spec k
def shift : O⟦X⟧ →ₐ[O] O⟦X⟧ where
  toFun := shiftFun t ht
  map_one' := ext_k fun k => by rw [map_shiftFun, _root_.map_one, _root_.map_one]
  map_mul' F G := ext_k fun k => by
    rw [map_shiftFun, _root_.map_mul, _root_.map_mul, map_shiftFun, map_shiftFun]
  map_zero' := ext_k fun k => by rw [map_shiftFun, _root_.map_zero, _root_.map_zero]
  map_add' F G := ext_k fun k => by
    rw [map_shiftFun, _root_.map_add, _root_.map_add, map_shiftFun, map_shiftFun]
  commutes' r := ext_k fun k => by
    rw [map_shiftFun, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_C, Ideal.Quotient.algebraMap_eq]
theorem map_shift (k : ℕ) (F : O⟦X⟧) : map (mkk k) (shift t ht F) = τk t ht k F := map_shiftFun t ht k F
theorem shift_X : shift t ht X = X + C t := ext_k fun k => by
  rw [map_shift, τk_X, _root_.map_add, PowerSeries.map_X, PowerSeries.map_C]
theorem shift_shift (F : O⟦X⟧) : shift (-t) (neg_mem ht) (shift t ht F) = F := by
  refine ext_k fun k => ?_
  rw [map_shift]
  have key : (τk (-t) (neg_mem ht) k).toRingHom.comp (shift t ht).toRingHom =
      map (mkk k) := by
    refine (ringHom_ext_nil (h₁ := map (mkk k)) (fun r => ?_) ?_ ?_).symm
    · show map (mkk k) (C r) = τk (-t) (neg_mem ht) k (shift t ht (C r))
      rw [PowerSeries.map_C, algC, τk_C]
    · show map (mkk k) X = τk (-t) (neg_mem ht) k (shift t ht X)
      rw [PowerSeries.map_X, shift_X, _root_.map_add, τk_X, τk_C,
        _root_.map_neg, _root_.map_neg]
      ring
    · rw [PowerSeries.map_X, PowerSeries.constantCoeff_X]
      exact IsNilpotent.zero
  exact RingHom.congr_fun key F
omit ht in
theorem shift_congr {t t' : O} (h : t = t') (ht : t ∈ IsLocalRing.maximalIdeal O)
    (ht' : t' ∈ IsLocalRing.maximalIdeal O) : shift t ht = shift t' ht' := by
  subst h
  rfl
def shiftEquiv : O⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  AlgEquiv.ofAlgHom (shift t ht) (shift (-t) (neg_mem ht))
    (AlgHom.ext fun F => by
      have := shift_shift (-t) (neg_mem ht) F
      rw [shift_congr (neg_neg t) (neg_mem (neg_mem ht)) ht] at this
      exact this)
    (AlgHom.ext fun F => shift_shift t ht F)
end Shift
end Formalism.MainNotions.N.FrobeniusPowerSeries.PB


