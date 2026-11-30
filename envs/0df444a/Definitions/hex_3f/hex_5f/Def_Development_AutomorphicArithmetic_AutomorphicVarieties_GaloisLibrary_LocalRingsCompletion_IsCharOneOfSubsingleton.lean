-- Prove2me | Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:34:16.728452+00:00
-- url     : https://prove2.me/theorems/3f5f7e52-a016-5662-8c4e-cba7dbe64ed0
-- title:
--   Is Char One Of Subsingleton
-- statement:
--   Definitions and structural lemmas for Is Char One Of Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
namespace UpperTheory.V.abelian₂
section Lift
variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]
theorem aeval_sub_mem {I : Ideal R} {x : R} (hx : x ∈ I) {p q : Polynomial O} {n : ℕ}
    (h : ∀ i < n, p.coeff i = q.coeff i) : Polynomial.aeval x p - Polynomial.aeval x q ∈ I ^ n := by
  obtain ⟨r, hr⟩ : Polynomial.X ^ n ∣ p - q :=
    Polynomial.X_pow_dvd_iff.2 fun i hi => by simp [h i hi]
  rw [← map_sub, hr, map_mul, map_pow, Polynomial.aeval_X]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n)
theorem eq_of_sub_mem_pow (I : Ideal R) [IsHausdorff I R] {a b : R} (h : ∀ n, a - b ∈ I ^ n) : a = b := by
  apply sub_eq_zero.mp
  apply IsHausdorff.haus ‹IsHausdorff I R› (a - b)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact h n
theorem exists_lim (I : Ideal R) [IsAdicComplete I R] (x : I) (f : O⟦X⟧) :
    ∃ y : R, ∀ n, y - Polynomial.aeval (x : R) (trunc n f) ∈ I ^ n := by
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := I) (fun n => Polynomial.aeval (x : R) (trunc n f))
    (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact aeval_sub_mem x.2 fun i hi => by simp [coeff_trunc, hi, hi.trans_le hmn])
  refine ⟨y, fun n => ?_⟩
  have := (hy n).symm
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
def lift (I : Ideal R) [IsAdicComplete I R] (x : I) : O⟦X⟧ →ₐ[O] R where
  toFun f := (exists_lim I x f).choose
  map_one' := eq_of_sub_mem_pow I fun n => by
    have h := (I ^ n).add_mem ((exists_lim I x (1 : O⟦X⟧)).choose_spec n)
      (aeval_sub_mem (p := trunc n 1) (q := (1 : Polynomial O)) x.2 fun i hi => by
        simp [coeff_trunc, hi, coeff_one, Polynomial.coeff_one])
    simpa using h
  map_mul' f g := eq_of_sub_mem_pow I fun n => by
    have h1 := (exists_lim I x (f * g)).choose_spec n
    have h2 := (exists_lim I x f).choose_spec n
    have h3 := (exists_lim I x g).choose_spec n
    have h4 := aeval_sub_mem (p := trunc n (f * g)) (q := trunc n f * trunc n g) (n := n) x.2 fun i hi => by
      rw [coeff_trunc, if_pos hi, ← Polynomial.coeff_coe, Polynomial.coe_mul,
        coeff_mul_eq_coeff_trunc_mul_trunc _ _ hi]
    have := (I ^ n).sub_mem ((I ^ n).sub_mem ((I ^ n).add_mem h1 h4)
      (Ideal.mul_mem_right (exists_lim I x g).choose _ h2))
      (Ideal.mul_mem_left _ (Polynomial.aeval (x : R) (trunc n f)) h3)
    rw [map_mul (Polynomial.aeval (x : R))] at this
    convert this using 1
    ring
  map_zero' := eq_of_sub_mem_pow I fun n => by
    simpa using (exists_lim I x (0 : O⟦X⟧)).choose_spec n
  map_add' f g := eq_of_sub_mem_pow I fun n => by
    have h1 := (exists_lim I x (f + g)).choose_spec n
    have := (I ^ n).sub_mem ((I ^ n).sub_mem h1 ((exists_lim I x f).choose_spec n))
      ((exists_lim I x g).choose_spec n)
    rw [map_add, map_add] at this
    convert this using 1
    ring
  commutes' r := eq_of_sub_mem_pow I fun n => by
    have h := (I ^ n).add_mem ((exists_lim I x (algebraMap O O⟦X⟧ r)).choose_spec n)
      (aeval_sub_mem (p := trunc n (algebraMap O O⟦X⟧ r)) (q := Polynomial.C r) x.2 fun i hi => by
        simp [coeff_trunc, hi, PowerSeries.algebraMap_apply, coeff_C, Polynomial.coeff_C])
    simpa using h
theorem lift_sub_trunc_mem (I : Ideal R) [IsAdicComplete I R] (x : I) (f : O⟦X⟧) (n : ℕ) :
    lift I x f - Polynomial.aeval (x : R) (trunc n f) ∈ I ^ n :=
  (exists_lim I x f).choose_spec n
theorem lift_coe (I : Ideal R) [IsAdicComplete I R] (x : I) (p : Polynomial O) :
    lift I x (p : O⟦X⟧) = Polynomial.aeval (x : R) p :=
  eq_of_sub_mem_pow I fun n => by
    have h := (I ^ n).add_mem (lift_sub_trunc_mem I x (p : O⟦X⟧) n)
      (aeval_sub_mem (p := trunc n (p : O⟦X⟧)) (q := p) x.2 fun i hi => by simp [coeff_trunc, hi])
    simpa using h
@[simp] theorem lift_X (I : Ideal R) [IsAdicComplete I R] (x : I) : lift I x (X : O⟦X⟧) = x := by
  simpa using lift_coe I x (Polynomial.X : Polynomial O)
@[simp] theorem lift_C (I : Ideal R) [IsAdicComplete I R] (x : I) (r : O) :
    lift I x (C r) = algebraMap O R r :=
  (lift I x).commutes r
end Lift
section Local
variable {O : Type*} [CommRing O] [IsLocalRing O]
variable (O) in

def oneUnits : Subgroup Oˣ where
  carrier := {u | (u : O) - 1 ∈ maximalIdeal O}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have := (maximalIdeal O).add_mem (Ideal.mul_mem_right (b : O) _ ha) hb
    simpa [sub_mul] using this
  inv_mem' {a} ha := by
    have := (maximalIdeal O).neg_mem (Ideal.mul_mem_right ((a⁻¹ : Oˣ) : O) _ ha)
    simpa [sub_mul] using this
def pt (u : oneUnits O) : maximalIdeal O := ⟨((u : Oˣ) : O) - 1, u.2⟩
@[simp] theorem coe_pt (u : oneUnits O) : (pt u : O) = ((u : Oˣ) : O) - 1 := rfl
def ofPt (a : maximalIdeal O) : oneUnits O :=
  ⟨(IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(a : O)) ((maximalIdeal O).neg_mem a.2)).unit, by
    change _ - 1 ∈ maximalIdeal O
    simp⟩
def ev [IsAdicComplete (maximalIdeal O) O] (a : maximalIdeal O) : O⟦X⟧ →ₐ[O] O :=
  lift (maximalIdeal O) a
def upow [IsAdicComplete (maximalIdeal O) O] {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O]
    (u : oneUnits O) (s : ℤ_[l]) : O :=
  ev (pt u) (binomialSeries O s)
end Local
section MuLam
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def mu (f : O⟦X⟧) : ℕ∞ := ⨅ n, IsDiscreteValuationRing.addVal O (coeff n f)
def lam (f : O⟦X⟧) : ℕ := sInf {n | IsDiscreteValuationRing.addVal O (coeff n f) = mu f}
end MuLam
def omega (R : Type*) [CommRing R] (l n : ℕ) : Polynomial R := (1 + Polynomial.X) ^ (l ^ n) - 1
section Char
variable {R : Type*} [CommRing R]
def locLen (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl M)
def IsChar (M : Type*) [AddCommGroup M] [Module R M] (f : R) : Prop :=
  f ≠ 0 ∧ ∀ (p : R) (P : Ideal R) [P.IsPrime], p ≠ 0 → P = Ideal.span {p} → locLen P M = emultiplicity p f
def IsPseudoIso {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) : Prop :=
  Module.length R (LinearMap.ker φ) ≠ ⊤ ∧ Module.length R (N ⧸ LinearMap.range φ) ≠ ⊤
def coinvLen (g : R) (M : Type*) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length R (QuotSMulTop g M)
def invLen (g : R) (M : Type*) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length R (Submodule.torsionBy R M g)
def interLen (f g : R) : ℕ∞ := Module.length R (R ⧸ Ideal.span {f, g})
end Char
example (l : ℕ) [Fact l.Prime] (a : maximalIdeal ℤ_[l]) : ev a (1 + X) = 1 + a := by simp [ev, lift_X]
end UpperTheory.V.abelian₂
end


