-- Prove2me | Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols
-- name    : HodgeComputerFPT_Symbols
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:55:53.443381+00:00
-- url     : https://prove2.me/theorems/a9a6812e-c88d-5f5f-92e1-cba9a3a30830
-- title:
--   Normalized 4-variable twisted pole symbols and `genericFrameKernel`
-- statement:
--   Defines:
--   - Coefficientwise derivations `coefficientDerivation` on `MvPolynomial σ R`,
--   - The denominator-free normalized twisted pole-symbol module `Symbols R H`
--   with relation `⟨Q * ∂_i H, k+1⟩ = ⟨∂_i Q, k⟩`,
--   - The Gauss–Manin connection `connection D H`,
--   - Exact localization of `Symbols` via `IsLocalizedModule`,
--   - The rational twisted divergence `twistedDiv` on `K(z)^4`, the realization
--   `rationalRealize : Symbols K H →ₗ[K] RationalQuotient H`, and
--   `genericFrameKernel : Submodule GenericField (Label → GenericField)`,
--   together with Gauss–Manin connection stability.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptSymbols.lean

import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
import Definitions.hex_20.hex_96.Def_HodgeComputerFormal_FiniteDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Normalized 4-variable twisted pole symbols and `genericFrameKernel`

Defines:
- Coefficientwise derivations `coefficientDerivation` on `MvPolynomial σ R`,
- The denominator-free normalized twisted pole-symbol module `Symbols R H`
  with relation `⟨Q * ∂_i H, k+1⟩ = ⟨∂_i Q, k⟩`,
- The Gauss–Manin connection `connection D H`,
- Exact localization of `Symbols` via `IsLocalizedModule`,
- The rational twisted divergence `twistedDiv` on `K(z)^4`, the realization
  `rationalRealize : Symbols K H →ₗ[K] RationalQuotient H`, and
  `genericFrameKernel : Submodule GenericField (Label → GenericField)`,
  together with Gauss–Manin connection stability.
-/

set_option autoImplicit false
noncomputable section

namespace FptSymbols

open MvPolynomial FptMonomials
open scoped BigOperators

/-- Build a `ℤ`-derivation for any `Algebra ℤ R` instance from an additive map with Leibniz rule. -/
def mkIntDeriv {R : Type*} [CommRing R] [Algebra ℤ R]
    (f : R →+ R) (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a • f b + b • f a) :
    Derivation ℤ R R where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun n x => by
    rw [Algebra.smul_def, eq_intCast, ← zsmul_eq_mul, map_zsmul, RingHom.id_apply]
  map_one_eq_zero' := h1
  leibniz' := hleib

@[simp] theorem mkIntDeriv_apply {R : Type*} [CommRing R] [Algebra ℤ R]
    (f : R →+ R) (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a • f b + b • f a) (x : R) :
    mkIntDeriv f h1 hleib x = f x := rfl

/-- Re-tag a `ℤ`-derivation between any two `Algebra ℤ R` instances. -/
def retagIntDeriv {R : Type*} [CommRing R] {i1 i2 : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ i1 _ _) : @Derivation ℤ R R _ _ _ i2 _ _ :=
  let _ : Algebra ℤ R := i1
  @mkIntDeriv R _ i2
    { toFun := D, map_zero' := D.map_zero, map_add' := D.map_add }
    D.map_one_eq_zero D.leibniz

@[simp] theorem retagIntDeriv_apply {R : Type*} [CommRing R] {i1 i2 : Algebra ℤ R}
    (D : @Derivation ℤ R R _ _ _ i1 _ _) (x : R) :
    (retagIntDeriv (i2 := i2) D) x = D x := rfl

/-- Coordinate partial `pderiv i` viewed as a `ℤ`-derivation for any `Algebra ℤ (MvPolynomial σ R)`. -/
def pderivInt {R σ : Type*} [CommRing R] [DecidableEq σ]
    [Algebra ℤ (MvPolynomial σ R)] (i : σ) :
    Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkIntDeriv
    { toFun := pderiv i, map_zero' := (pderiv i).map_zero, map_add' := (pderiv i).map_add }
    (pderiv i).map_one_eq_zero (pderiv i).leibniz

@[simp] theorem pderivInt_apply {R σ : Type*} [CommRing R] [DecidableEq σ]
    [Algebra ℤ (MvPolynomial σ R)] (i : σ) (P : MvPolynomial σ R) :
    pderivInt i P = pderiv i P := rfl

section CoefficientDerivation

variable {R σ : Type*} [CommRing R] [Algebra ℤ R]

private def coeffDerivFun (D : Derivation ℤ R R) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm
    (Finsupp.mapRange D D.map_zero (AddMonoidAlgebra.coeffLinearEquiv R P))

private theorem coeffDerivFun_coeff (D : Derivation ℤ R R) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (coeffDerivFun D P).coeff m = D (P.coeff m) := by
  change (Finsupp.mapRange D D.map_zero (AddMonoidAlgebra.coeffLinearEquiv R P)) m = _
  rw [Finsupp.mapRange_apply]
  rfl

private theorem coeffDerivFun_add (D : Derivation ℤ R R) (P Q : MvPolynomial σ R) :
    coeffDerivFun D (P + Q) = coeffDerivFun D P + coeffDerivFun D Q := by
  ext m
  simp only [MvPolynomial.coeff_add, coeffDerivFun_coeff, map_add]

private theorem coeffDerivFun_monomial (D : Derivation ℤ R R) (m : σ →₀ ℕ) (a : R) :
    coeffDerivFun D (monomial m a) = monomial m (D a) := by
  classical
  ext n
  rw [coeffDerivFun_coeff, coeff_monomial, coeff_monomial]
  by_cases h : m = n
  · simp [h]
  · simp [h]

private theorem coeffDerivFun_mul (D : Derivation ℤ R R) (P Q : MvPolynomial σ R) :
    coeffDerivFun D (P * Q) = P * coeffDerivFun D Q + Q * coeffDerivFun D P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial n b =>
      simp only [monomial_mul, coeffDerivFun_monomial, D.leibniz, smul_eq_mul,
        map_add]
      rw [add_comm n m]
    | add Q₁ Q₂ h₁ h₂ =>
      simp only [mul_add, coeffDerivFun_add, h₁, h₂, add_mul]
      ring
  | add P₁ P₂ h₁ h₂ =>
    simp only [add_mul, coeffDerivFun_add, h₁, h₂, mul_add]
    ring

/-- Coefficientwise action of a derivation `D : Derivation ℤ R R` on `MvPolynomial σ R`. -/
def coefficientDerivation [Algebra ℤ (MvPolynomial σ R)] (D : Derivation ℤ R R) :
    Derivation ℤ (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkIntDeriv
    ({ toFun := coeffDerivFun D
       map_zero' := by ext m; simp [coeffDerivFun_coeff]
       map_add' := coeffDerivFun_add D } : MvPolynomial σ R →+ MvPolynomial σ R)
    (by
      have h1 : (1 : MvPolynomial σ R) = monomial 0 (1 : R) := rfl
      change coeffDerivFun D (monomial 0 (1 : R)) = 0
      rw [coeffDerivFun_monomial, D.map_one_eq_zero, map_zero])
    (fun P Q => by
      change coeffDerivFun D (P * Q) = P * coeffDerivFun D Q + Q * coeffDerivFun D P
      exact coeffDerivFun_mul D P Q)

@[simp] theorem coefficientDerivation_coeff [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (coefficientDerivation D P).coeff m = D (P.coeff m) :=
  coeffDerivFun_coeff D P m

@[simp] theorem coefficientDerivation_monomial [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (m : σ →₀ ℕ) (a : R) :
    coefficientDerivation D (monomial m a) = monomial m (D a) :=
  coeffDerivFun_monomial D m a

@[simp] theorem coefficientDerivation_C [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (a : R) :
    coefficientDerivation D (C a : MvPolynomial σ R) = C (D a) := by
  simpa only [C_apply] using coefficientDerivation_monomial D (0 : σ →₀ ℕ) a

@[simp] theorem coefficientDerivation_X [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (i : σ) :
    coefficientDerivation D (X i : MvPolynomial σ R) = 0 := by
  rw [X, coefficientDerivation_monomial, D.map_one_eq_zero, map_zero]

theorem coefficientDerivation_smul [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (a : R) (P : MvPolynomial σ R) :
    coefficientDerivation D (a • P) = a • coefficientDerivation D P + D a • P := by
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, (coefficientDerivation D).leibniz,
    coefficientDerivation_C, smul_eq_mul, smul_eq_mul]
  ring

theorem coefficientDerivation_commute_pderiv [DecidableEq σ] [Algebra ℤ (MvPolynomial σ R)]
    (D : Derivation ℤ R R) (i : σ) (P : MvPolynomial σ R) :
    coefficientDerivation D (pderiv i P) = pderiv i (coefficientDerivation D P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [pderiv_monomial, coefficientDerivation_monomial, coefficientDerivation_monomial,
      pderiv_monomial, D.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_natCast,
      mul_zero, zero_add, mul_comm]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem coefficientDerivation_map {S : Type*} [CommRing S] [Algebra ℤ S]
    [Algebra ℤ (MvPolynomial σ R)] [Algebra ℤ (MvPolynomial σ S)]
    (θ : R →+* S) (D : Derivation ℤ R R) (E : Derivation ℤ S S)
    (h : ∀ a, E (θ a) = θ (D a)) (P : MvPolynomial σ R) :
    coefficientDerivation E (MvPolynomial.map θ P) =
      MvPolynomial.map θ (coefficientDerivation D P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a => simp only [map_monomial, coefficientDerivation_monomial, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

end CoefficientDerivation

section PoleSymbols

/-- Free module of formal normalized twisted pole symbols `⟨P, k⟩`. -/
abbrev Poles (R : Type*) [CommRing R] := ℕ →₀ MvPolynomial (Fin 4) R

/-- A single twisted spatial-divergence generator `⟨Q * ∂_i H, k+1⟩ - ⟨∂_i Q, k⟩`. -/
def relGen (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (i : Fin 4) (Q : MvPolynomial (Fin 4) R) : Poles R :=
  Finsupp.single (k + 1) (Q * pderiv i H) - Finsupp.single k (pderiv i Q)

theorem relGen_smul {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (i : Fin 4) (a : R) (Q : MvPolynomial (Fin 4) R) :
    relGen R H k i (a • Q) = a • relGen R H k i Q := by
  simp only [relGen, smul_mul_assoc, smul_sub, Finsupp.smul_single]
  congr 2
  exact (pderiv i).map_smul a Q

/-- Submodule of normalized twisted pole relations for `H`. -/
def relations (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R) : Submodule R (Poles R) :=
  Submodule.span R { z | ∃ (k : ℕ) (i : Fin 4) (Q : MvPolynomial (Fin 4) R), z = relGen R H k i Q }

/-- Normalized twisted pole-symbol quotient module `Symbols R H`. -/
abbrev Symbols (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R) :=
  Poles R ⧸ relations R H

/-- Canonical projection `⟨P, k⟩ ∈ Symbols R H`. -/
def symbol (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (P : MvPolynomial (Fin 4) R) : Symbols R H :=
  Submodule.Quotient.mk (Finsupp.single k P)

theorem symbol_zero (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R) (k : ℕ) :
    symbol R H k 0 = 0 := by
  simp [symbol]

theorem symbol_add (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (P Q : MvPolynomial (Fin 4) R) :
    symbol R H k (P + Q) = symbol R H k P + symbol R H k Q := by
  simp only [symbol, Finsupp.single_add, Submodule.Quotient.mk_add]

theorem symbol_smul (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (a : R) (P : MvPolynomial (Fin 4) R) :
    symbol R H k (a • P) = a • symbol R H k P := by
  unfold symbol
  rw [← Finsupp.smul_single]
  exact Submodule.Quotient.mk_smul (relations R H) a (Finsupp.single k P)

theorem symbol_neg (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    symbol R H k (-P) = -symbol R H k P := by
  simp only [symbol, Finsupp.single_neg, Submodule.Quotient.mk_neg]

theorem symbol_sub (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (P Q : MvPolynomial (Fin 4) R) :
    symbol R H k (P - Q) = symbol R H k P - symbol R H k Q := by
  simp only [symbol, Finsupp.single_sub, Submodule.Quotient.mk_sub]

/-- Defining twisted divergence identity in `Symbols R H`. -/
theorem divergence (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (k : ℕ) (i : Fin 4) (Q : MvPolynomial (Fin 4) R) :
    symbol R H (k + 1) (Q * pderiv i H) = symbol R H k (pderiv i Q) := by
  apply sub_eq_zero.mp
  change Submodule.Quotient.mk (relGen R H k i Q) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨k, i, Q, rfl⟩)

/-- Coefficient base change on `Poles`. -/
def polesMap {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S) :
    Poles R →ₛₗ[θ] Poles S where
  toFun := Finsupp.mapRange (MvPolynomial.map θ) (map_zero _)
  map_add' p q := Finsupp.mapRange_add (fun _ _ => map_add _ _ _) p q
  map_smul' a p := by
    apply Finsupp.ext; intro k
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_C_mul,
      map_mul, MvPolynomial.map_C]

@[simp] theorem polesMap_single {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    polesMap θ (Finsupp.single k P) = Finsupp.single k (MvPolynomial.map θ P) := by
  apply Finsupp.ext; intro n
  by_cases h : n = k
  · subst h; simp [polesMap]
  · simp [polesMap, Finsupp.single_eq_of_ne h]

theorem polesMap_relGen {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (H : MvPolynomial (Fin 4) R) (k : ℕ) (i : Fin 4) (Q : MvPolynomial (Fin 4) R) :
    polesMap θ (relGen R H k i Q) =
      relGen S (MvPolynomial.map θ H) k i (MvPolynomial.map θ Q) := by
  simp only [relGen, map_sub, polesMap_single, map_mul, ← pderiv_map]

/-- Coefficient specialization on `Symbols R H`. -/
def specialize {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (H : MvPolynomial (Fin 4) R) :
    Symbols R H →ₛₗ[θ] Symbols S (MvPolynomial.map θ H) :=
  Submodule.mapQ (relations R H) (relations S (MvPolynomial.map θ H)) (polesMap θ) (by
    rw [relations, Submodule.span_le]
    rintro _ ⟨k, i, Q, rfl⟩
    change polesMap θ (relGen R H k i Q) ∈ relations S (MvPolynomial.map θ H)
    rw [polesMap_relGen]
    exact Submodule.subset_span ⟨k, i, MvPolynomial.map θ Q, rfl⟩)

@[simp] theorem specialize_symbol {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S)
    (H : MvPolynomial (Fin 4) R) (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    specialize θ H (symbol R H k P) =
      symbol S (MvPolynomial.map θ H) k (MvPolynomial.map θ P) := by
  change Submodule.Quotient.mk (polesMap θ (Finsupp.single k P)) = _
  rw [polesMap_single]; rfl

/-- Raw connection operator on `Poles R`: `⟨P, k⟩ ↦ ⟨D P, k⟩ - ⟨P · D H, k+1⟩`. -/
def rawConnection {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 4) R) : Poles R →+ Poles R :=
  Finsupp.liftAddHom (fun k =>
    { toFun := fun P =>
        Finsupp.single k (coefficientDerivation D P) -
          Finsupp.single (k + 1) (P * coefficientDerivation D H)
      map_zero' := by simp
      map_add' := fun P Q => by
        simp only [map_add, add_mul, Finsupp.single_add]
        abel })

@[simp] theorem rawConnection_single {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 4) R) (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    rawConnection D H (Finsupp.single k P) =
      Finsupp.single k (coefficientDerivation D P) -
        Finsupp.single (k + 1) (P * coefficientDerivation D H) := by
  simp [rawConnection]

theorem rawConnection_smul {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 4) R) (a : R) (p : Poles R) :
    rawConnection D H (a • p) = a • rawConnection D H p + D a • p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [smul_add, map_add, hp, hq]
    abel
  | single k P =>
    simp only [Finsupp.smul_single, rawConnection_single, coefficientDerivation_smul,
      smul_mul_assoc, Finsupp.single_add, smul_sub]
    abel

private theorem rawConnection_relGen {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 4) R) (k : ℕ) (i : Fin 4) (Q : MvPolynomial (Fin 4) R) :
    rawConnection D H (relGen R H k i Q) =
      relGen R H k i (coefficientDerivation D Q) -
        relGen R H (k + 1) i (Q * coefficientDerivation D H) := by
  simp only [relGen, map_sub, rawConnection_single,
    (coefficientDerivation D).leibniz, smul_eq_mul,
    coefficientDerivation_commute_pderiv, pderiv_mul]
  have h1 : Q * pderiv i H * coefficientDerivation D H =
      Q * coefficientDerivation D H * pderiv i H := by ring
  have h2 : pderiv i H * coefficientDerivation D Q =
      coefficientDerivation D Q * pderiv i H := mul_comm _ _
  rw [h1, h2]
  simp only [Finsupp.single_add]
  abel

private theorem rawConnection_mem_relations {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) {p : Poles R} (hp : p ∈ relations R H) :
    rawConnection D H p ∈ relations R H := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, i, Q, rfl⟩ := hx
    rw [rawConnection_relGen]
    exact (relations R H).sub_mem
      (Submodule.subset_span ⟨k, i, coefficientDerivation D Q, rfl⟩)
      (Submodule.subset_span ⟨k + 1, i, Q * coefficientDerivation D H, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (relations R H).add_mem hx hy
  | smul a x hx h =>
    rw [rawConnection_smul]
    exact (relations R H).add_mem ((relations R H).smul_mem a h) ((relations R H).smul_mem (D a) hx)

/-- Gauss–Manin connection on `Symbols R H` along any derivation `D : Derivation ℤ R R`. -/
def connection {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 4) R) : Symbols R H →+ Symbols R H :=
  QuotientAddGroup.lift (relations R H).toAddSubgroup
    ((Submodule.mkQ (relations R H)).toAddMonoidHom.comp (rawConnection D H))
    (fun p hp => by
      change Submodule.Quotient.mk (rawConnection D H p) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (rawConnection_mem_relations D H hp))

@[simp] theorem connection_symbol {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 4) R) (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    connection D H (symbol R H k P) =
      symbol R H k (coefficientDerivation D P) -
        symbol R H (k + 1) (P * coefficientDerivation D H) := by
  change Submodule.Quotient.mk (rawConnection D H (Finsupp.single k P)) = _
  rw [rawConnection_single]
  rfl

theorem connection_smul {R : Type*} [CommRing R] [Algebra ℤ R] (D : Derivation ℤ R R)
    (H : MvPolynomial (Fin 4) R) (a : R) (x : Symbols R H) :
    connection D H (a • x) = a • connection D H x + D a • x := by
  refine Submodule.Quotient.induction_on _ x fun p => ?_
  change Submodule.Quotient.mk (rawConnection D H (a • p)) =
    a • Submodule.Quotient.mk (rawConnection D H p) + D a • Submodule.Quotient.mk p
  rw [rawConnection_smul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul]

theorem specialize_connection {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℤ R] [Algebra ℤ S] (θ : R →+* S)
    (D : Derivation ℤ R R) (E : Derivation ℤ S S) (hD : ∀ a, E (θ a) = θ (D a))
    (H : MvPolynomial (Fin 4) R) (x : Symbols R H) :
    specialize θ H (connection D H x) =
      connection E (MvPolynomial.map θ H) (specialize θ H x) := by
  refine Submodule.Quotient.induction_on _ x fun p => ?_
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    change specialize θ H (connection D H (Submodule.Quotient.mk p + Submodule.Quotient.mk q)) =
      connection E (MvPolynomial.map θ H)
        (specialize θ H (Submodule.Quotient.mk p + Submodule.Quotient.mk q))
    simp only [map_add, hp, hq]
  | single k P =>
    change specialize θ H (connection D H (symbol R H k P)) =
      connection E (MvPolynomial.map θ H) (specialize θ H (symbol R H k P))
    simp only [connection_symbol, map_sub, specialize_symbol, map_mul,
      coefficientDerivation_map θ D E hD]

/-- The 48 standard normalized basis symbols `B6 ⊔ B12` for any polynomial `H`. -/
def basisSymbol {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) (s : Label) :
    Symbols R H :=
  symbol R H (labelPole s) (mon R (labelTuple s))

/-- Realization of a coordinate vector `v : Label → R` in `Symbols R H`. -/
def vectorRealize {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) :
    (Label → R) →ₗ[R] Symbols R H where
  toFun v := ∑ s : Label, v s • basisSymbol H s
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

@[simp] theorem specialize_basisSymbol {R S : Type*} [CommRing R] [CommRing S]
    (θ : R →+* S) (H : MvPolynomial (Fin 4) R) (s : Label) :
    specialize θ H (basisSymbol H s) = basisSymbol (MvPolynomial.map θ H) s := by
  simp only [basisSymbol, specialize_symbol, mon_map]

@[simp] theorem specialize_vectorRealize {R S : Type*} [CommRing R] [CommRing S]
    (θ : R →+* S) (H : MvPolynomial (Fin 4) R) (v : Label → R) :
    specialize θ H (vectorRealize H v) = vectorRealize (MvPolynomial.map θ H) (fun s => θ (v s)) := by
  change specialize θ H (∑ s, v s • basisSymbol H s) =
    ∑ s, θ (v s) • basisSymbol (MvPolynomial.map θ H) s
  simp only [map_sum, map_smulₛₗ, specialize_basisSymbol]

theorem universalH_velocity (R : Type*) [CommRing R] (e : Fin 44) :
    coefficientDerivation (pderivInt (R := R) e) (universalH R) =
      mon (MvPolynomial (Fin 44) R) (E44 e) := by
  classical
  simp only [universalH, map_sum, coefficientDerivation_monomial, pderivInt_apply]
  rw [Finset.sum_eq_single e]
  · simp [mon]
  · intro j _ hne
    rw [pderiv_X_of_ne hne, map_zero]
  · simp

theorem connection_iterate_monomial {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (H : MvPolynomial (Fin 4) R) (e : Tuple)
    (hH : coefficientDerivation D H = mon R e) (k : ℕ) (a : Tuple) (r : ℕ) :
    (connection D H)^[r] (symbol R H k (mon R a)) =
      (-1 : R) ^ r • symbol R H (k + r) (mon R (fun i => a i + r * e i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, connection_smul]
    have hconst : D ((-1 : R) ^ r) = 0 := by
      have : (-1 : R) ^ r = (((-1 : ℤ) ^ r : ℤ) : R) := by simp
      rw [this, Derivation.map_intCast]
    rw [hconst, zero_smul, add_zero, connection_symbol]
    have hm : coefficientDerivation D (mon R (fun i => a i + r * e i)) = 0 := by
      simp [mon, coefficientDerivation_monomial]
    rw [hm, symbol_zero, zero_sub, hH, ← mon_add, smul_neg, ← neg_one_smul R, smul_smul,
      ← pow_succ']
    have hexp : (fun i => a i + r * e i + e i) = (fun i => a i + (r + 1) * e i) := by
      funext i; ring
    rw [hexp, show k + r + 1 = k + (r + 1) by omega]

end PoleSymbols

section LocalizationSymbols

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

def polyLinMap : MvPolynomial (Fin 4) R →ₗ[R] MvPolynomial (Fin 4) K :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (Algebra.linearMap R K) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] theorem polyLinMap_apply (P : MvPolynomial (Fin 4) R) :
    polyLinMap K P = MvPolynomial.map (algebraMap R K) P := by
  ext m; rw [MvPolynomial.coeff_map]; rfl

def polesLinMap : Poles R →ₗ[R] Poles K :=
  Finsupp.mapRange.linearMap (polyLinMap K)

@[simp] theorem polesLinMap_single (k : ℕ) (P : MvPolynomial (Fin 4) R) :
    polesLinMap K (Finsupp.single k P) =
      Finsupp.single k (MvPolynomial.map (algebraMap R K) P) := by
  apply Finsupp.ext; intro n
  simp only [polesLinMap, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    Finsupp.single_apply, polyLinMap_apply]
  split_ifs <;> simp

variable (S : Submonoid R) [IsLocalization S K] (H : MvPolynomial (Fin 4) R)

instance polyLinMap_isLocalizedModule : IsLocalizedModule S (polyLinMap K (R := R)) := by
  unfold polyLinMap; infer_instance

instance polesLinMap_isLocalizedModule : IsLocalizedModule S (polesLinMap K (R := R)) := by
  unfold polesLinMap; infer_instance

theorem relations_localized :
    (relations R H).localized' K S (polesLinMap K) =
      relations K (MvPolynomial.map (algebraMap R K) H) := by
  simp only [relations, Submodule.localized'_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, i, Q, rfl⟩, rfl⟩
    change polesLinMap K (relGen R H k i Q) ∈ _
    have hrel : polesLinMap K (relGen R H k i Q) =
        relGen K (MvPolynomial.map (algebraMap R K) H) k i (MvPolynomial.map (algebraMap R K) Q) := by
      simp only [relGen, map_sub, polesLinMap_single, map_mul, ← pderiv_map]
    rw [hrel]
    exact Submodule.subset_span ⟨k, i, MvPolynomial.map (algebraMap R K) Q, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, i, Q, rfl⟩
    obtain ⟨⟨P, s⟩, hs⟩ := IsLocalizedModule.surj S (polyLinMap K) Q
    have hs' : (algebraMap R K (s : R)) • Q = MvPolynomial.map (algebraMap R K) P := by
      simpa only [algebraMap_smul, Submonoid.smul_def, polyLinMap_apply] using hs
    apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units K s)).mp
    rw [← relGen_smul, hs']
    have hrel : polesLinMap K (relGen R H k i P) =
        relGen K (MvPolynomial.map (algebraMap R K) H) k i (MvPolynomial.map (algebraMap R K) P) := by
      simp only [relGen, map_sub, polesLinMap_single, map_mul, ← pderiv_map]
    rw [← hrel]
    exact Submodule.subset_span ⟨relGen R H k i P, ⟨k, i, P, rfl⟩, rfl⟩

def localizeSymbols : Symbols R H →ₗ[R] Symbols K (MvPolynomial.map (algebraMap R K) H) :=
  (Submodule.quotEquivOfEq _ _ (relations_localized K S H)).restrictScalars R ∘ₗ
    (relations R H).toLocalizedQuotient' K S (polesLinMap K)

instance localizeSymbols_isLocalizedModule : IsLocalizedModule S (localizeSymbols K S H) := by
  unfold localizeSymbols; infer_instance

theorem localizeSymbols_eq_specialize (x : Symbols R H) :
    localizeSymbols K S H x = specialize (algebraMap R K) H x := by
  refine Submodule.Quotient.induction_on _ x fun p => ?_
  induction p using Finsupp.induction_linear with
  | zero =>
    change localizeSymbols K S H 0 = specialize (algebraMap R K) H 0
    simp
  | add p q hp hq =>
    change localizeSymbols K S H (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
      specialize (algebraMap R K) H (Submodule.Quotient.mk p + Submodule.Quotient.mk q)
    rw [map_add, map_add, hp, hq]
  | single k P =>
    change Submodule.Quotient.mk (polesLinMap K (Finsupp.single k P)) =
      specialize (algebraMap R K) H (symbol R H k P)
    rw [polesLinMap_single, specialize_symbol]
    rfl

theorem linearIndependent_localization {ι : Type*} (S : Submonoid R) [IsLocalization S K]
    (H : MvPolynomial (Fin 4) R) {v : ι → Symbols R H}
    (hv : LinearIndependent R v) :
    LinearIndependent K (fun i => specialize (algebraMap R K) H (v i)) := by
  convert LinearIndependent.of_isLocalizedModule K S (localizeSymbols K S H) hv using 1
  ext i
  exact (localizeSymbols_eq_specialize K S H (v i)).symm

end LocalizationSymbols

section RationalRealization

/-- Rising factorial `(2/3)_k = ∏_{j < k} (3j + 2) / 3`. -/
def pochhammer23 (k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, ((3 * j + 2 : ℚ) / 3)

@[simp] theorem pochhammer23_zero : pochhammer23 0 = 1 := by simp [pochhammer23]

theorem pochhammer23_succ (k : ℕ) :
    pochhammer23 (k + 1) = pochhammer23 k * ((3 * k + 2 : ℚ) / 3) := by
  unfold pochhammer23
  rw [Finset.prod_range_succ]

theorem pochhammer23_one : pochhammer23 1 = 2 / 3 := by
  rw [pochhammer23_succ, pochhammer23_zero]; norm_num

theorem pochhammer23_two : pochhammer23 2 = 10 / 9 := by
  rw [pochhammer23_succ, pochhammer23_one]; norm_num

variable (F : Type*) [Field F]

/-- Spatial partial derivative `∂_i` extended to the 4-variable rational function field `F(z)`. -/
def spatialPartial (i : Fin 4) :
    Derivation ℤ (FractionRing (MvPolynomial (Fin 4) F))
      (FractionRing (MvPolynomial (Fin 4) F)) :=
  retagIntDeriv (i1 := Ring.toIntAlgebra _)
    (HoldoutConstruction.extendRingDerivation (P := MvPolynomial (Fin 4) F)
      (L := FractionRing (MvPolynomial (Fin 4) F))
      (@pderivInt F (Fin 4) _ _ (Ring.toIntAlgebra _) i))

@[simp] theorem spatialPartial_algebraMap (i : Fin 4) (P : MvPolynomial (Fin 4) F) :
    spatialPartial F i (algebraMap (MvPolynomial (Fin 4) F) _ P) =
      algebraMap (MvPolynomial (Fin 4) F) _ (pderiv i P) := by
  unfold spatialPartial
  rw [retagIntDeriv_apply, HoldoutConstruction.extendRingDerivation_apply, pderivInt_apply]

theorem spatialPartial_smul (i : Fin 4) (a : F) (x : FractionRing (MvPolynomial (Fin 4) F)) :
    spatialPartial F i (algebraMap F _ a * x) =
      algebraMap F _ a * spatialPartial F i x := by
  have ha : algebraMap F (FractionRing (MvPolynomial (Fin 4) F)) a =
      algebraMap (MvPolynomial (Fin 4) F) _ (C a) := rfl
  rw [ha, (spatialPartial F i).leibniz, spatialPartial_algebraMap, pderiv_C, map_zero,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

/-- Twisted rational divergence `D_H(W) = ∑ ∂_i W_i - (5 / (3 H)) ∑ W_i ∂_i H` in `F(z)`. -/
def twistedDiv {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F)
    (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) F)) :
    FractionRing (MvPolynomial (Fin 4) F) :=
  let ι := algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))
  (∑ i : Fin 4, spatialPartial F i (W i)) -
    ((5 : FractionRing (MvPolynomial (Fin 4) F)) / (3 * ι H)) *
      (∑ i : Fin 4, W i * ι (pderiv i H))

theorem twistedDiv_add {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F)
    (W V : Fin 4 → FractionRing (MvPolynomial (Fin 4) F)) :
    twistedDiv H (W + V) = twistedDiv H W + twistedDiv H V := by
  simp only [twistedDiv, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

theorem twistedDiv_smul {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F)
    (a : F) (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) F)) :
    twistedDiv H (a • W) = a • twistedDiv H W := by
  simp only [twistedDiv, Pi.smul_apply, Algebra.smul_def, spatialPartial_smul, mul_assoc,
    ← Finset.mul_sum]
  ring

/-- `F`-linear map `W ↦ D_H(W)` on `F(z)^4`. -/
def twistedDivLin {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F) :
    (Fin 4 → FractionRing (MvPolynomial (Fin 4) F)) →ₗ[F]
      FractionRing (MvPolynomial (Fin 4) F) where
  toFun := twistedDiv H
  map_add' := twistedDiv_add H
  map_smul' := twistedDiv_smul H

/-- Subspace `im(D_H) ⊆ F(z)`. -/
def twistedDivRange {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F) :
    Submodule F (FractionRing (MvPolynomial (Fin 4) F)) :=
  LinearMap.range (twistedDivLin H)

/-- Quotient `F(z) / im(D_H)` receiving the rational realization of twisted pole symbols. -/
abbrev RationalQuotient {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F) :=
  FractionRing (MvPolynomial (Fin 4) F) ⧸ twistedDivRange H

/-- Raw realization `⟨P, k⟩ ↦ (2/3)_k * P * H^(1 - k)` into `F(z)`. -/
def rawRationalRealize {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F) :
    Poles F →ₗ[F] FractionRing (MvPolynomial (Fin 4) F) :=
  Finsupp.lsum F fun k =>
    { toFun := fun P =>
        (pochhammer23 k : FractionRing (MvPolynomial (Fin 4) F)) *
          algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)) P *
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)) H) ^ (1 - (k : ℤ))
      map_add' := fun P Q => by simp only [map_add]; ring
      map_smul' := fun a P => by
        simp only [RingHom.id_apply, map_mul, Algebra.smul_def]
        change _ * (algebraMap F _ a * _) * _ = algebraMap F _ a * (_ * _ * _)
        ring }

@[simp] theorem rawRationalRealize_single {F : Type*} [Field F] (H : MvPolynomial (Fin 4) F)
    (k : ℕ) (P : MvPolynomial (Fin 4) F) :
    rawRationalRealize H (Finsupp.single k P) =
      (pochhammer23 k : FractionRing (MvPolynomial (Fin 4) F)) *
        algebraMap (MvPolynomial (Fin 4) F) _ P *
        (algebraMap (MvPolynomial (Fin 4) F) _ H) ^ (1 - (k : ℤ)) := by
  simp [rawRationalRealize]

private theorem deriv_zpow_sub_one {L : Type*} [Field L] [Algebra ℤ L]
    (D : Derivation ℤ L L) (x : L) (hx : x ≠ 0) (k : ℕ) :
    D (x ^ (1 - (k : ℤ))) = ((1 - (k : ℤ) : ℤ) : L) * x ^ (-(k : ℤ)) * D x := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, neg_zero, zpow_one, zpow_zero, Int.cast_one, one_mul]
  | succ k =>
    cases k with
    | zero =>
      simp only [zero_add, Nat.cast_one, sub_self, zpow_zero, Int.cast_zero, zero_mul,
        Derivation.map_one_eq_zero]
    | succ m =>
      have hpow : x ^ (1 - ((m + 2 : ℕ) : ℤ)) = (x ^ (m + 1))⁻¹ := by
        rw [show (1 : ℤ) - ((m + 2 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have hpow2 : x ^ (-((m + 2 : ℕ) : ℤ)) = (x ^ (m + 2))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      rw [hpow, hpow2, Derivation.leibniz_inv, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      have hxm1 : x ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx
      have hxm2 : x ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hx
      have hsub : ((1 - ((m + 2 : ℕ) : ℤ) : ℤ) : L) = -((m + 1 : ℕ) : L) := by
        push_cast; ring
      rw [hsub]
      field_simp [hx, hxm1, hxm2]
      rw [pow_succ x (m + 1), pow_succ x m]
      ring

private theorem deriv_ratCast {L : Type*} [Field L] [CharZero L] [Algebra ℤ L]
    (D : Derivation ℤ L L) (q : ℚ) : D (q : L) = 0 := by
  rw [Rat.cast_def, Derivation.leibniz_div, Derivation.map_intCast, Derivation.map_natCast]
  simp

private theorem rawRationalRealize_relGen_mem {F : Type*} [Field F] [CharZero F]
    (H : MvPolynomial (Fin 4) F) (hH : H ≠ 0) (k : ℕ) (i : Fin 4) (Q : MvPolynomial (Fin 4) F) :
    rawRationalRealize H (relGen F H k i Q) ∈ twistedDivRange H := by
  classical
  have hH0 : algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)) H ≠ 0 :=
    fun h => hH (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  let W : Fin 4 → FractionRing (MvPolynomial (Fin 4) F) :=
    Pi.single i (-((pochhammer23 k : FractionRing (MvPolynomial (Fin 4) F)) *
      algebraMap (MvPolynomial (Fin 4) F) _ Q *
      (algebraMap (MvPolynomial (Fin 4) F) _ H) ^ (1 - (k : ℤ))))
  refine ⟨W, ?_⟩
  change twistedDiv H W = rawRationalRealize H (relGen F H k i Q)
  simp only [twistedDiv, W, relGen, map_sub, rawRationalRealize_single]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, map_neg, (spatialPartial F i).leibniz, smul_eq_mul,
      spatialPartial_algebraMap,
      deriv_zpow_sub_one (spatialPartial F i) _ hH0 k,
      deriv_ratCast (spatialPartial F i) (pochhammer23 k), mul_zero, add_zero]
    have hpoch : (pochhammer23 (k + 1) : FractionRing (MvPolynomial (Fin 4) F)) =
        (pochhammer23 k : FractionRing (MvPolynomial (Fin 4) F)) *
          ((3 * (k : FractionRing (MvPolynomial (Fin 4) F)) + 2) / 3) := by
      simp only [pochhammer23_succ, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
        Rat.cast_ofNat, Rat.cast_natCast]
    have hz1 : (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by omega
    have hpow_mul : (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)) H) ^ (1 - (k : ℤ)) =
        (algebraMap (MvPolynomial (Fin 4) F) _ H) ^ (-(k : ℤ)) *
          algebraMap (MvPolynomial (Fin 4) F) _ H := by
      rw [← zpow_add_one₀ hH0]; congr 1; omega
    have h3 : (3 : FractionRing (MvPolynomial (Fin 4) F)) ≠ 0 := by norm_num
    rw [hz1, hpoch, map_mul, hpow_mul]
    push_cast
    field_simp [hH0, h3]
    ring
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

/-- Rational realization `Symbols F H →ₗ[F] F(z) / im(D_H)` over any char-0 field `F`. -/
def rationalRealize {F : Type*} [Field F] [CharZero F]
    (H : MvPolynomial (Fin 4) F) (hH : H ≠ 0) :
    Symbols F H →ₗ[F] RationalQuotient H :=
  Submodule.liftQ (relations F H) ((twistedDivRange H).mkQ.comp (rawRationalRealize H)) (by
    rw [relations, Submodule.span_le]
    rintro _ ⟨k, i, Q, rfl⟩
    change (twistedDivRange H).mkQ (rawRationalRealize H (relGen F H k i Q)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (rawRationalRealize_relGen_mem H hH k i Q))

@[simp] theorem rationalRealize_symbol {F : Type*} [Field F] [CharZero F]
    (H : MvPolynomial (Fin 4) F) (hH : H ≠ 0) (k : ℕ) (P : MvPolynomial (Fin 4) F) :
    rationalRealize H hH (symbol F H k P) =
      Submodule.Quotient.mk
        ((pochhammer23 k : FractionRing (MvPolynomial (Fin 4) F)) *
          algebraMap (MvPolynomial (Fin 4) F) _ P *
          (algebraMap (MvPolynomial (Fin 4) F) _ H) ^ (1 - (k : ℤ))) := by
  change (twistedDivRange H).mkQ (rawRationalRealize H (Finsupp.single k P)) = _
  rw [rawRationalRealize_single]
  rfl

/-- Kernel of `Label → F` under `Symbols F H → F(z) / im(D_H)` over any char-0 field `F`. -/
def frameKernel {F : Type*} [Field F] [CharZero F]
    (H : MvPolynomial (Fin 4) F) (hH : H ≠ 0) : Submodule F (Label → F) :=
  LinearMap.ker ((rationalRealize H hH).comp (vectorRealize H))

theorem mem_frameKernel_iff {F : Type*} [Field F] [CharZero F]
    (H : MvPolynomial (Fin 4) F) (hH : H ≠ 0) (v : Label → F) :
    v ∈ frameKernel H hH ↔
      ∃ W : Fin 4 → FractionRing (MvPolynomial (Fin 4) F),
        twistedDiv H W =
          (2 / 3 : FractionRing (MvPolynomial (Fin 4) F)) *
            (∑ i : Fin 32, algebraMap F _ (v (.inl i)) *
              algebraMap (MvPolynomial (Fin 4) F) _ (mon F (B6 i))) +
          (10 / 9 : FractionRing (MvPolynomial (Fin 4) F)) *
            (∑ j : Fin 16, algebraMap F _ (v (.inr j)) *
              algebraMap (MvPolynomial (Fin 4) F) _ (mon F (B12 j))) *
            (algebraMap (MvPolynomial (Fin 4) F) _ H)⁻¹ := by
  change rationalRealize H hH (vectorRealize H v) = 0 ↔ _
  simp only [vectorRealize, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, basisSymbol,
    rationalRealize_symbol]
  have hq : (∑ x : Label, v x • Submodule.Quotient.mk (p := twistedDivRange H)
      ((pochhammer23 (labelPole x) : FractionRing (MvPolynomial (Fin 4) F)) *
        algebraMap (MvPolynomial (Fin 4) F) _ (mon F (labelTuple x)) *
        (algebraMap (MvPolynomial (Fin 4) F) _ H) ^ (1 - (labelPole x : ℤ)))) =
      Submodule.Quotient.mk (p := twistedDivRange H)
        (∑ x : Label, v x •
          ((pochhammer23 (labelPole x) : FractionRing (MvPolynomial (Fin 4) F)) *
            algebraMap (MvPolynomial (Fin 4) F) _ (mon F (labelTuple x)) *
            (algebraMap (MvPolynomial (Fin 4) F) _ H) ^ (1 - (labelPole x : ℤ)))) := by
    simp only [← Submodule.Quotient.mk_smul]
    exact (map_sum (twistedDivRange H).mkQ _ _).symm
  rw [hq, Submodule.Quotient.mk_eq_zero]
  simp only [twistedDivRange, LinearMap.mem_range, twistedDivLin, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_sum_type, labelPole, labelTuple, pochhammer23_one,
    pochhammer23_two, Algebra.smul_def]
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W, hW.trans ?_⟩
    simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, Nat.cast_ofNat,
      show (1 : ℤ) - 2 = -1 by omega, zpow_neg_one, Rat.cast_div, Rat.cast_ofNat,
      Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring
  · rintro ⟨W, hW⟩
    refine ⟨W, hW.trans ?_⟩
    simp only [Nat.cast_one, sub_self, zpow_zero, mul_one, Nat.cast_ofNat,
      show (1 : ℤ) - 2 = -1 by omega, zpow_neg_one, Rat.cast_div, Rat.cast_ofNat,
      Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring

end RationalRealization

section GenericConnectionStability

/-- The 44-parameter polynomial ring over `ℂ`. -/
abbrev ParamPoly := MvPolynomial (Fin 44) ℂ

/-- The generic function field `K = Frac(ℂ[t_0, ..., t_43])`. -/
abbrev GenericField := FractionRing ParamPoly

/-- 4-variable polynomials over `K`. -/
abbrev GenericSpatialPoly := MvPolynomial (Fin 4) GenericField

/-- 4-variable rational functions `K(z)`. -/
abbrev GenericSpatialRat := FractionRing GenericSpatialPoly

/-- The universal 4-variable core sextic `H_t` over `K`. -/
def genericH : GenericSpatialPoly :=
  MvPolynomial.map (algebraMap ParamPoly GenericField) (universalH ℂ)

theorem fermatH_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : fermatH R ≠ 0 := by
  intro h
  have he := congrArg (fun P => P.coeff (Finsupp.single (0 : Fin 4) 6)) h
  simp only [fermatH, MvPolynomial.coeff_add, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial, Finsupp.single_eq_single_iff, MvPolynomial.coeff_zero] at he
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp [h10, h20, h30] at he

theorem universalH_ne_zero : universalH ℂ ≠ 0 := by
  intro h
  have hf := congrArg (MvPolynomial.map (MvPolynomial.eval (fun e : Fin 44 => (fermatPoint e : ℂ)))) h
  rw [map_universalH_fermat ℂ, map_zero] at hf
  exact fermatH_ne_zero ℂ hf

theorem genericH_ne_zero : genericH ≠ 0 := by
  intro h
  exact universalH_ne_zero (MvPolynomial.map_injective (algebraMap ParamPoly GenericField)
    (IsFractionRing.injective ParamPoly GenericField) (h.trans (map_zero _).symm))

/-- The actual generic rational twisted-divergence kernel `genericFrameKernel ≤ K^48`. -/
def genericFrameKernel : Submodule GenericField (Label → GenericField) :=
  frameKernel genericH genericH_ne_zero

theorem mem_genericFrameKernel_iff (v : Label → GenericField) :
    v ∈ genericFrameKernel ↔
      ∃ W : Fin 4 → GenericSpatialRat,
        twistedDiv genericH W =
          (2 / 3 : GenericSpatialRat) *
            (∑ i : Fin 32, algebraMap GenericField GenericSpatialRat (v (.inl i)) *
              algebraMap GenericSpatialPoly GenericSpatialRat (mon GenericField (B6 i))) +
          (10 / 9 : GenericSpatialRat) *
            (∑ j : Fin 16, algebraMap GenericField GenericSpatialRat (v (.inr j)) *
              algebraMap GenericSpatialPoly GenericSpatialRat (mon GenericField (B12 j))) *
            (algebraMap GenericSpatialPoly GenericSpatialRat genericH)⁻¹ :=
  mem_frameKernel_iff genericH genericH_ne_zero v

/-- Parameter partial derivative `∂_e` on `GenericField`. -/
def genericPartial (e : Fin 44) : Derivation ℤ GenericField GenericField :=
  retagIntDeriv (i1 := Ring.toIntAlgebra _)
    (HoldoutConstruction.extendRingDerivation (P := ParamPoly) (L := GenericField)
      (@pderivInt ℂ (Fin 44) _ _ (Ring.toIntAlgebra _) e))

@[simp] theorem genericPartial_algebraMap (e : Fin 44) (p : ParamPoly) :
    genericPartial e (algebraMap ParamPoly GenericField p) =
      algebraMap ParamPoly GenericField (pderiv e p) := by
  unfold genericPartial
  rw [retagIntDeriv_apply, HoldoutConstruction.extendRingDerivation_apply, pderivInt_apply]

/-- Coefficientwise parameter partial `∂_e` extended to `GenericSpatialRat = K(z)`. -/
def spatialParamPartial (e : Fin 44) : Derivation ℤ GenericSpatialRat GenericSpatialRat :=
  retagIntDeriv (i1 := Ring.toIntAlgebra _)
    (HoldoutConstruction.extendRingDerivation (P := GenericSpatialPoly) (L := GenericSpatialRat)
      (@coefficientDerivation GenericField (Fin 4) _ _ (Ring.toIntAlgebra _) (genericPartial e)))

@[simp] theorem spatialParamPartial_algebraMap (e : Fin 44) (P : GenericSpatialPoly) :
    spatialParamPartial e (algebraMap GenericSpatialPoly GenericSpatialRat P) =
      algebraMap GenericSpatialPoly GenericSpatialRat
        (coefficientDerivation (genericPartial e) P) := by
  unfold spatialParamPartial
  rw [retagIntDeriv_apply, HoldoutConstruction.extendRingDerivation_apply]
  apply congrArg (algebraMap GenericSpatialPoly GenericSpatialRat)
  ext m
  simp only [coefficientDerivation_coeff]

theorem spatialParamPartial_commute_spatialPartial (e : Fin 44) (i : Fin 4) :
    Function.Commute (spatialParamPartial e) (spatialPartial GenericField i) := by
  intro x
  unfold spatialParamPartial spatialPartial
  simp only [retagIntDeriv_apply]
  exact HoldoutConstruction.extendRingDerivation_commute
    (@coefficientDerivation GenericField (Fin 4) _ _ (Ring.toIntAlgebra _) (genericPartial e))
    (@pderivInt GenericField (Fin 4) _ _ (Ring.toIntAlgebra _) i)
    (fun P => @coefficientDerivation_commute_pderiv GenericField (Fin 4) _ _ _ (Ring.toIntAlgebra _)
      (genericPartial e) i P) x

/-- Twisted parameter derivative `∇_e(f) = ∂_e f - (5 / (3 H_t)) (∂_e H_t) f` on `K(z)`. -/
def twistedParamDeriv (e : Fin 44) (f : GenericSpatialRat) : GenericSpatialRat :=
  spatialParamPartial e f -
    ((5 : GenericSpatialRat) / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH)) *
      algebraMap GenericSpatialPoly GenericSpatialRat (coefficientDerivation (genericPartial e) genericH) * f

private theorem deriv_five_div_three {L : Type*} [Field L] [Algebra ℤ L] [CharZero L]
    (D : Derivation ℤ L L) (x : L) (hx : x ≠ 0) :
    D ((5 : L) / (3 * x)) = -(5 : L) * D x / (3 * x ^ 2) := by
  have h3 : (3 : L) ≠ 0 := by norm_num
  have h5 : D (5 : L) = 0 := by simpa using Derivation.map_natCast D 5
  have h3d : D (3 : L) = 0 := by simpa using Derivation.map_natCast D 3
  rw [Derivation.leibniz_div, h5, D.leibniz, h3d]
  simp only [smul_eq_mul, mul_zero, zero_sub]
  field_simp [hx, h3]
  ring

/-- Exact commutator `D_{H_t}(∇_e(W)) = ∇_e(D_{H_t}(W))` in `K(z)`. -/
theorem twistedDiv_twistedParamDeriv (e : Fin 44) (W : Fin 4 → GenericSpatialRat) :
    twistedDiv genericH (fun i => twistedParamDeriv e (W i)) =
      twistedParamDeriv e (twistedDiv genericH W) := by
  have hH0 : algebraMap GenericSpatialPoly GenericSpatialRat genericH ≠ 0 := fun h =>
    genericH_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have h3 : (3 : GenericSpatialRat) ≠ 0 := by norm_num
  have hterm : ∀ i : Fin 4,
      spatialPartial GenericField i (twistedParamDeriv e (W i)) -
        5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
          (twistedParamDeriv e (W i) *
            algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH)) =
      spatialParamPartial e (spatialPartial GenericField i (W i)) -
        5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
          algebraMap GenericSpatialPoly GenericSpatialRat (coefficientDerivation (genericPartial e) genericH) *
          spatialPartial GenericField i (W i) -
        (-(5 * algebraMap GenericSpatialPoly GenericSpatialRat (coefficientDerivation (genericPartial e) genericH) /
            (3 * (algebraMap GenericSpatialPoly GenericSpatialRat genericH) ^ 2)) *
          (W i * algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH)) +
         5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
          (spatialParamPartial e (W i) * algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH) +
           W i * algebraMap GenericSpatialPoly GenericSpatialRat
             (coefficientDerivation (genericPartial e) (pderiv i genericH))) -
         5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
          algebraMap GenericSpatialPoly GenericSpatialRat (coefficientDerivation (genericPartial e) genericH) *
          (5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
            (W i * algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH)))) := by
    intro i
    let Di : Derivation ℤ GenericSpatialRat GenericSpatialRat :=
      retagIntDeriv (spatialPartial GenericField i)
    have hDi_eq : ∀ x, spatialPartial GenericField i x = Di x := fun _ => rfl
    have hDi_alg : ∀ P : GenericSpatialPoly,
        Di (algebraMap GenericSpatialPoly GenericSpatialRat P) =
          algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i P) :=
      fun P => spatialPartial_algebraMap GenericField i P
    simp only [twistedParamDeriv, hDi_eq, map_sub, Di.leibniz, smul_eq_mul,
      deriv_five_div_three Di _ hH0, hDi_alg]
    rw [← hDi_eq ((spatialParamPartial e) (W i)),
      ← spatialParamPartial_commute_spatialPartial e i (W i),
      hDi_eq (W i), coefficientDerivation_commute_pderiv]
    field_simp [hH0, h3]
    ring
  change (∑ i : Fin 4, spatialPartial GenericField i (twistedParamDeriv e (W i))) -
      5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
        (∑ i : Fin 4, twistedParamDeriv e (W i) *
          algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH)) = _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  trans ∑ i : Fin 4,
      (spatialParamPartial e (spatialPartial GenericField i (W i)) -
        5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
          algebraMap GenericSpatialPoly GenericSpatialRat (coefficientDerivation (genericPartial e) genericH) *
          spatialPartial GenericField i (W i) -
        (-(5 * algebraMap GenericSpatialPoly GenericSpatialRat (coefficientDerivation (genericPartial e) genericH) /
            (3 * (algebraMap GenericSpatialPoly GenericSpatialRat genericH) ^ 2)) *
          (W i * algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH)) +
         5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
          (spatialParamPartial e (W i) * algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH) +
           W i * algebraMap GenericSpatialPoly GenericSpatialRat
             (coefficientDerivation (genericPartial e) (pderiv i genericH))) -
         5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
          algebraMap GenericSpatialPoly GenericSpatialRat (coefficientDerivation (genericPartial e) genericH) *
          (5 / (3 * algebraMap GenericSpatialPoly GenericSpatialRat genericH) *
            (W i * algebraMap GenericSpatialPoly GenericSpatialRat (pderiv i genericH)))))
  · exact Finset.sum_congr rfl fun i _ => hterm i
  · unfold twistedParamDeriv twistedDiv
    simp only [map_sub, map_sum, (spatialParamPartial e).leibniz, smul_eq_mul,
      deriv_five_div_three (spatialParamPartial e) _ hH0, spatialParamPartial_algebraMap,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcomm : (∑ x : Fin 4, algebraMap GenericSpatialPoly GenericSpatialRat (pderiv x genericH) *
          spatialParamPartial e (W x)) =
        ∑ x : Fin 4, spatialParamPartial e (W x) *
          algebraMap GenericSpatialPoly GenericSpatialRat (pderiv x genericH) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm]
    ring

private theorem twistedParamDeriv_rawRealize (e : Fin 44) (p : Poles GenericField) :
    twistedParamDeriv e (rawRationalRealize genericH p) =
      rawRationalRealize genericH (rawConnection (genericPartial e) genericH p) := by
  have hH0 : algebraMap GenericSpatialPoly GenericSpatialRat genericH ≠ 0 := fun h =>
    genericH_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  have h3 : (3 : GenericSpatialRat) ≠ 0 := by norm_num
  induction p using Finsupp.induction_linear with
  | zero => simp [twistedParamDeriv]
  | add p q hp hq =>
    simp only [map_add, twistedParamDeriv, mul_add] at hp hq ⊢
    linear_combination hp + hq
  | single k P =>
    simp only [rawRationalRealize_single, rawConnection_single, map_sub,
      twistedParamDeriv, (spatialParamPartial e).leibniz, smul_eq_mul,
      spatialParamPartial_algebraMap,
      deriv_ratCast (spatialParamPartial e) (pochhammer23 k),
      deriv_zpow_sub_one (spatialParamPartial e) _ hH0 k]
    have hpoch : (pochhammer23 (k + 1) : GenericSpatialRat) =
        (pochhammer23 k : GenericSpatialRat) * ((3 * (k : GenericSpatialRat) + 2) / 3) := by
      simp only [pochhammer23_succ, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
        Rat.cast_ofNat, Rat.cast_natCast]
    have hz1 : (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by omega
    have hpow_mul : (algebraMap GenericSpatialPoly GenericSpatialRat genericH) ^ (1 - (k : ℤ)) =
        (algebraMap GenericSpatialPoly GenericSpatialRat genericH) ^ (-(k : ℤ)) *
          algebraMap GenericSpatialPoly GenericSpatialRat genericH := by
      rw [← zpow_add_one₀ hH0]; congr 1; omega
    rw [hz1, hpoch, map_mul, hpow_mul]
    push_cast
    field_simp [hH0, h3]
    ring

/-- The Gauss–Manin connection preserves the kernel of `rationalRealize` on `Symbols K H_t`. -/
theorem rationalRealize_connection_zero (e : Fin 44) (x : Symbols GenericField genericH)
    (hx : rationalRealize genericH genericH_ne_zero x = 0) :
    rationalRealize genericH genericH_ne_zero (connection (genericPartial e) genericH x) = 0 := by
  refine Submodule.Quotient.induction_on _ x (fun p hp => ?_) hx
  change (twistedDivRange genericH).mkQ (rawRationalRealize genericH p) = 0 at hp
  obtain ⟨W, hW⟩ := (Submodule.Quotient.mk_eq_zero _).mp hp
  change (twistedDivRange genericH).mkQ
    (rawRationalRealize genericH (rawConnection (genericPartial e) genericH p)) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨fun i => twistedParamDeriv e (W i), ?_⟩
  change twistedDiv genericH (fun i => twistedParamDeriv e (W i)) = _
  rw [twistedDiv_twistedParamDeriv, ← twistedParamDeriv_rawRealize]
  exact congrArg (twistedParamDeriv e) hW

/-- Any matrix `B` intertwining `genericPartial e + B` with `connection (genericPartial e) genericH`
stabilizes `genericFrameKernel`. -/
theorem genericFrameKernel_stable (e : Fin 44)
    (B : Matrix Label Label GenericField)
    (hB : ∀ v : Label → GenericField,
      vectorRealize genericH (fun i => genericPartial e (v i) + B.mulVec v i) =
        connection (genericPartial e) genericH (vectorRealize genericH v))
    (v : Label → GenericField) (hv : v ∈ genericFrameKernel) :
    (fun i => genericPartial e (v i) + B.mulVec v i) ∈ genericFrameKernel := by
  change rationalRealize genericH genericH_ne_zero
    (vectorRealize genericH (fun i => genericPartial e (v i) + B.mulVec v i)) = 0
  rw [hB v]
  exact rationalRealize_connection_zero e (vectorRealize genericH v) hv

end GenericConnectionStability

end FptSymbols


