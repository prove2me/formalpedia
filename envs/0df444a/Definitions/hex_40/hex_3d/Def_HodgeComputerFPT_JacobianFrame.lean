-- Prove2me | Definitions.hex_40.hex_3d.Def_HodgeComputerFPT_JacobianFrame
-- name    : HodgeComputerFPT_JacobianFrame
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:49.215359+00:00
-- url     : https://prove2.me/theorems/403d31b8-662c-5a43-90a7-896cfabf0278
-- title:
--   Universal Jacobian frames, Fermat coefficient open, and regular connection
-- statement:
--   Constructs:
--   - `localizedDerivation`: extension of any `ℤ`-derivation across an arbitrary
--   localization `IsLocalization M S` (no integral-domain assumption),
--   - The three `σ`-odd Jacobian frame matrices in degrees `6`, `12`, `18` over
--   `ParamPoly = MvPolynomial (Fin 44) ℂ`, whose product determinant `denominator`
--   evaluates to `1` at the Fermat point,
--   - `OpenCoefficients := Localization.Away denominator`, its coordinate partials
--   `openPartial`, differential simplicity, regular connection matrices
--   `regularConnection : Fin 44 → Matrix Label Label OpenCoefficients`,
--   - Linear independence of the 48 normalized basis symbols on `OpenCoefficients`
--   and over `GenericField`,
--   - The pullback `regularFrameKernel` of `FptSymbols.genericFrameKernel` to
--   `OpenCoefficients`, together with its stability and spanning properties.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptJacobianFrame.lean

import Mathlib.Algebra.MvPolynomial.Degrees
import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols
import Definitions.hex_3c.hex_46.Def_HodgeComputerFPT_FermatPcurv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Universal Jacobian frames, Fermat coefficient open, and regular connection

Constructs:
- `localizedDerivation`: extension of any `ℤ`-derivation across an arbitrary
  localization `IsLocalization M S` (no integral-domain assumption),
- The three `σ`-odd Jacobian frame matrices in degrees `6`, `12`, `18` over
  `ParamPoly = MvPolynomial (Fin 44) ℂ`, whose product determinant `denominator`
  evaluates to `1` at the Fermat point,
- `OpenCoefficients := Localization.Away denominator`, its coordinate partials
  `openPartial`, differential simplicity, regular connection matrices
  `regularConnection : Fin 44 → Matrix Label Label OpenCoefficients`,
- Linear independence of the 48 normalized basis symbols on `OpenCoefficients`
  and over `GenericField`,
- The pullback `regularFrameKernel` of `FptSymbols.genericFrameKernel` to
  `OpenCoefficients`, together with its stability and spanning properties.
-/

set_option autoImplicit false
noncomputable section

namespace ResidueCoordinateIndependence
open MvPolynomial
variable {k σ : Type*} [Field k] [DecidableEq σ]

lemma pderiv_degree_lt (p : MvPolynomial σ k) (i : σ) (hp : 0 < p.totalDegree) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_lt_iff hp]
  intro m hm
  have hcoeff : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    have h := mem_support_iff.mp hm
    rw [coeff_pderiv] at h
    exact (mul_ne_zero_iff.mp h).1
  have hd := le_totalDegree (mem_support_iff.mpr hcoeff)
  have hs : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index]
    · simp
    · intros; rfl
    · intros; rfl
  rw [hs] at hd
  omega

lemma constant_of_partials_zero [CharZero k] (p : MvPolynomial σ k)
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m; simp
  · rw [coeff_C, if_neg (Ne.symm hm)]
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! hn
      exact hm (Finsupp.ext hn)
    have hs : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      Finsupp.sub_add_single_one_cancel hi
    have hc := congrArg (·.coeff (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, hs, MvPolynomial.coeff_zero] at hc
    have hz : (((m - Finsupp.single i 1 : σ →₀ ℕ) i) : k) + 1 ≠ 0 :=
      Nat.cast_add_one_ne_zero _
    exact (mul_eq_zero.mp hc).resolve_right hz
end ResidueCoordinateIndependence

namespace FptJacobianFrame

open MvPolynomial Matrix FptMonomials FptSymbols
open scoped BigOperators

section LocalizedDerivations

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra ℤ R] [Algebra ℤ S] [Algebra ℤ T] [Algebra R S]

private def locRep (M : Submonoid R) [IsLocalization M S] (z : S) : R × M :=
  Classical.choose (IsLocalization.surj M z)

omit [Algebra ℤ R] [Algebra ℤ S] in
private theorem locRep_spec (M : Submonoid R) [IsLocalization M S] (z : S) :
    z * algebraMap R S ((locRep M z).2 : R) = algebraMap R S (locRep M z).1 :=
  Classical.choose_spec (IsLocalization.surj M z)

private def quotDFun (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (z : S) : S :=
  let a := (locRep M z).1
  let s := (locRep M z).2
  let u := (IsLocalization.map_units S s).unit
  (algebraMap R S (D a) * algebraMap R S (s : R) -
    algebraMap R S a * algebraMap R S (D (s : R))) * (↑u⁻¹ : S) ^ 2

omit [Algebra ℤ S] in
private theorem quotDFun_spec (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (z : S) (b : R) (t : M)
    (hbt : z * algebraMap R S (t : R) = algebraMap R S b) :
    quotDFun M D z * algebraMap R S (t : R) ^ 2 =
      algebraMap R S (D b) * algebraMap R S (t : R) -
        algebraMap R S b * algebraMap R S (D (t : R)) := by
  let a := (locRep M z).1
  let s := (locRep M z).2
  let ι := algebraMap R S
  have hs : z * ι (s : R) = ι a := locRep_spec M z
  have hbt' : z * ι (t : R) = ι b := hbt
  have h1_mul : ι (a * (t : R)) = ι (b * (s : R)) := by
    simp only [map_mul, ← hs, ← hbt']; ring
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M S).mp h1_mul
  have hdu := congrArg (fun r => ι (D r)) hu
  simp only [D.leibniz, map_add, map_mul, smul_eq_mul] at hdu
  have h1 : ι a * ι (t : R) = ι b * ι (s : R) := by
    simpa only [map_mul] using h1_mul
  have hdu' : ι (u : R) * (ι (D a) * ι (t : R) + ι a * ι (D (t : R))) =
      ι (u : R) * (ι (D b) * ι (s : R) + ι b * ι (D (s : R))) := by
    have hcancel : ι (D (u : R)) * (ι a * ι (t : R)) = ι (D (u : R)) * (ι b * ι (s : R)) := by
      rw [h1]
    linear_combination hdu - hcancel
  have h2 : ι (D a) * ι (t : R) + ι a * ι (D (t : R)) =
      ι (D b) * ι (s : R) + ι b * ι (D (s : R)) :=
    (IsLocalization.map_units S u).mul_left_cancel hdu'
  have hus : IsUnit (ι (s : R) ^ 2) := (IsLocalization.map_units S s).pow 2
  apply hus.mul_right_cancel
  have hinv : (↑(IsLocalization.map_units S s).unit⁻¹ : S) * ι (s : R) = 1 :=
    (IsLocalization.map_units S s).unit.inv_mul
  have hlhs : quotDFun M D z * ι (t : R) ^ 2 * ι (s : R) ^ 2 =
      (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) * ι (t : R) ^ 2 := by
    change ((ι (D a) * ι (s : R) - ι a * ι (D (s : R))) *
        (↑(IsLocalization.map_units S s).unit⁻¹ : S) ^ 2) * ι (t : R) ^ 2 * ι (s : R) ^ 2 = _
    calc
      _ = (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) *
            ((↑(IsLocalization.map_units S s).unit⁻¹ : S) * ι (s : R)) ^ 2 * ι (t : R) ^ 2 := by ring
      _ = _ := by rw [hinv, one_pow, mul_one]
  rw [hlhs]
  linear_combination ι (s : R) * ι (t : R) * h2 - (ι (t : R) * ι (D (s : R)) + ι (s : R) * ι (D (t : R))) * h1

omit [Algebra ℤ S] in
private theorem quotDFun_algebraMap (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (a : R) :
    quotDFun M D (algebraMap R S a) = algebraMap R S (D a) := by
  have h := quotDFun_spec M D (algebraMap R S a) a 1 (by simp)
  simpa only [Submonoid.coe_one, map_one, one_pow, mul_one, Derivation.map_one_eq_zero,
    map_zero, mul_zero, sub_zero] using h

omit [Algebra ℤ S] in
private theorem quotDFun_add (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (x y : S) :
    quotDFun M D (x + y) = quotDFun M D x + quotDFun M D y := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, t⟩, hy⟩ := IsLocalization.surj M y
  let ι := algebraMap R S
  have hxy : (x + y) * ι ((s * t : M) : R) = ι (a * (t : R) + b * (s : R)) := by
    simp only [Submonoid.coe_mul, map_add, map_mul]
    calc
      (x + y) * (ι (s : R) * ι (t : R)) = (x * ι (s : R)) * ι (t : R) + (y * ι (t : R)) * ι (s : R) := by ring
      _ = ι a * ι (t : R) + ι b * ι (s : R) := by rw [hx, hy]
  have hu : IsUnit (ι (s : R) ^ 2 * ι (t : R) ^ 2) :=
    ((IsLocalization.map_units S s).pow 2).mul ((IsLocalization.map_units S t).pow 2)
  apply hu.mul_right_cancel
  have h1 := quotDFun_spec M D (x + y) (a * (t : R) + b * (s : R)) (s * t) hxy
  have h2 := quotDFun_spec M D x a s hx
  have h3 := quotDFun_spec M D y b t hy
  simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul] at h1
  calc
    quotDFun M D (x + y) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) =
        quotDFun M D (x + y) * (ι (s : R) * ι (t : R)) ^ 2 := by ring
    _ = (ι a * ι (D (t : R)) + ι (t : R) * ι (D a) + (ι b * ι (D (s : R)) + ι (s : R) * ι (D b))) *
          (ι (s : R) * ι (t : R)) -
        (ι a * ι (t : R) + ι b * ι (s : R)) * (ι (s : R) * ι (D (t : R)) + ι (t : R) * ι (D (s : R))) := h1
    _ = (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) * ι (t : R) ^ 2 +
        (ι (D b) * ι (t : R) - ι b * ι (D (t : R))) * ι (s : R) ^ 2 := by ring
    _ = (quotDFun M D x * ι (s : R) ^ 2) * ι (t : R) ^ 2 +
        (quotDFun M D y * ι (t : R) ^ 2) * ι (s : R) ^ 2 := by rw [h2, h3]
    _ = (quotDFun M D x + quotDFun M D y) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) := by ring

omit [Algebra ℤ S] in
private theorem quotDFun_mul (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (x y : S) :
    quotDFun M D (x * y) = x • quotDFun M D y + y • quotDFun M D x := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, t⟩, hy⟩ := IsLocalization.surj M y
  let ι := algebraMap R S
  have hxy : (x * y) * ι ((s * t : M) : R) = ι (a * b) := by
    simp only [Submonoid.coe_mul, map_mul]
    calc
      x * y * (ι (s : R) * ι (t : R)) = (x * ι (s : R)) * (y * ι (t : R)) := by ring
      _ = ι a * ι b := by rw [hx, hy]
  have hu : IsUnit (ι (s : R) ^ 2 * ι (t : R) ^ 2) :=
    ((IsLocalization.map_units S s).pow 2).mul ((IsLocalization.map_units S t).pow 2)
  apply hu.mul_right_cancel
  have h1 := quotDFun_spec M D (x * y) (a * b) (s * t) hxy
  have h2 := quotDFun_spec M D x a s hx
  have h3 := quotDFun_spec M D y b t hy
  simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul] at h1
  simp only [smul_eq_mul]
  calc
    quotDFun M D (x * y) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) =
        quotDFun M D (x * y) * (ι (s : R) * ι (t : R)) ^ 2 := by ring
    _ = (ι a * ι (D b) + ι b * ι (D a)) * (ι (s : R) * ι (t : R)) -
        ι a * ι b * (ι (s : R) * ι (D (t : R)) + ι (t : R) * ι (D (s : R))) := h1
    _ = (ι a * ι (s : R)) * (ι (D b) * ι (t : R) - ι b * ι (D (t : R))) +
        (ι b * ι (t : R)) * (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) := by ring
    _ = (x * ι (s : R) * ι (s : R)) * (quotDFun M D y * ι (t : R) ^ 2) +
        (y * ι (t : R) * ι (t : R)) * (quotDFun M D x * ι (s : R) ^ 2) := by rw [hx, hy, h2, h3]
    _ = (x * quotDFun M D y + y * quotDFun M D x) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) := by ring

/-- Extension of any `ℤ`-derivation `D : Derivation ℤ R R` across an arbitrary localization
`IsLocalization M S` (valid without integral-domain assumptions). -/
def localizedDerivation (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) : Derivation ℤ S S :=
  mkIntDeriv
    { toFun := quotDFun M D
      map_zero' := by
        simpa only [map_zero] using quotDFun_algebraMap (S := S) M D 0
      map_add' := quotDFun_add M D }
    (by
      change quotDFun M D 1 = 0
      simpa only [map_one, Derivation.map_one_eq_zero, map_zero] using
        quotDFun_algebraMap (S := S) M D 1)
    (quotDFun_mul M D)

@[simp] theorem localizedDerivation_algebraMap (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (a : R) :
    localizedDerivation M D (algebraMap R S a) = algebraMap R S (D a) :=
  quotDFun_algebraMap M D a

omit [Algebra ℤ R] in
/-- Any ring homomorphism intertwining two derivations on the base ring intertwines them
on the entire localization. -/
theorem derivation_commutes_of_algebraMap (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ S S) (E : Derivation ℤ T T) (φ : S →+* T)
    (h : ∀ a : R, E (φ (algebraMap R S a)) = φ (D (algebraMap R S a))) (z : S) :
    E (φ z) = φ (D z) := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M z
  have h1 := congrArg (fun x => E (φ x)) hs
  have h2 := congrArg (fun x => φ (D x)) hs
  simp only [map_mul, E.leibniz, D.leibniz, map_add, smul_eq_mul, h] at h1 h2
  have heq : φ (algebraMap R S (s : R)) * E (φ z) = φ (algebraMap R S (s : R)) * φ (D z) := by
    linear_combination h1 - h2
  exact ((IsLocalization.map_units S s).map φ).mul_left_cancel heq

end LocalizedDerivations

section HomogeneousJacobianFrames

/-- Bigrading `(totalDeg, yParity mod 2)` on the 4 variables `(x₀, x₁, y₀, y₁)`. -/
def bidegreeWeight : Fin 4 → ℕ × ZMod 2
  | 0 => (1, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 1)

/-- Homogeneous of total degree `n` and `σ`-parity `χ ∈ ZMod 2`. -/
abbrev HG {R : Type*} [CommRing R] (P : MvPolynomial (Fin 4) R) (n : ℕ) (χ : ZMod 2) : Prop :=
  P.IsWeightedHomogeneous bidegreeWeight (n, χ)

theorem weight_toExp (t : Tuple) :
    Finsupp.weight bidegreeWeight (toExp t) = (totalDeg t, (yParity t : ZMod 2)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [toExp_apply, Fin.sum_univ_four, bidegreeWeight, Prod.smul_mk, Prod.mk_add_mk,
    totalDeg, yParity]
  apply Prod.ext
  · simp only [smul_eq_mul, mul_one]
  · simp only [nsmul_eq_mul, mul_zero, mul_one, zero_add, ← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff (t 2 + t 3) ((t 2 + t 3) % 2) 2).mpr
      (Nat.mod_modEq (t 2 + t 3) 2).symm

theorem weight_single_five (i : Fin 4) :
    Finsupp.weight bidegreeWeight (Finsupp.single i 5) = (5, (bidegreeWeight i).2) := by
  rw [Finsupp.weight_single]
  fin_cases i <;> decide

theorem weight_exp (a : Exp) :
    Finsupp.weight bidegreeWeight a = (totalDeg (fun i => a i), (yParity (fun i => a i) : ZMod 2)) := by
  have ha : toExp (fun i => a i) = a := by ext i; simp [toExp_apply]
  simpa only [ha] using weight_toExp (fun i => a i)

/-- Finite index type of 4-variable monomials of total degree `n` and `σ`-parity `χ`. -/
abbrev Index (n : ℕ) (χ : ZMod 2) :=
  {t : Fin 4 → Fin (n + 1) //
    Finsupp.weight bidegreeWeight (toExp (fun i => (t i).val)) = (n, χ)}

def exp {n : ℕ} {χ : ZMod 2} (e : Index n χ) : Exp :=
  toExp (fun i => (e.val i).val)

theorem exp_injective {n : ℕ} {χ : ZMod 2} :
    Function.Injective (exp (n := n) (χ := χ)) := by
  intro a b h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa only [exp, toExp_apply] using congrArg (fun x : Exp => x i) h

theorem exists_index {n : ℕ} {χ : ZMod 2} (a : Exp)
    (ha : Finsupp.weight bidegreeWeight a = (n, χ)) :
    ∃ e : Index n χ, exp e = a := by
  have hd : totalDeg (fun i => a i) = n := congrArg Prod.fst ((weight_exp a).symm.trans ha)
  have hb (i : Fin 4) : a i < n + 1 := by
    unfold totalDeg at hd
    dsimp only at hd
    fin_cases i
    · change a 0 < n + 1; omega
    · change a 1 < n + 1; omega
    · change a 2 < n + 1; omega
    · change a 3 < n + 1; omega
  let t : Fin 4 → Fin (n + 1) := fun i => ⟨a i, hb i⟩
  have ht : toExp (fun i => (t i).val) = a := by ext i; simp [t, toExp_apply]
  exact ⟨⟨t, ht ▸ ha⟩, ht⟩

def Standard {n : ℕ} {χ : ZMod 2} (e : Index n χ) : Prop :=
  ∀ i : Fin 4, exp e i < 5

abbrev Bounded (n : ℕ) (χ : ZMod 2) := {e : Index n χ // Standard e}

theorem exists_pivot {n : ℕ} {χ : ZMod 2} {e : Index n χ} (h : ¬ Standard e) :
    ∃ i : Fin 4, Finsupp.single i 5 ≤ exp e := by
  unfold Standard at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, Finsupp.single_le_iff.mpr hi⟩

def pivot {n : ℕ} {χ : ZMod 2} {e : Index n χ} (h : ¬ Standard e) : Fin 4 :=
  (exists_pivot h).choose

theorem pivot_le {n : ℕ} {χ : ZMod 2} {e : Index n χ} (h : ¬ Standard e) :
    Finsupp.single (pivot h) 5 ≤ exp e :=
  (exists_pivot h).choose_spec

/-- The universal sextic `universalH R` is `(6, 0)`-homogeneous over any `CommRing R`. -/
theorem universalH_homogeneous (R : Type*) [CommRing R] :
    HG (universalH R) 6 0 := by
  unfold universalH
  apply (weightedHomogeneousSubmodule (MvPolynomial (Fin 44) R) bidegreeWeight (6, 0)).sum_mem
  intro e _
  have hw : Finsupp.weight bidegreeWeight (toExp (E44 e)) = (6, 0) := by
    rw [weight_toExp, E44_deg e, E44_even e]
    rfl
  exact isWeightedHomogeneous_monomial bidegreeWeight (toExp (E44 e)) (X e) hw

theorem mapped_universalH_homogeneous {R : Type*} [CommRing R] (φ : ParamPoly →+* R) :
    HG (MvPolynomial.map φ (universalH ℂ)) 6 0 := by
  have h : MvPolynomial.map φ (universalH ℂ) =
      ∑ e : Fin 44, monomial (toExp (E44 e)) (φ (X e)) := by
    simp only [universalH, map_sum, map_monomial]
  rw [h]
  apply (weightedHomogeneousSubmodule R bidegreeWeight (6, 0)).sum_mem
  intro e _
  have hw : Finsupp.weight bidegreeWeight (toExp (E44 e)) = (6, 0) := by
    rw [weight_toExp, E44_deg e, E44_even e]
    rfl
  exact isWeightedHomogeneous_monomial bidegreeWeight (toExp (E44 e)) (φ (X e)) hw

private theorem hg_pderiv {R : Type*} [CommRing R] {P : MvPolynomial (Fin 4) R}
    {n m : ℕ} {χ κ : ZMod 2} {i : Fin 4}
    (hP : HG P n χ) (hd : m + (bidegreeWeight i).1 = n) (hχ : κ + (bidegreeWeight i).2 = χ) :
    HG (pderiv i P) m κ := by
  intro d hne
  rw [coeff_pderiv] at hne
  have hPne : P.coeff (d + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hne
  have hw := hP hPne
  rw [map_add, Finsupp.weight_single, one_smul] at hw
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  apply Prod.ext
  · change (Finsupp.weight bidegreeWeight d).1 = m
    change (Finsupp.weight bidegreeWeight d).1 + (bidegreeWeight i).1 = n at h1
    omega
  · change (Finsupp.weight bidegreeWeight d).2 = κ
    change (Finsupp.weight bidegreeWeight d).2 + (bidegreeWeight i).2 = χ at h2
    exact add_right_cancel (h2.trans hχ.symm)

theorem partial_homogeneous {R : Type*} [CommRing R] (φ : ParamPoly →+* R) (i : Fin 4) :
    HG (pderiv i (MvPolynomial.map φ (universalH ℂ))) 5 (bidegreeWeight i).2 := by
  refine hg_pderiv (mapped_universalH_homogeneous φ) ?_ ?_
  · fin_cases i <;> decide
  · fin_cases i <;> decide

/-- Square frame column `j`: standard monomial if all exponents `< 5`, else `(1/6) z^{a - 5 e_i} ∂_i H_t`. -/
def column {n : ℕ} {χ : ZMod 2} (e : Index n χ) : MvPolynomial (Fin 4) ParamPoly := by
  classical
  exact if h : Standard e then monomial (exp e) 1 else
    let i := pivot h
    monomial (exp e - Finsupp.single i 5) (C (6 : ℂ)⁻¹) * pderiv i (universalH ℂ)

/-- Evaluation of `ParamPoly` at the Fermat point `x₀⁶ + x₁⁶ + y₀⁶ + y₁⁶`. -/
def fermatEvalParam : ParamPoly →+* ℂ :=
  MvPolynomial.eval (fun e : Fin 44 => (fermatPoint e : ℂ))

theorem map_universalH_fermatEvalParam :
    MvPolynomial.map fermatEvalParam (universalH ℂ) = fermatH ℂ :=
  map_universalH_fermat ℂ

private theorem pderiv_fermatH_C (i : Fin 4) :
    pderiv i (fermatH ℂ) = monomial (Finsupp.single i 5) (6 : ℂ) := by
  have h1 : pderiv i (fermatH ℂ) = C (6 : ℂ) * X i ^ 5 := by
    rw [map_ofNat]
    fin_cases i <;>
      simp [fermatH, map_add, Derivation.leibniz_pow]
  rw [h1, X_pow_eq_monomial, C_mul_monomial, mul_one]

theorem fermat_column {n : ℕ} {χ : ZMod 2} (e : Index n χ) :
    MvPolynomial.map fermatEvalParam (column e) = monomial (exp e) (1 : ℂ) := by
  classical
  unfold column
  split_ifs with h
  · simp
  · simp only [map_mul, map_monomial, fermatEvalParam, eval_C, ← pderiv_map]
    rw [map_universalH_fermat ℂ, pderiv_fermatH_C, monomial_mul,
      inv_mul_cancel₀ (by norm_num : (6 : ℂ) ≠ 0), tsub_add_cancel_of_le (pivot_le h)]

def frameMatrix (n : ℕ) (χ : ZMod 2) : Matrix (Index n χ) (Index n χ) ParamPoly :=
  fun i j => (column j).coeff (exp i)

theorem fermat_frameMatrix (n : ℕ) (χ : ZMod 2) :
    (frameMatrix n χ).map fermatEvalParam = 1 := by
  classical
  ext i j
  change fermatEvalParam ((column j).coeff (exp i)) = (1 : Matrix (Index n χ) _ ℂ) i j
  rw [← coeff_map, fermat_column, coeff_monomial, Matrix.one_apply]
  simp [exp_injective.eq_iff, eq_comm]

def frameDet (n : ℕ) (χ : ZMod 2) : ParamPoly := (frameMatrix n χ).det

@[simp] theorem fermat_frameDet (n : ℕ) (χ : ZMod 2) :
    fermatEvalParam (frameDet n χ) = 1 := by
  rw [frameDet, RingHom.map_det]
  change ((frameMatrix n χ).map fermatEvalParam).det = 1
  rw [fermat_frameMatrix, Matrix.det_one]

theorem mapped_column_homogeneous {R : Type*} [CommRing R] (φ : ParamPoly →+* R)
    {n : ℕ} {χ : ZMod 2} (e : Index n χ) :
    HG (MvPolynomial.map φ (column e)) n χ := by
  classical
  unfold column
  split_ifs with h
  · rw [map_monomial]
    exact isWeightedHomogeneous_monomial bidegreeWeight _ _ e.property
  · simp only [map_mul, map_monomial, ← pderiv_map]
    let i := pivot h
    let a := exp e - Finsupp.single i 5
    have hg : Finsupp.weight bidegreeWeight a + (5, (bidegreeWeight i).2) = (n, χ) := by
      rw [← weight_single_five, ← map_add, tsub_add_cancel_of_le (pivot_le h)]
      exact e.property
    change IsWeightedHomogeneous bidegreeWeight _ (n, χ)
    rw [← hg]
    exact (isWeightedHomogeneous_monomial bidegreeWeight a _ rfl).mul (partial_homogeneous φ i)

theorem exists_column_expansion {R : Type*} [CommRing R] (φ : ParamPoly →+* R)
    {n : ℕ} {χ : ZMod 2} (hd : IsUnit (φ (frameDet n χ)))
    (P : MvPolynomial (Fin 4) R) (hP : HG P n χ) :
    ∃ c : Index n χ → R, ∑ j, c j • MvPolynomial.map φ (column j) = P := by
  classical
  let A := (frameMatrix n χ).map φ
  have hA : IsUnit A.det := by
    rw [frameDet, RingHom.map_det] at hd
    exact hd
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr hA)) (fun j => P.coeff (exp j))
  refine ⟨c, ?_⟩
  let r := ∑ j, c j • MvPolynomial.map φ (column j)
  have hr : HG r n χ := (weightedHomogeneousSubmodule R bidegreeWeight (n, χ)).sum_mem
    fun j _ => (weightedHomogeneousSubmodule R bidegreeWeight (n, χ)).smul_mem _
      (mapped_column_homogeneous φ j)
  apply MvPolynomial.ext
  intro v
  by_cases hv : Finsupp.weight bidegreeWeight v = (n, χ)
  · obtain ⟨e, rfl⟩ := exists_index v hv
    simpa only [A, Matrix.mulVec, dotProduct, frameMatrix, Matrix.map_apply, coeff_sum,
      coeff_smul, smul_eq_mul, coeff_map, mul_comm] using congrFun hc e
  · have zero {t : MvPolynomial (Fin 4) R} (ht : HG t n χ) : t.coeff v = 0 := by
      by_contra h
      exact hv (ht h)
    exact (zero hr).trans (zero hP).symm

end HomogeneousJacobianFrames

section GradedEnumeration

private def S6 : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun p =>
    p.1.val + p.2.1.val + p.2.2.val ≤ 6 ∧
      6 ≤ p.1.val + p.2.1.val + p.2.2.val + 4 ∧
      (6 - p.1.val - p.2.1.val) % 2 = 1

private def countC (n a b : ℕ) : ℕ :=
  (if a + b + 0 ≤ n ∧ n ≤ a + b + 0 + 4 ∧ (n - a - b) % 2 = 1 then 1 else 0) +
  (if a + b + 1 ≤ n ∧ n ≤ a + b + 1 + 4 ∧ (n - a - b) % 2 = 1 then 1 else 0) +
  (if a + b + 2 ≤ n ∧ n ≤ a + b + 2 + 4 ∧ (n - a - b) % 2 = 1 then 1 else 0) +
  (if a + b + 3 ≤ n ∧ n ≤ a + b + 3 + 4 ∧ (n - a - b) % 2 = 1 then 1 else 0) +
  (if a + b + 4 ≤ n ∧ n ≤ a + b + 4 + 4 ∧ (n - a - b) % 2 = 1 then 1 else 0)

private theorem sum_c_eq_countC (n a b : ℕ) :
    (∑ c : Fin 5,
      if a + b + c.val ≤ n ∧ n ≤ a + b + c.val + 4 ∧ (n - a - b) % 2 = 1 then 1 else 0) =
      countC n a b := by
  rw [Fin.sum_univ_five]
  rfl

private def countBC (n a : ℕ) : ℕ :=
  countC n a 0 + countC n a 1 + countC n a 2 + countC n a 3 + countC n a 4

private theorem sum_b_eq_countBC (n a : ℕ) :
    (∑ b : Fin 5, countC n a b.val) = countBC n a := by
  rw [Fin.sum_univ_five]
  rfl

private theorem S6_card : S6.card = 32 := by
  rw [S6, Finset.card_filter]
  simp only [Fintype.sum_prod_type, sum_c_eq_countC, sum_b_eq_countBC]
  rw [Fin.sum_univ_five]
  rfl

private def S12 : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun p =>
    p.1.val + p.2.1.val + p.2.2.val ≤ 12 ∧
      12 ≤ p.1.val + p.2.1.val + p.2.2.val + 4 ∧
      (12 - p.1.val - p.2.1.val) % 2 = 1

private theorem S12_card : S12.card = 16 := by
  rw [S12, Finset.card_filter]
  simp only [Fintype.sum_prod_type, sum_c_eq_countC, sum_b_eq_countBC]
  rw [Fin.sum_univ_five]
  rfl

private theorem B6_complete_fin :
    ∀ a b c d : Fin 5, a.val + b.val + c.val + d.val = 6 → (c.val + d.val) % 2 = 1 →
      ∃ i : Fin 32, B6 i 0 = a.val ∧ B6 i 1 = b.val ∧ B6 i 2 = c.val ∧ B6 i 3 = d.val := by
  let f : Fin 32 → Fin 5 × Fin 5 × Fin 5 := fun i =>
    (⟨B6 i 0, by have := B6_le_four i 0; omega⟩,
     ⟨B6 i 1, by have := B6_le_four i 1; omega⟩,
     ⟨B6 i 2, by have := B6_le_four i 2; omega⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply B6_injective
    have h0 : B6 i 0 = B6 j 0 := congrArg (fun p => p.1.val) hij
    have h1 : B6 i 1 = B6 j 1 := congrArg (fun p => p.2.1.val) hij
    have h2 : B6 i 2 = B6 j 2 := congrArg (fun p => p.2.2.val) hij
    have hi := B6_deg i; have hj := B6_deg j
    unfold totalDeg at hi hj
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · change B6 i 3 = B6 j 3; omega
  have hsub : Finset.univ.image f ⊆ S6 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hd := B6_deg i; have h3 := B6_le_four i 3; have hpar := B6_odd i
    unfold totalDeg at hd; unfold yParity at hpar
    simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and, f]
    omega
  have heq : Finset.univ.image f = S6 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, S6_card])
  intro a b c d hdeg hpar
  have hmem : (a, b, c) ∈ Finset.univ.image f := by
    rw [heq]
    simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and]
    have hd4 : d.val ≤ 4 := by omega
    omega
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  have h0 : B6 i 0 = a.val := congrArg (fun p => p.1.val) hi
  have h1 : B6 i 1 = b.val := congrArg (fun p => p.2.1.val) hi
  have h2 : B6 i 2 = c.val := congrArg (fun p => p.2.2.val) hi
  have hdi := B6_deg i; unfold totalDeg at hdi
  exact ⟨i, h0, h1, h2, by omega⟩

private theorem B12_complete_fin :
    ∀ a b c d : Fin 5, a.val + b.val + c.val + d.val = 12 → (c.val + d.val) % 2 = 1 →
      ∃ j : Fin 16, B12 j 0 = a.val ∧ B12 j 1 = b.val ∧ B12 j 2 = c.val ∧ B12 j 3 = d.val := by
  let f : Fin 16 → Fin 5 × Fin 5 × Fin 5 := fun j =>
    (⟨B12 j 0, by have := B12_le_four j 0; omega⟩,
     ⟨B12 j 1, by have := B12_le_four j 1; omega⟩,
     ⟨B12 j 2, by have := B12_le_four j 2; omega⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply B12_injective
    have h0 : B12 i 0 = B12 j 0 := congrArg (fun p => p.1.val) hij
    have h1 : B12 i 1 = B12 j 1 := congrArg (fun p => p.2.1.val) hij
    have h2 : B12 i 2 = B12 j 2 := congrArg (fun p => p.2.2.val) hij
    have hi := B12_deg i; have hj := B12_deg j
    unfold totalDeg at hi hj
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · change B12 i 3 = B12 j 3; omega
  have hsub : Finset.univ.image f ⊆ S12 := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    have hd := B12_deg j; have h3 := B12_le_four j 3; have hpar := B12_odd j
    unfold totalDeg at hd; unfold yParity at hpar
    simp only [S12, Finset.mem_filter, Finset.mem_univ, true_and, f]
    omega
  have heq : Finset.univ.image f = S12 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, S12_card])
  intro a b c d hdeg hpar
  have hmem : (a, b, c) ∈ Finset.univ.image f := by
    rw [heq]
    simp only [S12, Finset.mem_filter, Finset.mem_univ, true_and]
    have hd4 : d.val ≤ 4 := by omega
    omega
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  have h0 : B12 j 0 = a.val := congrArg (fun p => p.1.val) hj
  have h1 : B12 j 1 = b.val := congrArg (fun p => p.2.1.val) hj
  have h2 : B12 j 2 = c.val := congrArg (fun p => p.2.2.val) hj
  have hdj := B12_deg j; unfold totalDeg at hdj
  exact ⟨j, h0, h1, h2, by omega⟩

private theorem weight_eq_one_iff (a : Exp) (n : ℕ) :
    Finsupp.weight bidegreeWeight a = (n, (1 : ZMod 2)) ↔
      totalDeg (fun i => a i) = n ∧ yParity (fun i => a i) = 1 := by
  rw [weight_exp, Prod.mk.injEq]
  apply and_congr Iff.rfl
  have hlt : yParity (fun i => a i) < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
    exact hv.trans (by decide : (1 : ZMod 2).val = 1)
  · intro h
    rw [h]
    rfl

private def mkBounded {n : ℕ} (t : Tuple) (hle : ∀ k, t k ≤ 4)
    (hd : totalDeg t = n) (hp : yParity t = 1) : Bounded n 1 := by
  have hw : Finsupp.weight bidegreeWeight (toExp t) = (n, 1) := by
    rw [weight_toExp, hd, hp]; rfl
  let h := exists_index (toExp t) hw
  refine ⟨h.choose, fun i => ?_⟩
  rw [h.choose_spec, toExp_apply]
  have := hle i
  omega

private theorem exp_mkBounded {n : ℕ} (t : Tuple) (hle : ∀ k, t k ≤ 4)
    (hd : totalDeg t = n) (hp : yParity t = 1) :
    exp (mkBounded t hle hd hp).val = toExp t :=
  (exists_index (toExp t) (by rw [weight_toExp, hd, hp]; rfl)).choose_spec

/-- Bijection between `Fin 32` (`B6`) and `Bounded 6 1`. -/
def upperIndex : Fin 32 ≃ Bounded 6 1 :=
  Equiv.ofBijective
    (fun i => mkBounded (B6 i) (B6_le_four i) (B6_deg i) (B6_odd i))
    ⟨fun i j hij => by
        apply B6_injective
        funext k
        have h := congrArg (fun e : Bounded 6 1 => exp e.val k) hij
        simpa only [exp_mkBounded, toExp_apply] using h,
      fun e => by
        have hw := (weight_eq_one_iff (exp e.val) 6).mp e.val.property
        have hb := e.property
        obtain ⟨i, h0, h1, h2, h3⟩ := B6_complete_fin
          ⟨exp e.val 0, hb 0⟩ ⟨exp e.val 1, hb 1⟩ ⟨exp e.val 2, hb 2⟩ ⟨exp e.val 3, hb 3⟩
          hw.1 hw.2
        refine ⟨i, Subtype.ext (exp_injective ?_)⟩
        rw [exp_mkBounded]
        ext k
        fin_cases k <;> simp [toExp_apply, h0, h1, h2, h3]⟩

/-- Bijection between `Fin 16` (`B12`) and `Bounded 12 1`. -/
def lowerIndex : Fin 16 ≃ Bounded 12 1 :=
  Equiv.ofBijective
    (fun j => mkBounded (B12 j) (B12_le_four j) (B12_deg j) (B12_odd j))
    ⟨fun i j hij => by
        apply B12_injective
        funext k
        have h := congrArg (fun e : Bounded 12 1 => exp e.val k) hij
        simpa only [exp_mkBounded, toExp_apply] using h,
      fun e => by
        have hw := (weight_eq_one_iff (exp e.val) 12).mp e.val.property
        have hb := e.property
        obtain ⟨j, h0, h1, h2, h3⟩ := B12_complete_fin
          ⟨exp e.val 0, hb 0⟩ ⟨exp e.val 1, hb 1⟩ ⟨exp e.val 2, hb 2⟩ ⟨exp e.val 3, hb 3⟩
          hw.1 hw.2
        refine ⟨j, Subtype.ext (exp_injective ?_)⟩
        rw [exp_mkBounded]
        ext k
        fin_cases k <;> simp [toExp_apply, h0, h1, h2, h3]⟩

@[simp] theorem exp_upperIndex (i : Fin 32) :
    exp (upperIndex i).val = toExp (B6 i) :=
  exp_mkBounded (B6 i) (B6_le_four i) (B6_deg i) (B6_odd i)

@[simp] theorem exp_lowerIndex (j : Fin 16) :
    exp (lowerIndex j).val = toExp (B12 j) :=
  exp_mkBounded (B12 j) (B12_le_four j) (B12_deg j) (B12_odd j)

end GradedEnumeration

section UniversalPoleFrame

theorem vectorRealize_apply {R : Type*} [CommRing R] (H : MvPolynomial (Fin 4) R) (v : Label → R) :
    vectorRealize H v = ∑ s : Label, v s • basisSymbol H s := rfl

/-- Linear map packaging `FptSymbols.symbol R H s`. -/
def symbolLin (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R) (s : ℕ) :
    MvPolynomial (Fin 4) R →ₗ[R] Symbols R H :=
  (relations R H).mkQ.comp (Finsupp.lsingle s)

@[simp] theorem symbolLin_apply (R : Type*) [CommRing R] (H : MvPolynomial (Fin 4) R)
    (s : ℕ) (P : MvPolynomial (Fin 4) R) :
    symbolLin R H s P = symbol R H s P := rfl

variable {R : Type*} [CommRing R] (φ : ParamPoly →+* R)

abbrev equation : MvPolynomial (Fin 4) R :=
  MvPolynomial.map φ (universalH ℂ)

def boundedPoles (s n : ℕ) : Submodule R (Symbols R (equation φ)) :=
  Submodule.span R (Set.range fun e : Bounded n 1 =>
    symbol R (equation φ) s (monomial (exp e.val) 1))

def homogeneousPoles (s n : ℕ) : Submodule R (Symbols R (equation φ)) :=
  (weightedHomogeneousSubmodule R bidegreeWeight (n, (1 : ZMod 2))).map
    (symbolLin R (equation φ) s)

private theorem bidegreeWeight_fst (i : Fin 4) : (bidegreeWeight i).1 = 1 := by
  fin_cases i <;> decide

private theorem bidegreeWeight_snd_self (i : Fin 4) :
    (bidegreeWeight i).2 + (bidegreeWeight i).2 = 0 := by
  fin_cases i <;> decide

private theorem derivative_multiplier {n : ℕ} {j : Index (n + 6) 1} (h : ¬ Standard j) (c : R) :
    HG (pderiv (pivot h) (monomial (exp j - Finsupp.single (pivot h) 5) c)) n 1 := by
  let i := pivot h
  let a := exp j - Finsupp.single i 5
  have hw : Finsupp.weight bidegreeWeight a + (5, (bidegreeWeight i).2) = (n + 6, (1 : ZMod 2)) := by
    rw [← weight_single_five, ← map_add, tsub_add_cancel_of_le (pivot_le h)]
    exact j.property
  refine hg_pderiv (isWeightedHomogeneous_monomial bidegreeWeight a c rfl) ?_ ?_
  · have hn := congrArg Prod.fst hw
    have hi : (bidegreeWeight i).1 = 1 := bidegreeWeight_fst i
    change (Finsupp.weight bidegreeWeight a).1 + 5 = n + 6 at hn
    change n + (bidegreeWeight i).1 = (Finsupp.weight bidegreeWeight a).1
    omega
  · have hc := congrArg Prod.snd hw
    change (Finsupp.weight bidegreeWeight a).2 + (bidegreeWeight i).2 = 1 at hc
    change (1 : ZMod 2) + (bidegreeWeight i).2 = (Finsupp.weight bidegreeWeight a).2
    have h2 : (bidegreeWeight i).2 + (bidegreeWeight i).2 = 0 := bidegreeWeight_snd_self i
    calc
      (1 : ZMod 2) + (bidegreeWeight i).2 =
          ((Finsupp.weight bidegreeWeight a).2 + (bidegreeWeight i).2) + (bidegreeWeight i).2 := by
        rw [hc]
      _ = (Finsupp.weight bidegreeWeight a).2 + ((bidegreeWeight i).2 + (bidegreeWeight i).2) :=
        add_assoc _ _ _
      _ = (Finsupp.weight bidegreeWeight a).2 := by rw [h2, add_zero]

theorem lower_pole (s n : ℕ) (hd : IsUnit (φ (frameDet (n + 6) 1))) :
    homogeneousPoles φ (s + 1) (n + 6) ≤
      boundedPoles φ (s + 1) (n + 6) ⊔ homogeneousPoles φ s n := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨c, hc⟩ := exists_column_expansion φ hd P hP
  rw [← hc, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  by_cases h : Standard j
  · apply Submodule.mem_sup_left
    apply Submodule.subset_span
    refine ⟨⟨j, h⟩, ?_⟩
    simp [column, h]
  · apply Submodule.mem_sup_right
    let i := pivot h
    let a := exp j - Finsupp.single i 5
    let u : R := φ (C (6 : ℂ)⁻¹)
    let G := monomial a u
    refine ⟨pderiv i G, derivative_multiplier h u, ?_⟩
    have he : MvPolynomial.map φ (column j) = G * pderiv i (equation φ) := by
      simp only [column, dif_neg h, map_mul, map_monomial, ← pderiv_map]
      rfl
    rw [symbolLin_apply, symbolLin_apply, he]
    exact (FptSymbols.divergence R (equation φ) s i G).symm

private theorem empty_degree_zero (e : Index 0 1) : False := by
  have hw := (weight_eq_one_iff (exp e) 0).mp e.property
  have hd := hw.1
  have hp := hw.2
  unfold totalDeg at hd
  unfold yParity at hp
  dsimp only at hd hp
  omega

private theorem empty_standard_top (j : Bounded 18 1) : False := by
  have hw := (weight_eq_one_iff (exp j.val) 18).mp j.val.property
  have h0 := j.property 0
  have h1 := j.property 1
  have h2 := j.property 2
  have h3 := j.property 3
  have hd := hw.1
  unfold totalDeg at hd
  dsimp only at hd
  omega

private theorem no_degree_zero (s : ℕ) : homogeneousPoles φ s 0 ≤ ⊥ := by
  rintro _ ⟨P, hP, rfl⟩
  have hP' : P = 0 := by
    ext a
    rw [MvPolynomial.coeff_zero]
    by_contra h
    exact empty_degree_zero (exists_index a (hP h)).choose
  simp [hP', symbol_zero]

private theorem no_standard_top (s : ℕ) : boundedPoles φ s 18 ≤ ⊥ :=
  Submodule.span_le.mpr fun _ ⟨j, _⟩ => (empty_standard_top j).elim

def frame : Submodule R (Symbols R (equation φ)) :=
  boundedPoles φ 1 6 ⊔ boundedPoles φ 2 12

theorem reductions
    (h6 : IsUnit (φ (frameDet 6 1))) (h12 : IsUnit (φ (frameDet 12 1)))
    (h18 : IsUnit (φ (frameDet 18 1))) :
    homogeneousPoles φ 1 6 ≤ frame φ ∧
      homogeneousPoles φ 2 12 ≤ frame φ ∧
      homogeneousPoles φ 3 18 ≤ frame φ := by
  have h₁ : homogeneousPoles φ 1 6 ≤ frame φ :=
    (lower_pole φ 0 0 h6).trans (sup_le le_sup_left ((no_degree_zero φ 0).trans bot_le))
  have h₂ : homogeneousPoles φ 2 12 ≤ frame φ :=
    (lower_pole φ 1 6 h12).trans (sup_le le_sup_right h₁)
  exact ⟨h₁, h₂,
    (lower_pole φ 2 12 h18).trans (sup_le ((no_standard_top φ 3).trans bot_le) h₂)⟩

theorem frame_eq_range : frame φ = LinearMap.range (vectorRealize (equation φ)) := by
  classical
  have hrange : LinearMap.range (vectorRealize (equation φ)) =
      Submodule.span R (Set.range (basisSymbol (equation φ))) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [vectorRealize_apply]
      exact Submodule.sum_mem (Submodule.span R (Set.range (basisSymbol (equation φ)))) fun l _ =>
        Submodule.smul_mem _ (v l) (Submodule.subset_span (Set.mem_range_self l))
    · apply Submodule.span_le.mpr
      rintro _ ⟨l, rfl⟩
      refine ⟨Pi.single (M := fun _ => R) l (1 : R), ?_⟩
      simp [vectorRealize_apply, Pi.single_apply, eq_comm]
  rw [hrange]
  apply le_antisymm
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨e, rfl⟩
      obtain ⟨i, rfl⟩ := upperIndex.surjective e
      dsimp only
      have : symbol R (equation φ) 1 (monomial (exp (upperIndex i).val) 1) =
          basisSymbol (equation φ) (.inl i) := by
        rw [exp_upperIndex]; rfl
      rw [this]
      exact Submodule.subset_span ⟨.inl i, rfl⟩
    · rintro _ ⟨e, rfl⟩
      obtain ⟨j, rfl⟩ := lowerIndex.surjective e
      dsimp only
      have : symbol R (equation φ) 2 (monomial (exp (lowerIndex j).val) 1) =
          basisSymbol (equation φ) (.inr j) := by
        rw [exp_lowerIndex]; rfl
      rw [this]
      exact Submodule.subset_span ⟨.inr j, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    cases l with
    | inl i =>
      apply Submodule.mem_sup_left
      apply Submodule.subset_span
      refine ⟨upperIndex i, ?_⟩
      dsimp only
      rw [exp_upperIndex]; rfl
    | inr j =>
      apply Submodule.mem_sup_right
      apply Submodule.subset_span
      refine ⟨lowerIndex j, ?_⟩
      dsimp only
      rw [exp_lowerIndex]; rfl

theorem coefficient_velocity_homogeneous [Algebra ℤ R] (D : Derivation ℤ R R) :
    HG (coefficientDerivation D (equation φ)) 6 0 := by
  have h : coefficientDerivation D (equation φ) =
      ∑ e : Fin 44, monomial (toExp (E44 e)) (D (φ (X e))) := by
    have heq : equation φ = ∑ e : Fin 44, monomial (toExp (E44 e)) (φ (X e)) := by
      simp only [equation, universalH, map_sum, map_monomial]
    rw [heq, map_sum]
    exact Finset.sum_congr rfl fun e _ => coefficientDerivation_monomial D _ _
  rw [h]
  apply (weightedHomogeneousSubmodule R bidegreeWeight (6, 0)).sum_mem
  intro e _
  have hw : Finsupp.weight bidegreeWeight (toExp (E44 e)) = (6, 0) := by
    rw [weight_toExp, E44_deg e, E44_even e]; rfl
  exact isWeightedHomogeneous_monomial bidegreeWeight (toExp (E44 e)) _ hw

private theorem connection_basisSymbol_mem_range [Algebra ℤ R]
    (h6 : IsUnit (φ (frameDet 6 1))) (h12 : IsUnit (φ (frameDet 12 1)))
    (h18 : IsUnit (φ (frameDet 18 1))) (D : Derivation ℤ R R) (j : Label) :
    connection D (equation φ) (basisSymbol (equation φ) j) ∈
      LinearMap.range (vectorRealize (equation φ)) := by
  have hred := reductions φ h6 h12 h18
  have hvel := coefficient_velocity_homogeneous φ D
  rw [← frame_eq_range]
  rcases j with i | i
  · have hconn : connection D (equation φ) (basisSymbol (equation φ) (.inl i)) =
        -symbol R (equation φ) 2
          (mon R (B6 i) * coefficientDerivation D (equation φ)) := by
      rw [basisSymbol, labelPole, labelTuple, connection_symbol, mon,
        coefficientDerivation_monomial, Derivation.map_one_eq_zero,
        map_zero, symbol_zero, zero_sub]
    rw [hconn]
    apply Submodule.neg_mem
    apply hred.2.1
    refine ⟨mon R (B6 i) * coefficientDerivation D (equation φ), ?_, rfl⟩
    have hmi : HG (mon R (B6 i)) 6 1 := by
      unfold mon
      exact isWeightedHomogeneous_monomial bidegreeWeight _ _
        (by rw [weight_toExp, B6_deg i, B6_odd i]; rfl)
    have hmul := hmi.mul hvel
    have hdeg : ((6, (1 : ZMod 2)) : ℕ × ZMod 2) + (6, 0) = (12, 1) := by
      rw [Prod.mk_add_mk, add_zero]
    rwa [hdeg] at hmul
  · have hconn : connection D (equation φ) (basisSymbol (equation φ) (.inr i)) =
        -symbol R (equation φ) 3
          (mon R (B12 i) * coefficientDerivation D (equation φ)) := by
      rw [basisSymbol, labelPole, labelTuple, connection_symbol, mon,
        coefficientDerivation_monomial, Derivation.map_one_eq_zero,
        map_zero, symbol_zero, zero_sub]
    rw [hconn]
    apply Submodule.neg_mem
    apply hred.2.2
    refine ⟨mon R (B12 i) * coefficientDerivation D (equation φ), ?_, rfl⟩
    have hmi : HG (mon R (B12 i)) 12 1 := by
      unfold mon
      exact isWeightedHomogeneous_monomial bidegreeWeight _ _
        (by rw [weight_toExp, B12_deg i, B12_odd i]; rfl)
    have hmul := hmi.mul hvel
    have hdeg : ((12, (1 : ZMod 2)) : ℕ × ZMod 2) + (6, 0) = (18, 1) := by
      rw [Prod.mk_add_mk, add_zero]
    rwa [hdeg] at hmul

/-- Griffiths–Dwork pole reduction produces a regular connection matrix `B` over any ring `R`
where the three Jacobian frame determinants are units. -/
theorem exists_vector_connection [Algebra ℤ R]
    (h6 : IsUnit (φ (frameDet 6 1))) (h12 : IsUnit (φ (frameDet 12 1)))
    (h18 : IsUnit (φ (frameDet 18 1))) (D : Derivation ℤ R R) :
    ∃ B : Matrix Label Label R, ∀ v : Label → R,
      vectorRealize (equation φ) (fun i => D (v i) + B.mulVec v i) =
        connection D (equation φ) (vectorRealize (equation φ) v) := by
  classical
  have hcol := connection_basisSymbol_mem_range φ h6 h12 h18 D
  choose A hA using hcol
  let B : Matrix Label Label R := fun i j => A j i
  have hB : ∀ v : Label → R, vectorRealize (equation φ) (B.mulVec v) =
      ∑ j, v j • connection D (equation φ) (basisSymbol (equation φ) j) := by
    intro v
    rw [vectorRealize_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hA j, vectorRealize_apply]
    simp only [B, Finset.smul_sum, smul_smul, mul_comm]
  refine ⟨B, fun v => ?_⟩
  have hadd : (fun i => D (v i) + B.mulVec v i) = (fun i => D (v i)) + B.mulVec v := rfl
  rw [hadd, map_add, hB, vectorRealize_apply, vectorRealize_apply]
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [connection_smul, add_comm]

end UniversalPoleFrame

section DifferentialCoefficientIdeals

theorem polynomial_diff_ideal_eq_top {k σ : Type*} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ]
    (I : Ideal (MvPolynomial σ k)) (hI : I ≠ ⊥)
    (stable : ∀ i p, p ∈ I → pderiv i p ∈ I) : I = ⊤ := by
  classical
  by_contra htop
  have hz : ∀ p : MvPolynomial σ k, p ∈ I → p = 0 := by
    intro p
    induction hn : p.totalDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      intro hp
      have hconst : p = C (p.coeff 0) := by
        by_cases hn0 : n = 0
        · exact totalDegree_eq_zero_iff_eq_C.mp (hn.trans hn0)
        · apply ResidueCoordinateIndependence.constant_of_partials_zero
          intro i
          apply ih (pderiv i p).totalDegree
          · rw [← hn]
            exact ResidueCoordinateIndependence.pderiv_degree_lt p i (by omega)
          · rfl
          · exact stable i p hp
      have hc : p.coeff 0 = 0 := by
        by_contra hc
        apply htop
        apply (Ideal.eq_top_iff_one I).mpr
        have hcp : C (p.coeff 0) ∈ I := hconst ▸ hp
        have hunit := I.mul_mem_left (C ((p.coeff 0)⁻¹)) hcp
        simpa only [← map_mul, inv_mul_cancel₀ hc, map_one] using hunit
      rw [hconst, hc, map_zero]
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact hp0 (hz p hp)

theorem localization_diff_ideal_eq_top {k σ : Type*} [Field k] [CharZero k]
    [Fintype σ] [DecidableEq σ]
    (M : Submonoid (MvPolynomial σ k)) (S : Type*) [CommRing S] [Algebra ℤ S]
    [Algebra (MvPolynomial σ k) S] [IsLocalization M S]
    (D : σ → Derivation ℤ S S)
    (compatible : ∀ i p, D i (algebraMap (MvPolynomial σ k) S p) =
      algebraMap (MvPolynomial σ k) S (pderiv i p))
    (I : Ideal S) (hI : I ≠ ⊥)
    (stable : ∀ i x, x ∈ I → D i x ∈ I) : I = ⊤ := by
  let J := I.comap (algebraMap (MvPolynomial σ k) S)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  have hp : p ∈ J := by
    change algebraMap (MvPolynomial σ k) S p ∈ I
    rw [← IsLocalization.mk'_spec S p s]
    exact I.mul_mem_right _ hz
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    exact hz0 (IsLocalization.mk'_zero s)
  have hJ : J ≠ ⊥ := by
    intro h
    exact hp0 (by simpa only [h, Submodule.mem_bot] using hp)
  have htop : J = ⊤ := polynomial_diff_ideal_eq_top J hJ (fun i q hq => by
    change algebraMap (MvPolynomial σ k) S (pderiv i q) ∈ I
    rw [← compatible]
    exact stable i _ hq)
  exact Ideal.comap_eq_top_iff.mp htop

def coordinateIdeal {R ι : Type*} [CommRing R] (N : Submodule R (ι → R)) : Ideal R :=
  Ideal.span (Set.range fun x : N × ι => x.1.val x.2)

theorem coordinate_mem {R ι : Type*} [CommRing R] (N : Submodule R (ι → R))
    {v : ι → R} (hv : v ∈ N) (j : ι) : v j ∈ coordinateIdeal N :=
  Ideal.subset_span ⟨(⟨v, hv⟩, j), rfl⟩

theorem coordinateIdeal_stable {R ι : Type*} [CommRing R] [Algebra ℤ R] [Fintype ι]
    (D : Derivation ℤ R R) (B : Matrix ι ι R) (N : Submodule R (ι → R))
    (stable : ∀ v ∈ N, (fun j => D (v j) + B.mulVec v j) ∈ N)
    (x : R) (hx : x ∈ coordinateIdeal N) : D x ∈ coordinateIdeal N := by
  classical
  have hgen (v : ι → R) (hv : v ∈ N) (j : ι) : D (v j) ∈ coordinateIdeal N := by
    have hB : B.mulVec v j ∈ coordinateIdeal N := by
      change (∑ l, B j l * v l) ∈ coordinateIdeal N
      exact (coordinateIdeal N).sum_mem fun l _ =>
        (coordinateIdeal N).mul_mem_left _ (coordinate_mem N hv l)
    have hw := coordinate_mem N (stable v hv) j
    simpa only [add_sub_cancel_right] using (coordinateIdeal N).sub_mem hw hB
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨v, j⟩, rfl⟩ := hy
    exact hgen v.val v.property j
  | zero => simpa only [map_zero] using (coordinateIdeal N).zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (coordinateIdeal N).add_mem hx hy
  | smul a x hx h =>
    change D (a * x) ∈ coordinateIdeal N
    rw [D.leibniz]
    exact (coordinateIdeal N).add_mem
      ((coordinateIdeal N).smul_mem a h)
      ((coordinateIdeal N).mul_mem_right (D a) hx)

theorem eq_bot_of_specializes_zero {R ι σ : Type*} [CommRing R] [Algebra ℤ R] [Fintype ι]
    (D : σ → Derivation ℤ R R)
    (simple : ∀ I : Ideal R, I ≠ ⊥ → (∀ i x, x ∈ I → D i x ∈ I) → I = ⊤)
    (B : σ → Matrix ι ι R) (N : Submodule R (ι → R))
    (stable : ∀ i v, v ∈ N → (fun j => D i (v j) + (B i).mulVec v j) ∈ N)
    {L : Type*} [CommRing L] [Nontrivial L] (ρ : R →+* L)
    (vanishes : ∀ v ∈ N, ∀ j, ρ (v j) = 0) : N = ⊥ := by
  have hker : coordinateIdeal N ≤ RingHom.ker ρ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨v, j⟩, rfl⟩
    exact vanishes v.val v.property j
  have hzero : coordinateIdeal N = ⊥ := by
    by_contra hn
    have htop := simple (coordinateIdeal N) hn
      (fun i x hx => coordinateIdeal_stable (D i) (B i) N (stable i) x hx)
    have h1 : (1 : R) ∈ coordinateIdeal N := by rw [htop]; trivial
    have hbad : ρ 1 = 0 := hker h1
    exact one_ne_zero (by simpa only [map_one] using hbad)
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  funext j
  change v j = 0
  simpa only [hzero, Submodule.mem_bot] using coordinate_mem N hv j

theorem vectorRealize_injective_of_specialized_independent
    {R : Type*} [CommRing R] [Algebra ℤ R] (φ : ParamPoly →+* R)
    (h6 : IsUnit (φ (frameDet 6 1))) (h12 : IsUnit (φ (frameDet 12 1)))
    (h18 : IsUnit (φ (frameDet 18 1)))
    {σ : Type*} (D : σ → Derivation ℤ R R)
    (simple : ∀ I : Ideal R, I ≠ ⊥ → (∀ i x, x ∈ I → D i x ∈ I) → I = ⊤)
    {L : Type*} [CommRing L] [Nontrivial L] (ρ : R →+* L)
    (independent : LinearIndependent L
      (fun i => specialize ρ (equation φ) (basisSymbol (equation φ) i))) :
    Function.Injective (vectorRealize (equation φ)) := by
  classical
  choose B hB using fun i => exists_vector_connection φ h6 h12 h18 (D i)
  apply LinearMap.ker_eq_bot.mp
  exact eq_bot_of_specializes_zero D simple B (LinearMap.ker (vectorRealize (equation φ)))
    (fun i v hv => by
      change vectorRealize (equation φ) (fun j => D i (v j) + (B i).mulVec v j) = 0
      rw [hB]
      change vectorRealize (equation φ) v = 0 at hv
      rw [hv, map_zero])
    ρ
    (fun v hv j => by
      change vectorRealize (equation φ) v = 0 at hv
      have h := congrArg (specialize ρ (equation φ)) hv
      rw [vectorRealize_apply, map_sum, map_zero] at h
      have h' : ∑ i, ρ (v i) • specialize ρ (equation φ) (basisSymbol (equation φ) i) = 0 := by
        simpa only [map_smulₛₗ] using h
      exact (Fintype.linearIndependent_iff.mp independent) (fun i => ρ (v i)) h' j)

end DifferentialCoefficientIdeals

section FermatCoefficientOpen

/-- The product of the three Jacobian-frame determinants in degrees 6, 12, 18. -/
def denominator : ParamPoly := frameDet 6 1 * frameDet 12 1 * frameDet 18 1

@[simp] theorem fermat_denominator : fermatEvalParam denominator = 1 := by
  simp only [denominator, map_mul, fermat_frameDet, one_mul]

theorem denominator_ne_zero : denominator ≠ 0 := by
  intro h
  have hf := fermat_denominator
  rw [h, map_zero] at hf
  exact zero_ne_one hf

/-- The Zariski open of parameter space where all three Jacobian frames are invertible. -/
abbrev OpenCoefficients := Localization.Away denominator

abbrev toOpen : ParamPoly →+* OpenCoefficients :=
  algebraMap ParamPoly OpenCoefficients

abbrev openH : MvPolynomial (Fin 4) OpenCoefficients := equation toOpen

theorem open_frame_units :
    IsUnit (toOpen (frameDet 6 1)) ∧
      IsUnit (toOpen (frameDet 12 1)) ∧
      IsUnit (toOpen (frameDet 18 1)) := by
  have h : IsUnit (toOpen denominator) :=
    IsLocalization.Away.algebraMap_isUnit denominator
  simp only [denominator, map_mul, IsUnit.mul_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Coordinate partial `∂_e` on `OpenCoefficients = Localization.Away denominator`. -/
def openPartial (e : Fin 44) : Derivation ℤ OpenCoefficients OpenCoefficients :=
  localizedDerivation (Submonoid.powers denominator) (pderivInt e)

@[simp] theorem openPartial_toOpen (e : Fin 44) (p : ParamPoly) :
    openPartial e (toOpen p) = toOpen (pderiv e p) := by
  unfold openPartial
  rw [localizedDerivation_algebraMap, pderivInt_apply]

/-- The Fermat point extended across `OpenCoefficients`. -/
def fermatEvaluation : OpenCoefficients →+* ℂ :=
  IsLocalization.Away.lift denominator
    (show IsUnit (fermatEvalParam denominator) by rw [fermat_denominator]; exact isUnit_one)

@[simp] theorem fermatEvaluation_toOpen (p : ParamPoly) :
    fermatEvaluation (toOpen p) = fermatEvalParam p :=
  IsLocalization.Away.lift_eq denominator _ p

theorem fermatEvaluation_comp : fermatEvaluation.comp toOpen = fermatEvalParam :=
  RingHom.ext fermatEvaluation_toOpen

theorem openH_atFermat : MvPolynomial.map fermatEvaluation openH = fermatH ℂ := by
  rw [openH, equation, MvPolynomial.map_map, fermatEvaluation_comp]
  exact map_universalH_fermatEvalParam

theorem differential_ideal_eq_top (I : Ideal OpenCoefficients) (hI : I ≠ ⊥)
    (stable : ∀ e x, x ∈ I → openPartial e x ∈ I) : I = ⊤ :=
  localization_diff_ideal_eq_top (Submonoid.powers denominator) OpenCoefficients
    openPartial openPartial_toOpen I hI stable

private theorem fermat_specialized_linearIndependent :
    LinearIndependent ℂ
      (fun i => specialize fermatEvaluation openH (basisSymbol openH i)) := by
  have : NeZero (6 : ℂ) := ⟨by norm_num⟩
  let heq : Symbols ℂ (MvPolynomial.map fermatEvaluation openH) ≃ₗ[ℂ] Symbols ℂ (fermatH ℂ) :=
    Submodule.quotEquivOfEq (relations ℂ _) (relations ℂ _) (congrArg (relations ℂ) openH_atFermat)
  have hbase : ∀ l : Label,
      heq (specialize fermatEvaluation openH (basisSymbol openH l)) =
        basisSymbol (fermatH ℂ) l := by
    intro l
    rw [basisSymbol, specialize_symbol, mon_map]
    exact Submodule.quotEquivOfEq_mk (relations ℂ _) (relations ℂ _)
      (congrArg (relations ℂ) openH_atFermat) (Finsupp.single (labelPole l) (mon ℂ (labelTuple l)))
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h0 := congrArg heq hc
  simp only [map_sum, map_smul, hbase, map_zero] at h0
  exact Fintype.linearIndependent_iff.mp
    (FptFermatPcurv.fermat_basisSymbol_linearIndependent ℂ) c h0 l

/-- Linear independence of the 48 basis symbols on `OpenCoefficients`. -/
theorem open_vectorRealize_injective : Function.Injective (vectorRealize openH) :=
  vectorRealize_injective_of_specialized_independent toOpen
    open_frame_units.1 open_frame_units.2.1 open_frame_units.2.2
    openPartial differential_ideal_eq_top fermatEvaluation fermat_specialized_linearIndependent

theorem open_basisSymbol_linearIndependent :
    LinearIndependent OpenCoefficients (basisSymbol openH) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h0 : vectorRealize openH c = 0 := by simpa only [vectorRealize_apply] using hc
  exact congrFun (open_vectorRealize_injective (h0.trans (map_zero _).symm)) l

theorem denominators_regular :
    Submonoid.powers denominator ≤ nonZeroDivisors ParamPoly :=
  Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr denominator_ne_zero)

theorem toOpen_injective : Function.Injective toOpen :=
  IsLocalization.injective OpenCoefficients denominators_regular

/-- Embedding of `OpenCoefficients` into `GenericField = FractionRing ParamPoly`. -/
def toGeneric : OpenCoefficients →ₐ[ParamPoly] GenericField :=
  Localization.mapToFractionRing GenericField (Submonoid.powers denominator)
    OpenCoefficients denominators_regular

@[simp] theorem toGeneric_toOpen (p : ParamPoly) :
    toGeneric (toOpen p) = algebraMap ParamPoly GenericField p :=
  toGeneric.commutes p

theorem toGeneric_injective : Function.Injective toGeneric := by
  change Function.Injective
    (IsLocalization.lift (S := OpenCoefficients)
      (Localization.map_isUnit_of_le GenericField (Submonoid.powers denominator) denominators_regular))
  apply (IsLocalization.lift_injective_iff _).mpr
  intro a b
  exact ⟨fun h => congrArg (algebraMap ParamPoly GenericField)
      (IsLocalization.injective OpenCoefficients denominators_regular h),
    fun h => congrArg toOpen (IsFractionRing.injective ParamPoly GenericField h)⟩

theorem toGeneric_comp :
    toGeneric.toRingHom.comp toOpen = algebraMap ParamPoly GenericField :=
  RingHom.ext toGeneric_toOpen

theorem openH_toGeneric : MvPolynomial.map toGeneric.toRingHom openH = genericH := by
  rw [openH, equation, MvPolynomial.map_map, toGeneric_comp, genericH]

theorem partial_toGeneric (e : Fin 44) (a : OpenCoefficients) :
    genericPartial e (toGeneric a) = toGeneric (openPartial e a) := by
  apply derivation_commutes_of_algebraMap (Submonoid.powers denominator)
    (openPartial e) (genericPartial e) toGeneric.toRingHom
  intro p
  change genericPartial e (toGeneric (toOpen p)) = toGeneric (openPartial e (toOpen p))
  rw [toGeneric_toOpen, genericPartial_algebraMap, openPartial_toOpen, toGeneric_toOpen]

private theorem poly_basisSymbol_linearIndependent :
    LinearIndependent ParamPoly (basisSymbol (universalH ℂ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h1 := congrArg (specialize toOpen (universalH ℂ)) hc
  simp only [map_sum, map_smulₛₗ, map_zero] at h1
  have hspec : ∀ j : Label,
      specialize toOpen (universalH ℂ) (basisSymbol (universalH ℂ) j) = basisSymbol openH j := by
    intro j
    rw [basisSymbol, specialize_symbol, mon_map]; rfl
  simp only [hspec] at h1
  have h0 := Fintype.linearIndependent_iff.mp open_basisSymbol_linearIndependent
    (fun j => toOpen (c j)) h1 l
  exact toOpen_injective (h0.trans (map_zero toOpen).symm)

/-- The 48 basis symbols are linearly independent over `GenericField`. -/
theorem generic_basisSymbol_linearIndependent :
    LinearIndependent GenericField (basisSymbol genericH) := by
  classical
  have hi := linearIndependent_localization GenericField (nonZeroDivisors ParamPoly)
    (universalH ℂ) poly_basisSymbol_linearIndependent
  have hspec : ∀ j : Label,
      specialize (algebraMap ParamPoly GenericField) (universalH ℂ)
        (basisSymbol (universalH ℂ) j) =
      basisSymbol (MvPolynomial.map (algebraMap ParamPoly GenericField) (universalH ℂ)) j := by
    intro j
    rw [basisSymbol, specialize_symbol, mon_map]; rfl
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hc' : ∑ i, c i • specialize (algebraMap ParamPoly GenericField) (universalH ℂ)
      (basisSymbol (universalH ℂ) i) = 0 := by
    unfold genericH at hc
    simpa only [hspec] using hc
  exact Fintype.linearIndependent_iff.mp hi c hc' l

theorem generic_vectorRealize_injective : Function.Injective (vectorRealize genericH) := by
  classical
  intro v w h
  funext l
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp generic_basisSymbol_linearIndependent (v - w) _ l
  change vectorRealize genericH (v - w) = 0
  rw [map_sub, h, sub_self]

theorem generic_frame_units :
    IsUnit (algebraMap ParamPoly GenericField (frameDet 6 1)) ∧
      IsUnit (algebraMap ParamPoly GenericField (frameDet 12 1)) ∧
      IsUnit (algebraMap ParamPoly GenericField (frameDet 18 1)) := by
  rw [← toGeneric_comp]
  exact ⟨open_frame_units.1.map toGeneric.toRingHom,
    open_frame_units.2.1.map toGeneric.toRingHom,
    open_frame_units.2.2.map toGeneric.toRingHom⟩

private def openToGenericEquiv :
    Symbols GenericField (MvPolynomial.map toGeneric.toRingHom openH) ≃ₗ[GenericField]
      Symbols GenericField genericH :=
  Submodule.quotEquivOfEq _ _ (congrArg (relations GenericField) openH_toGeneric)

def toGenericSymbols : Symbols OpenCoefficients openH →ₛₗ[toGeneric.toRingHom]
    Symbols GenericField genericH :=
  openToGenericEquiv.toLinearMap.comp (specialize toGeneric.toRingHom openH)

@[simp] theorem toGenericSymbols_symbol (n : ℕ) (P : MvPolynomial (Fin 4) OpenCoefficients) :
    toGenericSymbols (symbol OpenCoefficients openH n P) =
      symbol GenericField genericH n (MvPolynomial.map toGeneric.toRingHom P) := by
  change openToGenericEquiv (specialize toGeneric.toRingHom openH (symbol OpenCoefficients openH n P)) = _
  rw [specialize_symbol]; rfl

@[simp] theorem toGenericSymbols_basisSymbol (l : Label) :
    toGenericSymbols (basisSymbol openH l) = basisSymbol genericH l := by
  rcases l with i | j <;>
    simp only [basisSymbol, mon, toGenericSymbols_symbol, map_monomial, map_one]

@[simp] theorem toGenericSymbols_vectorRealize (v : Label → OpenCoefficients) :
    toGenericSymbols (vectorRealize openH v) =
      vectorRealize genericH (fun i => toGeneric (v i)) := by
  simp only [vectorRealize_apply, map_sum, map_smulₛₗ, toGenericSymbols_basisSymbol]
  rfl

private theorem coefficientDerivation_toGeneric (e : Fin 44)
    (P : MvPolynomial (Fin 4) OpenCoefficients) :
    coefficientDerivation (genericPartial e) (MvPolynomial.map toGeneric.toRingHom P) =
      MvPolynomial.map toGeneric.toRingHom (coefficientDerivation (openPartial e) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [map_monomial, coefficientDerivation_monomial]
    change monomial m (genericPartial e (toGeneric c)) = monomial m (toGeneric (openPartial e c))
    rw [partial_toGeneric]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem toGenericSymbols_connection (e : Fin 44) (x : Symbols OpenCoefficients openH) :
    toGenericSymbols (connection (openPartial e) openH x) =
      connection (genericPartial e) genericH (toGenericSymbols x) := by
  refine Submodule.Quotient.induction_on _ x fun P => ?_
  induction P using Finsupp.induction_linear with
  | zero =>
    change toGenericSymbols (connection (openPartial e) openH 0) =
      connection (genericPartial e) genericH (toGenericSymbols 0)
    rw [map_zero, map_zero, map_zero]
  | add P Q hP hQ =>
    change toGenericSymbols (connection (openPartial e) openH
        (Submodule.Quotient.mk P + Submodule.Quotient.mk Q)) =
      connection (genericPartial e) genericH
        (toGenericSymbols (Submodule.Quotient.mk P + Submodule.Quotient.mk Q))
    simp only [map_add, hP, hQ]
  | single n P =>
    change toGenericSymbols (connection (openPartial e) openH (symbol OpenCoefficients openH n P)) =
      connection (genericPartial e) genericH
        (toGenericSymbols (symbol OpenCoefficients openH n P))
    have hH : coefficientDerivation (genericPartial e) genericH =
        MvPolynomial.map toGeneric.toRingHom (coefficientDerivation (openPartial e) openH) := by
      rw [← openH_toGeneric, coefficientDerivation_toGeneric]
    simp only [connection_symbol, map_sub, toGenericSymbols_symbol, map_mul,
      coefficientDerivation_toGeneric, hH]

private theorem regularConnection_exists (e : Fin 44) :
    ∃ B : Matrix Label Label OpenCoefficients, ∀ v : Label → OpenCoefficients,
      vectorRealize openH (fun i => openPartial e (v i) + B.mulVec v i) =
        connection (openPartial e) openH (vectorRealize openH v) :=
  exists_vector_connection toOpen
    open_frame_units.1 open_frame_units.2.1 open_frame_units.2.2 (openPartial e)

/-- The 44 regular Gauss–Manin connection matrices on `OpenCoefficients`. -/
def regularConnection (e : Fin 44) : Matrix Label Label OpenCoefficients :=
  (regularConnection_exists e).choose

theorem regularConnection_spec (e : Fin 44) (v : Label → OpenCoefficients) :
    vectorRealize openH
      (fun i => openPartial e (v i) + (regularConnection e).mulVec v i) =
      connection (openPartial e) openH (vectorRealize openH v) :=
  (regularConnection_exists e).choose_spec v

theorem generic_connection_eq_map (e : Fin 44)
    (B : Matrix Label Label GenericField)
    (hB : ∀ v : Label → GenericField,
      vectorRealize genericH (fun i => genericPartial e (v i) + B.mulVec v i) =
        connection (genericPartial e) genericH (vectorRealize genericH v)) :
    B = (regularConnection e).map toGeneric := by
  classical
  have hmul (v : Label → OpenCoefficients) (i : Label) :
      B.mulVec (fun j => toGeneric (v j)) i = toGeneric ((regularConnection e).mulVec v i) := by
    have ho := congrArg toGenericSymbols (regularConnection_spec e v)
    rw [toGenericSymbols_vectorRealize, toGenericSymbols_connection,
      toGenericSymbols_vectorRealize] at ho
    have hv := generic_vectorRealize_injective ((hB (fun j => toGeneric (v j))).trans ho.symm)
    have hi := congrFun hv i
    rw [map_add, ← partial_toGeneric] at hi
    exact add_left_cancel hi
  ext i j
  have hw : (fun k => toGeneric (Pi.single (M := fun _ => OpenCoefficients) j (1 : OpenCoefficients) k)) =
      Pi.single (M := fun _ => GenericField) j (1 : GenericField) := by
    funext k
    by_cases h : k = j <;> simp [h]
  have hi := hmul (Pi.single (M := fun _ => OpenCoefficients) j 1) i
  rw [hw, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hi
  exact hi

/-- The mapped regular connection matrix realizes `connection (genericPartial e) genericH`
on every vector over `GenericField`. -/
theorem mapped_regularConnection_spec (e : Fin 44) (v : Label → GenericField) :
    vectorRealize genericH
      (fun i => genericPartial e (v i) + ((regularConnection e).map toGeneric).mulVec v i) =
      connection (genericPartial e) genericH (vectorRealize genericH v) := by
  obtain ⟨B, hB⟩ := exists_vector_connection (algebraMap ParamPoly GenericField)
    generic_frame_units.1 generic_frame_units.2.1 generic_frame_units.2.2 (genericPartial e)
  have hBeq : B = (regularConnection e).map toGeneric :=
    generic_connection_eq_map e B hB
  rw [← hBeq]
  exact hB v

end FermatCoefficientOpen

section RegularLattice

/-- Coordinatewise embedding of `Label → OpenCoefficients` into `Label → GenericField`. -/
def toGenericVector : (Label → OpenCoefficients) →ₛₗ[toGeneric.toRingHom]
    (Label → GenericField) where
  toFun v i := toGeneric (v i)
  map_add' v w := funext fun i => map_add toGeneric (v i) (w i)
  map_smul' a v := funext fun i => map_mul toGeneric a (v i)

@[simp] theorem toGenericVector_apply (v : Label → OpenCoefficients) (i : Label) :
    toGenericVector v i = toGeneric (v i) := rfl

theorem toGenericVector_mulVec {s : Type*} [Fintype s]
    (P : Matrix Label s OpenCoefficients) (v : s → OpenCoefficients) :
    toGenericVector (P.mulVec v) = (P.map toGeneric).mulVec (fun j => toGeneric (v j)) := by
  classical
  funext i
  change toGeneric (∑ j, P i j * v j) = ∑ j, toGeneric (P i j) * toGeneric (v j)
  simp only [map_sum, map_mul]

theorem toGenericVector_connection (e : Fin 44) (v : Label → OpenCoefficients) :
    toGenericVector (fun i => openPartial e (v i) + (regularConnection e).mulVec v i) =
      fun i => genericPartial e (toGenericVector v i) +
        ((regularConnection e).map toGeneric).mulVec (toGenericVector v) i := by
  classical
  funext i
  change toGeneric (openPartial e (v i) + ∑ j, regularConnection e i j * v j) =
    genericPartial e (toGeneric (v i)) +
      ∑ j, toGeneric (regularConnection e i j) * toGeneric (v j)
  simp only [map_add, map_sum, map_mul, partial_toGeneric]

def regularLattice (W : Submodule GenericField (Label → GenericField)) :
    Submodule OpenCoefficients (Label → OpenCoefficients) :=
  W.comap toGenericVector

theorem regularLattice_stable (W : Submodule GenericField (Label → GenericField))
    (stable : ∀ e w, w ∈ W →
      (fun i => genericPartial e (w i) + ((regularConnection e).map toGeneric).mulVec w i) ∈ W)
    (e : Fin 44) (v : Label → OpenCoefficients) (hv : v ∈ regularLattice W) :
    (fun i => openPartial e (v i) + (regularConnection e).mulVec v i) ∈ regularLattice W := by
  change toGenericVector _ ∈ W
  rw [toGenericVector_connection]
  exact stable e _ hv

theorem exists_vector_denominator (w : Label → GenericField) :
    ∃ (a : nonZeroDivisors ParamPoly) (v : Label → OpenCoefficients),
      toGenericVector v = (algebraMap ParamPoly GenericField (a : ParamPoly)) • w := by
  classical
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ParamPoly) w
  change ∀ i, ∃ b : ParamPoly, algebraMap ParamPoly GenericField b = (a : ParamPoly) • w i at ha
  choose b hb using ha
  refine ⟨a, fun i => toOpen (b i), ?_⟩
  funext i
  change toGeneric (toOpen (b i)) = algebraMap ParamPoly GenericField (a : ParamPoly) * w i
  rw [toGeneric_toOpen]
  simpa only [Algebra.smul_def] using hb i

theorem mapped_generator_range {s : Type*} [Fintype s]
    (W : Submodule GenericField (Label → GenericField))
    (P : Matrix Label s OpenCoefficients)
    (hP : LinearMap.range P.mulVecLin = regularLattice W) :
    LinearMap.range (P.map toGeneric).mulVecLin = W := by
  classical
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hcol : (fun i => P i j) ∈ regularLattice W := by
      rw [← hP, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hcol
  · intro w hw
    obtain ⟨a, v, hv⟩ := exists_vector_denominator w
    have hvW : v ∈ regularLattice W := by
      change toGenericVector v ∈ W
      rw [hv]
      exact W.smul_mem _ hw
    rw [← hP] at hvW
    obtain ⟨c, hc⟩ := hvW
    change P.mulVec c = v at hc
    have he := congrArg toGenericVector hc
    rw [toGenericVector_mulVec, hv] at he
    apply (Submodule.smul_mem_iff_of_isUnit _
      (IsLocalization.map_units GenericField a)).mp
    exact ⟨fun j => toGeneric (c j), he⟩

/-- The regular pullback of `FptSymbols.genericFrameKernel` to `OpenCoefficients`. -/
def regularFrameKernel : Submodule OpenCoefficients (Label → OpenCoefficients) :=
  regularLattice genericFrameKernel

theorem genericFrameKernel_regular_stable (e : Fin 44) (w : Label → GenericField)
    (hw : w ∈ genericFrameKernel) :
    (fun i => genericPartial e (w i) + ((regularConnection e).map toGeneric).mulVec w i) ∈
      genericFrameKernel :=
  genericFrameKernel_stable e ((regularConnection e).map toGeneric)
    (mapped_regularConnection_spec e) w hw

theorem regularFrameKernel_stable (e : Fin 44) (v : Label → OpenCoefficients)
    (hv : v ∈ regularFrameKernel) :
    (fun i => openPartial e (v i) + (regularConnection e).mulVec v i) ∈ regularFrameKernel :=
  regularLattice_stable genericFrameKernel genericFrameKernel_regular_stable e v hv

end RegularLattice

end FptJacobianFrame


