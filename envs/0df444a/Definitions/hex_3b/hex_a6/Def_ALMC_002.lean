-- Prove2me | Definitions.hex_3b.hex_a6.Def_ALMC_002
-- name    : ALMC_002
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:06.308055+00:00
-- url     : https://prove2.me/theorems/3ba686ff-e5d1-46ca-b3a2-165b5bf8e268
-- title:
--   Almost-linear modular composition library, part 002
-- statement:
--   Part `ALMC_002` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Fourier.CyclicTwist`, `Solutions.DF.Fourier.TwistedPolynomialProduct`, `Solutions.DF.Fourier.TernaryProduct`, `Solutions.DF.Fourier.TernaryExtension`, `Solutions.DF.Fourier.TernaryMultiplier`, `Solutions.M.Ternary`, `Solutions.PF.PolyFTernary`, `Solutions.PF.PolyFourier` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_003`, `Definitions.Def_ALMC_004`, `Definitions.Def_ALMC_005`, `Definitions.Def_ALMC_006`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Algebra.Polynomial.Eval.Degree
import Definitions.hex_1c.hex_2e.Def_ALMC_003
import Definitions.hex_8d.hex_a6.Def_ALMC_004
import Definitions.hex_1c.hex_c2.Def_ALMC_005
import Definitions.hex_dc.hex_53.Def_ALMC_006

section
namespace DivisionFree.Fourier
noncomputable section
variable (M : ℕ) [NeZero M]
def rowTwist (n : ℕ) (e : ZMod M) :
    Circuit (Fin n × ZMod M) (Fin n × ZMod M) :=
  .wire fun j => (j.1, j.2 - j.1.val • e)
def inputTwist (n : ℕ) (e : ZMod M) :
    Circuit (Bool × (Fin n × ZMod M)) (Bool × (Fin n × ZMod M)) :=
  .wire fun j => (j.1, j.2.1, j.2.2 - j.2.1.val • e)
omit [NeZero M] in
@[simp] theorem rowTwist_cost (n : ℕ) (e : ZMod M) : (rowTwist M n e).cost = 0 := rfl
omit [NeZero M] in
@[simp] theorem rowTwist_multiplications (n : ℕ) (e : ZMod M) :
    (rowTwist M n e).multiplications = 0 := rfl
omit [NeZero M] in
@[simp] theorem rowTwist_constantBits (n : ℕ) (e : ZMod M) :
    (rowTwist M n e).constantBits = 0 := rfl
omit [NeZero M] in
@[simp] theorem inputTwist_cost (n : ℕ) (e : ZMod M) :
    (inputTwist M n e).cost = 0 := rfl
omit [NeZero M] in
@[simp] theorem inputTwist_multiplications (n : ℕ) (e : ZMod M) :
    (inputTwist M n e).multiplications = 0 := rfl
omit [NeZero M] in
@[simp] theorem inputTwist_constantBits (n : ℕ) (e : ZMod M) :
    (inputTwist M n e).constantBits = 0 := rfl
theorem rowTwist_correct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S) (n : ℕ) (e : ZMod M)
    (x : Fin n × ZMod M → R) (k : Fin n) :
    cyclicEval f χ (fun j => (rowTwist M n e).eval x (k, j)) =
      χ e ^ k.val * cyclicEval f χ (fun j => x (k, j)) := by
  change cyclicEval f χ (fun j => x (k, j - k.val • e)) = _
  simpa only [χ.map_nsmul_eq_pow] using
    cyclicEval_shift f χ (k.val • e) (fun j => x (k, j))
theorem inputTwist_correct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S) (n : ℕ) (e : ZMod M)
    (x : Bool × (Fin n × ZMod M) → R) (b : Bool) (k : Fin n) :
    cyclicEval f χ (fun j => (inputTwist M n e).eval x (b, (k, j))) =
      χ e ^ k.val * cyclicEval f χ (fun j => x (b, (k, j))) := by
  change cyclicEval f χ (fun j => x (b, (k, j - k.val • e))) = _
  simpa only [χ.map_nsmul_eq_pow] using
    cyclicEval_shift f χ (k.val • e) (fun j => x (b, (k, j)))
def twistedCyclicProduct (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (e t : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    Circuit (Bool × (Fin (s ^ r) × ZMod M)) (Fin (s ^ r) × ZMod M) :=
  .comp (inputTwist M (s ^ r) t)
    (.comp (cyclicProduct M s hs r e P) (rowTwist M (s ^ r) (-t)))
theorem twistedCyclicProduct_cost (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (e t : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (twistedCyclicProduct M s hs r e t P).cost =
      3 * M * s * r * s ^ r + s ^ r * P.cost := by
  simp [twistedCyclicProduct, cyclicProduct_cost]
theorem twistedCyclicProduct_multiplications (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (e t : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (twistedCyclicProduct M s hs r e t P).multiplications =
      s ^ r * P.multiplications := by
  simp [twistedCyclicProduct, cyclicProduct_multiplications]
theorem twistedCyclicProduct_constantBits (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (e t : ZMod M) (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (twistedCyclicProduct M s hs r e t P).constantBits =
      s ^ r * P.constantBits := by
  simp [twistedCyclicProduct, cyclicProduct_constantBits]
end
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
noncomputable section
theorem cyclicProduct_twoBlock_correct
    {M : ℕ} [NeZero M] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S)
    (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (ψ : AddChar (ZMod (s ^ r)) S) (hψ : Orthogonal ψ)
    (e : ZMod M) (he : χ e = ψ 1) (d : S)
    (P : Circuit (Bool × ZMod M) (ZMod M))
    (hP : ∀ z : Bool × ZMod M → R,
      cyclicEval f χ (P.eval z) = d *
        (cyclicEval f χ (fun j => z (false, j)) *
          cyclicEval f χ (fun j => z (true, j))))
    (p q : Polynomial S)
    (hp : ∀ k, s ^ r ≤ k → p.coeff k = 0)
    (hq : ∀ k, s ^ r ≤ k → q.coeff k = 0)
    (hpq : ∀ k, 2 * s ^ r ≤ k → (p * q).coeff k = 0)
    (x : Bool × (Fin (s ^ r) × ZMod M) → R)
    (hx₀ : ∀ i : Fin (s ^ r),
      cyclicEval f χ (fun j => x (false, (i, j))) = p.coeff i.val)
    (hx₁ : ∀ i : Fin (s ^ r),
      cyclicEval f χ (fun j => x (true, (i, j))) = q.coeff i.val)
    (k : Fin (s ^ r)) :
    cyclicEval f χ (fun j =>
      (cyclicProduct M s hs r e P).eval x (k, j)) =
      d * ((s ^ r : ℕ) : S) *
        ((p * q).coeff k.val + (p * q).coeff (s ^ r + k.val)) := by
  rw [cyclicProduct_correct M f χ s hs r ψ hψ e he d P hP x k]
  have hA (i : ZMod (s ^ r)) :
      cyclicEval f χ (fun j => x (false, ((cyclicIndexEquiv (s ^ r)).symm i, j))) =
        p.coeff i.val := by
    simpa [cyclicIndexEquiv] using hx₀ ((cyclicIndexEquiv (s ^ r)).symm i)
  have hB (i : ZMod (s ^ r)) :
      cyclicEval f χ (fun j => x (true, ((cyclicIndexEquiv (s ^ r)).symm i, j))) =
        q.coeff i.val := by
    simpa [cyclicIndexEquiv] using hx₁ ((cyclicIndexEquiv (s ^ r)).symm i)
  simp_rw [hA, hB]
  rw [mul_assoc, scaled_convolution_twoBlock_coefficients ψ hψ p q hp hq hpq]
  have hkval : (cyclicIndexEquiv (s ^ r) k).val = k.val := by
    simp [cyclicIndexEquiv, ZMod.val_natCast_of_lt k.isLt]
  rw [hkval, mul_assoc]
theorem twistedCyclicProduct_twoBlock_correct
    {M : ℕ} [NeZero M] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S)
    (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (ψ : AddChar (ZMod (s ^ r)) S) (hψ : Orthogonal ψ)
    (e t : ZMod M) (he : χ e = ψ 1) (d : S)
    (P : Circuit (Bool × ZMod M) (ZMod M))
    (hP : ∀ z : Bool × ZMod M → R,
      cyclicEval f χ (P.eval z) = d *
        (cyclicEval f χ (fun j => z (false, j)) *
          cyclicEval f χ (fun j => z (true, j))))
    (p q : Polynomial S)
    (hp : ∀ k, s ^ r ≤ k → p.coeff k = 0)
    (hq : ∀ k, s ^ r ≤ k → q.coeff k = 0)
    (hpq : ∀ k, 2 * s ^ r ≤ k → (p * q).coeff k = 0)
    (x : Bool × (Fin (s ^ r) × ZMod M) → R)
    (hx₀ : ∀ i : Fin (s ^ r),
      cyclicEval f χ (fun j => x (false, (i, j))) = p.coeff i.val)
    (hx₁ : ∀ i : Fin (s ^ r),
      cyclicEval f χ (fun j => x (true, (i, j))) = q.coeff i.val)
    (k : Fin (s ^ r)) :
    cyclicEval f χ (fun j =>
      (twistedCyclicProduct M s hs r e t P).eval x (k, j)) =
      d * ((s ^ r : ℕ) : S) *
        ((p * q).coeff k.val + χ t ^ (s ^ r) * (p * q).coeff (s ^ r + k.val)) := by
  let p' := p.comp (Polynomial.C (χ t) * Polynomial.X)
  let q' := q.comp (Polynomial.C (χ t) * Polynomial.X)
  have hp' (i : ℕ) (hi : s ^ r ≤ i) : p'.coeff i = 0 := by
    simp [p', Polynomial.comp_C_mul_X_coeff, hp i hi]
  have hq' (i : ℕ) (hi : s ^ r ≤ i) : q'.coeff i = 0 := by
    simp [q', Polynomial.comp_C_mul_X_coeff, hq i hi]
  have hpq' (i : ℕ) (hi : 2 * s ^ r ≤ i) : (p' * q').coeff i = 0 := by
    simp [p', q', ← Polynomial.mul_comp, Polynomial.comp_C_mul_X_coeff, hpq i hi]
  have htw₀ (i : Fin (s ^ r)) :
      cyclicEval f χ (fun j => (inputTwist M (s ^ r) t).eval x (false, (i, j))) =
        p'.coeff i.val := by
    rw [inputTwist_correct, hx₀]
    rw [show p' = p.comp (Polynomial.C (χ t) * Polynomial.X) from rfl,
      Polynomial.comp_C_mul_X_coeff, mul_comm]
  have htw₁ (i : Fin (s ^ r)) :
      cyclicEval f χ (fun j => (inputTwist M (s ^ r) t).eval x (true, (i, j))) =
        q'.coeff i.val := by
    rw [inputTwist_correct, hx₁]
    rw [show q' = q.comp (Polynomial.C (χ t) * Polynomial.X) from rfl,
      Polynomial.comp_C_mul_X_coeff, mul_comm]
  have hc := cyclicProduct_twoBlock_correct f χ s hs r ψ hψ e he d P hP
    p' q' hp' hq' hpq' ((inputTwist M (s ^ r) t).eval x) htw₀ htw₁ k
  have hunit : χ (-t) ^ k.val * χ t ^ k.val = 1 := by
    rw [← mul_pow, ← χ.map_add_eq_mul]
    simp
  have hpoly (i : ℕ) : (p' * q').coeff i = (p * q).coeff i * χ t ^ i := by
    simp [p', q', ← Polynomial.mul_comp]
  have hout : cyclicEval f χ (fun j =>
      (twistedCyclicProduct M s hs r e t P).eval x (k, j)) =
      χ (-t) ^ k.val * (d * ((s ^ r : ℕ) : S) *
        ((p' * q').coeff k.val + (p' * q').coeff (s ^ r + k.val))) := by
    simp only [twistedCyclicProduct, Circuit.eval_comp_function]
    rw [rowTwist_correct, hc]
  rw [hout, hpoly, hpoly, pow_add]
  calc
    χ (-t) ^ k.val * (d * ((s ^ r : ℕ) : S) *
        ((p * q).coeff k.val * χ t ^ k.val +
          (p * q).coeff (s ^ r + k.val) * (χ t ^ (s ^ r) * χ t ^ k.val))) =
        (χ (-t) ^ k.val * χ t ^ k.val) *
          (d * ((s ^ r : ℕ) : S) *
            ((p * q).coeff k.val + χ t ^ (s ^ r) * (p * q).coeff (s ^ r + k.val))) := by
      ring
    _ = _ := by rw [hunit, one_mul]
end
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
noncomputable section
variable (M : ℕ) [NeZero M]
def ternaryCyclicPair (r : ℕ) (e t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    Circuit (Bool × (Fin (3 ^ r) × ZMod M)) (Bool × (Fin (3 ^ r) × ZMod M)) :=
  .bundle fun b : Bool =>
    if b then twistedCyclicProduct M 3 (by decide) r e t P
    else cyclicProduct M 3 (by decide) r e P
def ternaryRecoverRows (n : ℕ) (e : ZMod M) :
    Circuit (Bool × (Fin n × ZMod M)) (Fin n × (Bool × ZMod M)) :=
  .bundle fun k : Fin n =>
    .comp (.wire fun bj : Bool × ZMod M => (bj.1, (k, bj.2)))
      (ternaryRecovery M e)
def twoBlockJoin (n : ℕ) :
    Circuit (Fin n × (Bool × ZMod M)) (Fin (2 * n) × ZMod M) :=
  .wire fun kj => if h : kj.1.val < n then (⟨kj.1.val, h⟩, (false, kj.2))
    else (⟨kj.1.val - n, by have := kj.1.isLt; omega⟩, (true, kj.2))
def ternaryProduct (r : ℕ) (e t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    Circuit (Bool × (Fin (3 ^ r) × ZMod M)) (Fin (2 * 3 ^ r) × ZMod M) :=
  .comp (ternaryCyclicPair M r e t P)
    (.comp (ternaryRecoverRows M (3 ^ r) (3 ^ r • t)) (twoBlockJoin M (3 ^ r)))
theorem ternaryProduct_cost (r : ℕ) (e t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (ternaryProduct M r e t P).cost =
      18 * M * r * 3 ^ r + 2 * 3 ^ r * P.cost + 8 * M * 3 ^ r := by
  simp [ternaryProduct, ternaryCyclicPair, ternaryRecoverRows, twoBlockJoin,
    twistedCyclicProduct_cost, cyclicProduct_cost, ternaryRecovery_cost]
  ring
theorem ternaryProduct_multiplications (r : ℕ) (e t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (ternaryProduct M r e t P).multiplications = 2 * 3 ^ r * P.multiplications := by
  simp [ternaryProduct, ternaryCyclicPair, ternaryRecoverRows, twoBlockJoin,
    twistedCyclicProduct_multiplications, cyclicProduct_multiplications,
    ternaryRecovery_multiplications]
  ring
theorem ternaryProduct_constantBits (r : ℕ) (e t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (ternaryProduct M r e t P).constantBits = 2 * 3 ^ r * P.constantBits := by
  simp [ternaryProduct, ternaryCyclicPair, ternaryRecoverRows, twoBlockJoin,
    twistedCyclicProduct_constantBits, cyclicProduct_constantBits,
    ternaryRecovery_constantBits, Circuit.constantBits]
  ring
theorem ternaryProduct_correct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (χ : AddChar (ZMod M) S) (r : ℕ)
    (ψ : AddChar (ZMod (3 ^ r)) S) (hψ : Orthogonal ψ)
    (e t : ZMod M) (he : χ e = ψ 1)
    (hζ : 1 + χ (3 ^ r • t) + χ (3 ^ r • t) ^ 2 = 0) (d : S)
    (P : Circuit (Bool × ZMod M) (ZMod M))
    (hP : ∀ z : Bool × ZMod M → R,
      cyclicEval f χ (P.eval z) = d *
        (cyclicEval f χ (fun j => z (false, j)) *
          cyclicEval f χ (fun j => z (true, j))))
    (p q : Polynomial S)
    (hp : ∀ k, 3 ^ r ≤ k → p.coeff k = 0)
    (hq : ∀ k, 3 ^ r ≤ k → q.coeff k = 0)
    (hpq : ∀ k, 2 * 3 ^ r ≤ k → (p * q).coeff k = 0)
    (x : Bool × (Fin (3 ^ r) × ZMod M) → R)
    (hx₀ : ∀ i : Fin (3 ^ r),
      cyclicEval f χ (fun j => x (false, (i, j))) = p.coeff i.val)
    (hx₁ : ∀ i : Fin (3 ^ r),
      cyclicEval f χ (fun j => x (true, (i, j))) = q.coeff i.val)
    (k : Fin (2 * 3 ^ r)) :
    cyclicEval f χ (fun j => (ternaryProduct M r e t P).eval x (k, j)) =
      d * ((3 ^ (r + 1) : ℕ) : S) * (p * q).coeff k.val := by
  let y := (ternaryCyclicPair M r e t P).eval x
  have hD (i : Fin (3 ^ r)) : cyclicEval f χ (fun j => y (false, (i, j))) =
      d * ((3 ^ r : ℕ) : S) * ((p * q).coeff i.val + (p * q).coeff (3 ^ r + i.val)) := by
    change cyclicEval f χ (fun j => (ternaryCyclicPair M r e t P).eval x (false, (i, j))) = _
    simp only [ternaryCyclicPair, Circuit.eval_bundle, Bool.false_eq_true, ↓reduceIte]
    exact cyclicProduct_twoBlock_correct f χ 3 (by decide) r ψ hψ e he d P hP
      p q hp hq hpq x hx₀ hx₁ i
  have hE (i : Fin (3 ^ r)) : cyclicEval f χ (fun j => y (true, (i, j))) =
      d * ((3 ^ r : ℕ) : S) *
        ((p * q).coeff i.val + χ (3 ^ r • t) * (p * q).coeff (3 ^ r + i.val)) := by
    change cyclicEval f χ (fun j => (ternaryCyclicPair M r e t P).eval x (true, (i, j))) = _
    simp only [ternaryCyclicPair, Circuit.eval_bundle, ↓reduceIte, χ.map_nsmul_eq_pow]
    exact twistedCyclicProduct_twoBlock_correct f χ 3 (by decide) r ψ hψ e t he d P hP
      p q hp hq hpq x hx₀ hx₁ i
  have hrec (i : Fin (3 ^ r)) (b : Bool) :
      cyclicEval f χ (fun j => (ternaryRecoverRows M (3 ^ r) (3 ^ r • t)).eval y (i, (b, j))) =
        d * ((3 ^ (r + 1) : ℕ) : S) * (p * q).coeff (if b then 3 ^ r + i.val else i.val) := by
    have hid := ternaryRecovery_scaled_identity (χ (3 ^ r • t))
      (d * ((3 ^ r : ℕ) : S)) ((p * q).coeff i.val) ((p * q).coeff (3 ^ r + i.val))
      (cyclicEval f χ (fun j => y (false, (i, j))))
      (cyclicEval f χ (fun j => y (true, (i, j)))) hζ (hD i) (hE i)
    have hscale : (3 : S) * (d * ((3 ^ r : ℕ) : S)) = d * ((3 ^ (r + 1) : ℕ) : S) := by
      simp only [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      ring
    cases b
    · simp only [ternaryRecoverRows, Circuit.eval_bundle, Circuit.eval_comp_function,
        Circuit.eval_wire_function]
      rw [ternaryRecovery_cyclicEval_low]
      simpa only [Bool.false_eq_true, ↓reduceIte, hscale] using hid.1
    · simp only [ternaryRecoverRows, Circuit.eval_bundle, Circuit.eval_comp_function,
        Circuit.eval_wire_function]
      rw [ternaryRecovery_cyclicEval_high]
      simpa only [↓reduceIte, hscale] using hid.2
  by_cases hk : k.val < 3 ^ r
  · have h := hrec ⟨k.val, hk⟩ false
    simpa only [ternaryProduct, Circuit.eval_comp_function, twoBlockJoin,
      Circuit.eval_wire, dif_pos hk, Bool.false_eq_true, ↓reduceIte, y] using h
  · have hk' : k.val - 3 ^ r < 3 ^ r := by have := k.isLt; omega
    have h := hrec ⟨k.val - 3 ^ r, hk'⟩ true
    have hind : 3 ^ r + (k.val - 3 ^ r) = k.val := by omega
    simpa only [ternaryProduct, Circuit.eval_comp_function, twoBlockJoin,
      Circuit.eval_wire, dif_neg hk, ↓reduceIte, hind, y] using h
end
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
open scoped BigOperators
open PolynomialArithmetic
noncomputable section
universe u
variable (M : ℕ) [NeZero M]
def ternaryExtensionProduct (r : ℕ) (t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    Circuit (Bool × ZMod (M * 3 ^ r)) (ZMod (M * 3 ^ r)) :=
  .comp (splitInput M (3 ^ r) (3 ^ r))
    (.comp (ternaryProduct M r ((M / 3 ^ r : ℕ) : ZMod M) t P)
      (coefficientRecombine M (3 ^ r) (2 * 3 ^ r)))
theorem ternaryExtensionProduct_cost (r : ℕ) (t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (ternaryExtensionProduct M r t P).cost =
      18 * M * r * 3 ^ r + 2 * 3 ^ r * P.cost + 10 * M * 3 ^ r := by
  simp [ternaryExtensionProduct, splitInput_cost, ternaryProduct_cost,
    coefficientRecombine_cost]
  ring
theorem ternaryExtensionProduct_multiplications (r : ℕ) (t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (ternaryExtensionProduct M r t P).multiplications = 2 * 3 ^ r * P.multiplications := by
  simp [ternaryExtensionProduct, splitInput_multiplications,
    ternaryProduct_multiplications, coefficientRecombine_multiplications]
theorem ternaryExtensionProduct_constantBits (r : ℕ) (t : ZMod M)
    (P : Circuit (Bool × ZMod M) (ZMod M)) :
    (ternaryExtensionProduct M r t P).constantBits = 2 * 3 ^ r * P.constantBits := by
  simp [ternaryExtensionProduct, splitInput_constantBits,
    ternaryProduct_constantBits, coefficientRecombine_constantBits]
theorem ternaryExtensionProduct_correct {R T : Type*} [CommRing R] [CommRing T]
    (r : ℕ) (t : ZMod M) (hdiv : 3 ^ r ∣ M)
    (hζ : 1 + cyclotomicCharacter R M (3 ^ r • t) +
      cyclotomicCharacter R M (3 ^ r • t) ^ 2 = 0)
    (τ : CyclotomicRing R M →+* T) (f : R →+* T) (w : T)
    (hτ : ∀ a, τ (AdjoinRoot.of _ a) = f a)
    (hroot : τ (cyclotomicRoot R M) = w ^ (3 ^ r)) (hw : w ^ (M * 3 ^ r) = 1)
    (d : CyclotomicRing R M) (P : Circuit (Bool × ZMod M) (ZMod M))
    (hP : ∀ z : Bool × ZMod M → R, toCyclotomic (P.eval z) = d *
      (toCyclotomic (fun j => z (false, j)) * toCyclotomic (fun j => z (true, j))))
    (x : Bool × ZMod (M * 3 ^ r) → R) :
    (∑ j : ZMod (M * 3 ^ r), f ((ternaryExtensionProduct M r t P).eval x j) * w ^ j.val) =
      τ d * (3 ^ (r + 1) : ℕ) *
        ((∑ j : ZMod (M * 3 ^ r), f (x (false, j)) * w ^ j.val) *
          (∑ j : ZMod (M * 3 ^ r), f (x (true, j)) * w ^ j.val)) := by
  let A (b : Bool) := vectorPolynomial (3 ^ r) (fun k =>
    toCyclotomic (splitCoefficients M (3 ^ r) (fun j => x (b, j)) k))
  let y := (splitInput M (3 ^ r) (3 ^ r)).eval x
  let z := (ternaryProduct M r ((M / 3 ^ r : ℕ) : ZMod M) t P).eval y
  have hA (b : Bool) (k : ℕ) (hk : 3 ^ r ≤ k) : (A b).coeff k = 0 :=
    vectorPolynomial_coeff_eq_zero_of_ge (3 ^ r) k _ hk
  have hAB (k : ℕ) (hk : 2 * 3 ^ r ≤ k) : (A false * A true).coeff k = 0 :=
    vectorPolynomial_mul_coeff_eq_zero_of_ge (3 ^ r) k _ _ (by omega)
  have hy (b : Bool) (i : Fin (3 ^ r)) :
      toCyclotomic (fun j => y (b, (i, j))) = (A b).coeff i.val := by
    rw [show A b = vectorPolynomial (3 ^ r) (fun k =>
      toCyclotomic (splitCoefficients M (3 ^ r) (fun j => x (b, j)) k)) from rfl,
      vectorPolynomial_coeff_of_lt (3 ^ r) i.val _ i.isLt]
    congr 1
    funext j
    simp [y, splitInput_eval, i.isLt, splitCoefficients]
  have he : cyclotomicCharacter R M ((M / 3 ^ r : ℕ) : ZMod M) =
      cyclotomicSubcharacter R M (3 ^ r) hdiv 1 := by
    unfold cyclotomicCharacter cyclotomicSubcharacter
    rw [show (1 : ZMod (3 ^ r)) = ((1 : ℕ) : ZMod (3 ^ r)) by simp]
    rw [AddChar.zmodChar_apply', AddChar.zmodChar_apply', pow_one]
  have hz (k : Fin (2 * 3 ^ r)) : toCyclotomic (fun j => z (k, j)) =
      d * (3 ^ (r + 1) : ℕ) * (A false * A true).coeff k.val := by
    exact ternaryProduct_correct M (AdjoinRoot.of _) (cyclotomicCharacter R M) r
      (cyclotomicSubcharacter R M (3 ^ r) hdiv)
      (cyclotomicSubcharacter_orthogonal R M (3 ^ r) hdiv) _ t he hζ d P hP
      (A false) (A true) (hA false) (hA true) hAB y (hy false) (hy true) k
  have hzpoly : vectorPolynomial (2 * 3 ^ r) (fun k => toCyclotomic (fun j => z (k, j))) =
      Polynomial.C (d * (3 ^ (r + 1) : ℕ)) * (A false * A true) := by
    apply Polynomial.ext
    intro k
    by_cases hk : k < 2 * 3 ^ r
    · rw [vectorPolynomial_coeff_of_lt (2 * 3 ^ r) k _ hk, hz, Polynomial.coeff_C_mul]
    · rw [vectorPolynomial_coeff_eq_zero_of_ge (2 * 3 ^ r) k _ (by omega),
        Polynomial.coeff_C_mul, hAB k (by omega), mul_zero]
  have hAeval (b : Bool) : (A b).eval₂ τ w =
      ∑ j : ZMod (M * 3 ^ r), f (x (b, j)) * w ^ j.val := by
    rw [coefficientSum_split M (3 ^ r) f (fun j => x (b, j)) w]
    simp only [A, vectorPolynomial_eval₂, toCyclotomic_map_sum M (3 ^ r) τ f w hτ hroot]
  calc
    _ = ∑ k : Fin (2 * 3 ^ r),
        (∑ j : ZMod M, f (z (k, j)) * (w ^ (3 ^ r)) ^ j.val) * w ^ k.val := by
      have h := coefficientRecombine_transform M (3 ^ r) (2 * 3 ^ r) f w hw z
      simpa only [ternaryExtensionProduct, Circuit.eval_comp_function, z, y] using h
    _ = (vectorPolynomial (2 * 3 ^ r) (fun k => toCyclotomic (fun j => z (k, j)))).eval₂ τ w := by
      simp only [vectorPolynomial_eval₂, toCyclotomic_map_sum M (3 ^ r) τ f w hτ hroot]
    _ = _ := by
      rw [hzpoly, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        hAeval false, hAeval true, map_mul, map_natCast]
omit [NeZero M] in
theorem ternaryExtensionProduct_primePower_correct (q r : ℕ)
    (hq : 0 < q) (hqr : r + 1 ≤ q)
    (d : ℕ) (P : Circuit (Bool × ZMod (3 ^ q)) (ZMod (3 ^ q)))
    (hP : CyclotomicCorrect.{u} (3 ^ q) d P) :
    CyclotomicCorrect.{u} (3 ^ q * 3 ^ r) (d * 3 ^ (r + 1))
      (ternaryExtensionProduct (3 ^ q) r
        (((3 ^ (q - (r + 1)) : ℕ)) : ZMod (3 ^ q)) P) := by
  intro R _ x
  have hζ : 1 + cyclotomicCharacter R (3 ^ q)
      (3 ^ r • ((3 ^ (q - (r + 1)) : ℕ) : ZMod (3 ^ q))) +
        cyclotomicCharacter R (3 ^ q)
          (3 ^ r • ((3 ^ (q - (r + 1)) : ℕ) : ZMod (3 ^ q))) ^ 2 = 0 := by
    rw [ternaryRootIndex_mul hqr]
    exact ternaryCyclotomicRoot_relation q hq
  have h := ternaryExtensionProduct_correct (3 ^ q) r
    (((3 ^ (q - (r + 1)) : ℕ)) : ZMod (3 ^ q))
    (Nat.pow_dvd_pow 3 (by omega)) hζ
    (cyclotomicSplitMap 3 q r Nat.prime_three hq) (AdjoinRoot.of _)
    (cyclotomicRoot R (3 ^ q * 3 ^ r))
    (cyclotomicSplitMap_of 3 q r Nat.prime_three hq)
    (cyclotomicSplitMap_root 3 q r Nat.prime_three hq)
    (cyclotomicRoot_pow R (3 ^ q * 3 ^ r)) (d : CyclotomicRing R (3 ^ q)) P (hP R) x
  simpa only [toCyclotomic, cyclicEval, cyclotomicCharacter, AddChar.zmodChar_apply,
    map_natCast, Nat.cast_mul, Nat.cast_pow] using h
end
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
universe u
noncomputable def ternaryCircuit (Q : ℕ) :
    Circuit (Bool × ZMod (3 ^ Q)) (ZMod (3 ^ Q)) :=
  if h : Q ≤ 2 then cyclicSchoolbook (3 ^ Q)
  else castCyclotomicCircuit (split_powers_mul 3 Q (by omega))
    (ternaryExtensionProduct (3 ^ innerExponent Q) (outerExponent Q)
      (((3 ^ (innerExponent Q - (outerExponent Q + 1)) : ℕ) : ZMod (3 ^ innerExponent Q)))
      (ternaryCircuit (innerExponent Q)))
termination_by Q
decreasing_by exact innerExponent_lt Q (by omega)
theorem ternaryCircuit_correct (Q : ℕ) :
    CyclotomicCorrect.{u} (3 ^ Q) (3 ^ primePowerScale Q) (ternaryCircuit Q) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hsmall : Q ≤ 2
    · rw [ternaryCircuit, dif_pos hsmall, primePowerScale, dif_pos hsmall, pow_zero]
      exact cyclicSchoolbook_cyclotomicCorrect (3 ^ Q)
    · have hlarge : 2 < Q := by omega
      have hqpos : 0 < innerExponent Q := by
        have := two_le_innerExponent Q hlarge
        omega
      have hrec := ih (innerExponent Q) (innerExponent_lt Q hlarge)
      rw [ternaryCircuit, dif_neg hsmall, primePowerScale, dif_neg hsmall]
      have hpow : 3 ^ (primePowerScale (innerExponent Q) + outerExponent Q + 1) =
          3 ^ primePowerScale (innerExponent Q) * 3 ^ (outerExponent Q + 1) := by
        rw [Nat.add_assoc, pow_add]
      rw [hpow]
      apply castCyclotomicCircuit_correct
      exact ternaryExtensionProduct_primePower_correct (innerExponent Q) (outerExponent Q)
        hqpos (outer_succ_le_inner Q) (3 ^ primePowerScale (innerExponent Q))
        (ternaryCircuit (innerExponent Q)) hrec
theorem ternaryCircuit_base_cost (Q : ℕ) (hQ : Q ≤ 2) :
    (ternaryCircuit Q).cost = 2 * (3 ^ Q) ^ 2 := by
  rw [ternaryCircuit, dif_pos hQ, cyclicSchoolbook_cost]
theorem ternaryCircuit_base_cost_le (Q : ℕ) (hQ : Q ≤ 2) :
    (ternaryCircuit Q).cost ≤ 18 * 3 ^ Q := by
  rw [ternaryCircuit_base_cost Q hQ]
  have hpow : 3 ^ Q ≤ 9 := by
    calc
      3 ^ Q ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) hQ
      _ = 9 := by norm_num
  nlinarith [Nat.one_le_pow Q 3 (by omega : 0 < 3)]
private theorem sumList_multiplications_eq_length {I : Type}
    (ps : List (Circuit I PUnit)) (h : ∀ p ∈ ps, p.multiplications = 1) :
    (Circuit.sumList ps).multiplications = ps.length := by
  induction ps with
  | nil => simp [Circuit.sumList]
  | cons p ps ih =>
      have hp := h p (by simp)
      have hps : ∀ q ∈ ps, q.multiplications = 1 := by
        intro q hq
        exact h q (by simp [hq])
      simp [Circuit.sumList, hp, ih hps]
      omega
private def ternarySchoolbookTerm (M : ℕ) (k j : ZMod M) :
    Circuit (Bool × ZMod M) PUnit :=
  .comp (.wire fun b : Bool => if b then (true, k - j) else (false, j)) .mul
private theorem cyclicSchoolbook_multiplications (M : ℕ) [NeZero M] :
    (cyclicSchoolbook M).multiplications = M ^ 2 := by
  classical
  unfold cyclicSchoolbook
  change (∑ k : ZMod M,
      (Circuit.sumList (Finset.univ.toList.map (ternarySchoolbookTerm M k))).multiplications) = M ^ 2
  calc
    ∑ k : ZMod M,
        (Circuit.sumList (Finset.univ.toList.map (ternarySchoolbookTerm M k))).multiplications =
        ∑ _k : ZMod M, M := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [sumList_multiplications_eq_length]
          · simp [ZMod.card]
          · intro p hp
            rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
            simp [ternarySchoolbookTerm]
    _ = M ^ 2 := by simp [ZMod.card, pow_two]
theorem ternaryCircuit_base_multiplications (Q : ℕ) (hQ : Q ≤ 2) :
    (ternaryCircuit Q).multiplications = (3 ^ Q) ^ 2 := by
  rw [ternaryCircuit, dif_pos hQ, cyclicSchoolbook_multiplications]
theorem ternaryCircuit_base_multiplications_le (Q : ℕ) (hQ : Q ≤ 2) :
    (ternaryCircuit Q).multiplications ≤ 9 * 3 ^ Q := by
  rw [ternaryCircuit_base_multiplications Q hQ]
  have hpow : 3 ^ Q ≤ 9 := by
    calc
      3 ^ Q ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) hQ
      _ = 9 := by norm_num
  nlinarith [Nat.one_le_pow Q 3 (by omega : 0 < 3)]
theorem ternaryCircuit_step_cost (Q : ℕ) (hQ : 2 < Q) :
    (ternaryCircuit Q).cost =
      18 * 3 ^ innerExponent Q * outerExponent Q * 3 ^ outerExponent Q +
        2 * 3 ^ outerExponent Q * (ternaryCircuit (innerExponent Q)).cost +
        10 * 3 ^ innerExponent Q * 3 ^ outerExponent Q := by
  rw [ternaryCircuit, dif_neg (by omega), castCyclotomicCircuit_cost,
    ternaryExtensionProduct_cost]
theorem ternaryCircuit_step_cost_le (Q : ℕ) (hQ : 2 < Q) :
    (ternaryCircuit Q).cost ≤
      2 * 3 ^ outerExponent Q * (ternaryCircuit (innerExponent Q)).cost +
        18 * 3 ^ Q * (Q - 1) := by
  rw [ternaryCircuit_step_cost Q hQ]
  have hsum := exponents_sum Q hQ
  have hpow : 3 ^ innerExponent Q * 3 ^ outerExponent Q = 3 ^ Q := by
    rw [← pow_add, hsum]
  have hq : 2 ≤ innerExponent Q := two_le_innerExponent Q hQ
  have hcore : 18 * outerExponent Q + 10 ≤ 18 * (Q - 1) := by omega
  calc
    _ = 2 * 3 ^ outerExponent Q * (ternaryCircuit (innerExponent Q)).cost +
        3 ^ innerExponent Q * 3 ^ outerExponent Q *
          (18 * outerExponent Q + 10) := by ring
    _ ≤ 2 * 3 ^ outerExponent Q * (ternaryCircuit (innerExponent Q)).cost +
        3 ^ innerExponent Q * 3 ^ outerExponent Q * (18 * (Q - 1)) := by
          exact Nat.add_le_add_left
            (Nat.mul_le_mul_left _ hcore) _
    _ = _ := by rw [hpow]; ring
theorem ternaryCircuit_step_multiplications (Q : ℕ) (hQ : 2 < Q) :
    (ternaryCircuit Q).multiplications =
      2 * 3 ^ outerExponent Q * (ternaryCircuit (innerExponent Q)).multiplications := by
  rw [ternaryCircuit, dif_neg (by omega), castCyclotomicCircuit_multiplications,
    ternaryExtensionProduct_multiplications]
theorem ternaryCircuit_constantBits (Q : ℕ) :
    (ternaryCircuit Q).constantBits = 0 := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hQ : Q ≤ 2
    · rw [ternaryCircuit, dif_pos hQ]
      exact cyclicSchoolbook_constantBits _
    · rw [ternaryCircuit, dif_neg hQ, castCyclotomicCircuit_constantBits,
        ternaryExtensionProduct_constantBits]
      have hlarge : 2 < Q := by omega
      have hrec := ih (innerExponent Q) (innerExponent_lt Q hlarge)
      simp [hrec]
theorem ternaryCircuit_cost_le_old (Q : ℕ) :
    (ternaryCircuit Q).cost ≤ (primePowerCircuit 3 Q).cost := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hQ : Q ≤ 2
    · rw [ternaryCircuit_base_cost Q hQ, primePowerCircuit_base_cost 3 Q hQ]
    · have hlarge : 2 < Q := by omega
      have hrec := ih (innerExponent Q) (innerExponent_lt Q hlarge)
      rw [ternaryCircuit_step_cost Q hlarge, primePowerCircuit_step_cost 3 Q hlarge]
      let B := 3 ^ outerExponent Q
      have hrec' : 2 * B * (ternaryCircuit (innerExponent Q)).cost ≤
          3 * B * (primePowerCircuit 3 (innerExponent Q)).cost := by
        have hmul := Nat.mul_le_mul_left (2 * B) hrec
        nlinarith [Nat.zero_le (B * (primePowerCircuit 3 (innerExponent Q)).cost)]
      rw [pow_succ]
      dsimp [B] at hrec'
      nlinarith [hrec', Nat.zero_le (3 ^ innerExponent Q * 3 ^ outerExponent Q),
        Nat.zero_le (3 ^ innerExponent Q * 3 ^ outerExponent Q * outerExponent Q)]
end DivisionFree.Fourier
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF DivisionFree DivisionFree.Fourier
open private ternaryInputStage ternaryOutputStage from Definitions.hex_8d.hex_a6.Def_ALMC_004
def zsub (M x y : ℕ) : ℕ := (x + (M - y)) % M
theorem zval_sub {M : ℕ} [NeZero M] (a b : ZMod M) : (a - b).val = zsub M a.val b.val := by
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val', zsub, Nat.add_mod_mod]
theorem zval_nsmul {M : ℕ} [NeZero M] (k : ℕ) (e : ZMod M) : (k • e).val = k * e.val % M := by
  rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
theorem dm {a j M : ℕ} (hj : j < M) : (a * M + j) / M = a ∧ (a * M + j) % M = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
theorem lt2 {a n j M : ℕ} (ha : a < n) (hj : j < M) : a * M + j < n * M := by
  have : (a + 1) * M ≤ n * M := Nat.mul_le_mul_right _ ha
  nlinarith
theorem en2 {n M : ℕ} [NeZero M] (a : Fin n) (j : ZMod M) :
    (en (Fin n × ZMod M) (a, j)).val = a.val * M + j.val := by
  rw [en_pair, en_fin, en_zmod]; rfl
theorem enB {M : ℕ} [NeZero M] (b : Bool) (j : ZMod M) :
    (en (Bool × ZMod M) (b, j)).val = (if b then 1 else 0) * M + j.val := by
  rw [en_pair, en_bool, en_zmod]; rfl
theorem en3 {n M : ℕ} [NeZero M] (b : Bool) (a : Fin n) (j : ZMod M) :
    (en (Bool × (Fin n × ZMod M)) (b, a, j)).val =
      (if b then 1 else 0) * (n * M) + (a.val * M + j.val) := by
  rw [en_pair, en_pair, en_bool, en_fin, en_zmod]; rfl
theorem enFB {n M : ℕ} [NeZero M] (a : Fin n) (b : Bool) (j : ZMod M) :
    (en (Fin n × (Bool × ZMod M)) (a, b, j)).val =
      a.val * (2 * M) + ((if b then 1 else 0) * M + j.val) := by
  rw [en_pair, en_pair, en_bool, en_fin, en_zmod]; rfl
theorem enBU {M : ℕ} [NeZero M] (o : Bool × ZMod M) :
    (en ((Bool × ZMod M) × PUnit) (o, PUnit.unit)).val = (en (Bool × ZMod M) o).val := by
  rw [en_pair, en_punit, card_punit, Nat.mul_one, Nat.add_zero]
theorem bv_lt (b : Bool) : (if b then 1 else 0) < 2 := by cases b <;> decide
theorem prep_const_wire {I : Type} [HasEnum I] (x : I) (i : ℕ) (hi : i = (en I x).val) :
    PRep [.wire ((List.range 1).map fun _ => i)] (.wire (fun _ : PUnit => x)) (en I) (en PUnit) :=
  prep_wire (O := PUnit) (fun _ => x) (fun _ => i) (fun _ => hi)
def mRowTwist (M n : ℕ) (e : ZMod M) : List Instr :=
  [.wire ((List.range (n * M)).map fun k => k / M * M + zsub M (k % M) (k / M * e.val % M))]
theorem mRowTwist_rep (M : ℕ) [NeZero M] (n : ℕ) (e : ZMod M) :
    PRep (mRowTwist M n e) (rowTwist M n e) (en (Fin n × ZMod M)) (en (Fin n × ZMod M)) := by
  refine prep_wire (I := Fin n × ZMod M) (O := Fin n × ZMod M) _ _ ?_
  rintro ⟨a, j⟩
  have hj := ZMod.val_lt j
  rw [en2, en2, (dm hj).1, (dm hj).2, zval_sub, zval_nsmul]
def mInputTwist (M n : ℕ) (e : ZMod M) : List Instr :=
  [.wire ((List.range (2 * (n * M))).map fun k =>
    k / (n * M) * (n * M) + (k % (n * M) / M * M +
      zsub M (k % (n * M) % M) (k % (n * M) / M * e.val % M)))]
theorem mInputTwist_rep (M : ℕ) [NeZero M] (n : ℕ) (e : ZMod M) :
    PRep (mInputTwist M n e) (inputTwist M n e)
      (en (Bool × (Fin n × ZMod M))) (en (Bool × (Fin n × ZMod M))) := by
  refine prep_wire (I := Bool × (Fin n × ZMod M)) (O := Bool × (Fin n × ZMod M)) _ _ ?_
  rintro ⟨b, a, j⟩
  have hj := ZMod.val_lt j
  have ha := lt2 a.isLt hj
  rw [en3, en3, (dm ha).1, (dm ha).2, (dm hj).1, (dm hj).2, zval_sub, zval_nsmul]
def mTwistedCyclicProduct (M s r : ℕ) (e t : ZMod M) (P : List Instr) : List Instr :=
  mInputTwist M (s ^ r) t ++ (mCyclicProduct M s r e P ++ mRowTwist M (s ^ r) (-t) ++ [.comp])
    ++ [.comp]
theorem mTwistedCyclicProduct_rep (M : ℕ) [NeZero M] (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] (e t : ZMod M) {pP : List Instr}
    {P : DivisionFree.Circuit (Bool × ZMod M) (ZMod M)}
    (hP : PRep pP P (en (Bool × ZMod M)) (en (ZMod M))) :
    PRep (mTwistedCyclicProduct M s r e t pP) (twistedCyclicProduct M s hs r e t P)
      (en (Bool × (Fin (s ^ r) × ZMod M))) (en (Fin (s ^ r) × ZMod M)) :=
  prep_comp (mInputTwist_rep M (s ^ r) t)
    (prep_comp (mCyclicProduct_rep M s hs r e hP) (mRowTwist_rep M (s ^ r) (-t)))
def mTernaryInputStage (M : ℕ) (e : ZMod M) : List Instr :=
  ((List.range (2 * M)).map fun k =>
      fSum [.wire ((List.range 1).map fun _ => if k / M = 1 then k % M else M + k % M)]
        (fNeg [.wire ((List.range 1).map fun _ =>
          if k / M = 1 then M + k % M else zsub M (k % M) e.val)])).flatten
    ++ [.bundle (2 * M)] ++ [.wire ((List.range (2 * M)).map fun k => k * 1 + 0)] ++ [.comp]
theorem mTernaryInputStage_rep (M : ℕ) [NeZero M] (e : ZMod M) :
    PRep (mTernaryInputStage M e) (ternaryInputStage M e)
      (en (Bool × ZMod M)) (en (Bool × ZMod M)) := by
  unfold ternaryInputStage
  refine prep_comp (J := (Bool × ZMod M) × PUnit)
    (prep_bundle (I := Bool × ZMod M) (J := Bool × ZMod M) (O := PUnit) _ ?_)
    (prep_wire (I := (Bool × ZMod M) × PUnit) (O := Bool × ZMod M) _ _
      (fun o => by rw [enBU, Nat.mul_one, Nat.add_zero]))
  rintro ⟨b, j⟩
  have hj := ZMod.val_lt j
  rw [enB, (dm hj).1, (dm hj).2]
  refine fSum_rep (prep_const_wire _ _ ?_) (fNeg_rep (prep_const_wire _ _ ?_)) <;>
    cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [enB]; simp [zval_sub])
def mTernaryOutputStage (M : ℕ) (e : ZMod M) : List Instr :=
  ((List.range (2 * M)).map fun k =>
      fSum [.wire ((List.range 1).map fun _ => k)]
        (fNeg [.wire ((List.range 1).map fun _ =>
          k / M * M + zsub M (k % M) (2 * e.val % M))])).flatten
    ++ [.bundle (2 * M)] ++ [.wire ((List.range (2 * M)).map fun k => k * 1 + 0)] ++ [.comp]
theorem mTernaryOutputStage_rep (M : ℕ) [NeZero M] (e : ZMod M) :
    PRep (mTernaryOutputStage M e) (ternaryOutputStage M e)
      (en (Bool × ZMod M)) (en (Bool × ZMod M)) := by
  unfold ternaryOutputStage
  refine prep_comp (J := (Bool × ZMod M) × PUnit)
    (prep_bundle (I := Bool × ZMod M) (J := Bool × ZMod M) (O := PUnit) _ ?_)
    (prep_wire (I := (Bool × ZMod M) × PUnit) (O := Bool × ZMod M) _ _
      (fun o => by rw [enBU, Nat.mul_one, Nat.add_zero]))
  rintro ⟨b, j⟩
  have hj := ZMod.val_lt j
  refine fSum_rep (prep_const_wire _ _ rfl) (fNeg_rep (prep_const_wire _ _ ?_))
  rw [enB, enB, (dm hj).1, (dm hj).2, zval_sub, zval_nsmul]
def mTernaryRecovery (M : ℕ) (e : ZMod M) : List Instr :=
  mTernaryInputStage M e ++ mTernaryOutputStage M e ++ [.comp]
theorem mTernaryRecovery_rep (M : ℕ) [NeZero M] (e : ZMod M) :
    PRep (mTernaryRecovery M e) (ternaryRecovery M e)
      (en (Bool × ZMod M)) (en (Bool × ZMod M)) :=
  prep_comp (mTernaryInputStage_rep M e) (mTernaryOutputStage_rep M e)
def mTernaryRecoverRows (M n : ℕ) (e : ZMod M) : List Instr :=
  ((List.range n).map fun k =>
      [Instr.wire ((List.range (2 * M)).map fun c => c / M * (n * M) + (k * M + c % M))]
        ++ mTernaryRecovery M e ++ [.comp]).flatten ++ [.bundle n]
theorem mTernaryRecoverRows_rep (M : ℕ) [NeZero M] (n : ℕ) (e : ZMod M) :
    PRep (mTernaryRecoverRows M n e) (ternaryRecoverRows M n e)
      (en (Bool × (Fin n × ZMod M))) (en (Fin n × (Bool × ZMod M))) := by
  refine prep_bundle (I := Bool × (Fin n × ZMod M)) (J := Fin n) (O := Bool × ZMod M) _ ?_
  intro k
  refine prep_comp (J := Bool × ZMod M) ?_ (mTernaryRecovery_rep M e)
  refine prep_wire (I := Bool × (Fin n × ZMod M)) (O := Bool × ZMod M) _ _ ?_
  rintro ⟨b, j⟩
  have hj := ZMod.val_lt j
  rw [enB, en3, (dm hj).1, (dm hj).2, en_fin]
def mTwoBlockJoin (M n : ℕ) : List Instr :=
  [.wire ((List.range (2 * n * M)).map fun k =>
    if k / M < n then k / M * (2 * M) + k % M else (k / M - n) * (2 * M) + (M + k % M))]
theorem mTwoBlockJoin_rep (M : ℕ) [NeZero M] (n : ℕ) :
    PRep (mTwoBlockJoin M n) (twoBlockJoin M n)
      (en (Fin n × (Bool × ZMod M))) (en (Fin (2 * n) × ZMod M)) := by
  refine prep_wire (I := Fin n × (Bool × ZMod M)) (O := Fin (2 * n) × ZMod M) _ _ ?_
  rintro ⟨a, j⟩
  have hj := ZMod.val_lt j
  rw [en2, (dm hj).1, (dm hj).2]
  by_cases h : a.val < n
  · rw [if_pos h, dif_pos h, enFB]; simp
  · rw [if_neg h, dif_neg h, enFB]; simp
def mTernaryCyclicPair (M r : ℕ) (e t : ZMod M) (P : List Instr) : List Instr :=
  ((List.range 2).map fun b =>
      if b = 1 then mTwistedCyclicProduct M 3 r e t P else mCyclicProduct M 3 r e P).flatten
    ++ [.bundle 2]
theorem mTernaryCyclicPair_rep (M : ℕ) [NeZero M] (r : ℕ) (e t : ZMod M) {pP : List Instr}
    {P : DivisionFree.Circuit (Bool × ZMod M) (ZMod M)}
    (hP : PRep pP P (en (Bool × ZMod M)) (en (ZMod M))) :
    PRep (mTernaryCyclicPair M r e t pP) (ternaryCyclicPair M r e t P)
      (en (Bool × (Fin (3 ^ r) × ZMod M))) (en (Bool × (Fin (3 ^ r) × ZMod M))) := by
  refine prep_bundle (I := Bool × (Fin (3 ^ r) × ZMod M)) (J := Bool)
    (O := Fin (3 ^ r) × ZMod M) _ ?_
  intro b
  cases b
  · exact mCyclicProduct_rep M 3 (by decide) r e hP
  · exact mTwistedCyclicProduct_rep M 3 (by decide) r e t hP
def mTernaryProduct (M r : ℕ) (e t : ZMod M) (P : List Instr) : List Instr :=
  mTernaryCyclicPair M r e t P ++
    (mTernaryRecoverRows M (3 ^ r) (3 ^ r • t) ++ mTwoBlockJoin M (3 ^ r) ++ [.comp]) ++ [.comp]
theorem mTernaryProduct_rep (M : ℕ) [NeZero M] (r : ℕ) (e t : ZMod M) {pP : List Instr}
    {P : DivisionFree.Circuit (Bool × ZMod M) (ZMod M)}
    (hP : PRep pP P (en (Bool × ZMod M)) (en (ZMod M))) :
    PRep (mTernaryProduct M r e t pP) (ternaryProduct M r e t P)
      (en (Bool × (Fin (3 ^ r) × ZMod M))) (en (Fin (2 * 3 ^ r) × ZMod M)) :=
  prep_comp (mTernaryCyclicPair_rep M r e t hP)
    (prep_comp (mTernaryRecoverRows_rep M (3 ^ r) (3 ^ r • t)) (mTwoBlockJoin_rep M (3 ^ r)))
def mTernaryExtensionProduct (M r : ℕ) (t : ZMod M) (P : List Instr) : List Instr :=
  mSplitInput M (3 ^ r) (3 ^ r) ++
    (mTernaryProduct M r ((M / 3 ^ r : ℕ) : ZMod M) t P ++
      mCoefficientRecombine M (3 ^ r) (2 * 3 ^ r) ++ [.comp]) ++ [.comp]
theorem mTernaryExtensionProduct_rep (M : ℕ) [NeZero M] (r : ℕ) (t : ZMod M) {pP : List Instr}
    {P : DivisionFree.Circuit (Bool × ZMod M) (ZMod M)}
    (hP : PRep pP P (en (Bool × ZMod M)) (en (ZMod M))) :
    PRep (mTernaryExtensionProduct M r t pP) (ternaryExtensionProduct M r t P)
      (en (Bool × ZMod (M * 3 ^ r))) (en (ZMod (M * 3 ^ r))) :=
  prep_comp (mSplitInput_rep M (3 ^ r) (3 ^ r))
    (prep_comp (mTernaryProduct_rep M r _ t hP) (mCoefficientRecombine_rep M (3 ^ r) (2 * 3 ^ r)))
def mTernaryCircuit (Q : ℕ) : List Instr :=
  if h : Q ≤ 2 then mCyclicSchoolbook (3 ^ Q)
  else mTernaryExtensionProduct (3 ^ innerExponent Q) (outerExponent Q)
    (((3 ^ (innerExponent Q - (outerExponent Q + 1)) : ℕ) : ZMod (3 ^ innerExponent Q)))
    (mTernaryCircuit (innerExponent Q))
termination_by Q
decreasing_by exact innerExponent_lt Q (by omega)
theorem mTernaryCircuit_rep (Q : ℕ) :
    PRep (mTernaryCircuit Q) (ternaryCircuit Q)
      (en (Bool × ZMod (3 ^ Q))) (en (ZMod (3 ^ Q))) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    rw [mTernaryCircuit, ternaryCircuit]
    by_cases h : Q ≤ 2
    · rw [dif_pos h, dif_pos h]
      exact mCyclicSchoolbook_rep _
    · rw [dif_neg h, dif_neg h]
      exact castCyclotomicCircuit_rep (split_powers_mul 3 Q (by omega))
        (mTernaryExtensionProduct_rep _ _ _ (ih _ (innerExponent_lt Q (by omega))))
end AlmostLinearModComp.Composition.M
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M DivisionFree.Fourier
def nRowTwist (M n ev : ℕ) : List Instr :=
  [.wire ((List.range (n * M)).map fun k => k / M * M + (k % M + (M - k / M * ev % M)) % M)]
theorem mRowTwist_eq (M n : ℕ) (e : ZMod M) : mRowTwist M n e = nRowTwist M n e.val := rfl
def nInputTwist (M n ev : ℕ) : List Instr :=
  [.wire ((List.range (2 * (n * M))).map fun k =>
    k / (n * M) * (n * M) + (k % (n * M) / M * M +
      (k % (n * M) % M + (M - k % (n * M) / M * ev % M)) % M))]
theorem mInputTwist_eq (M n : ℕ) (e : ZMod M) : mInputTwist M n e = nInputTwist M n e.val := rfl
def nTwisted (M s r R ev tv : ℕ) (P : List Instr) : List Instr :=
  nInputTwist M R tv ++ (nCyclicProduct M s r R ev P ++ nRowTwist M R ((M - tv) % M) ++ [.comp])
    ++ [.comp]
theorem mTwistedCyclicProduct_eq (M s r : ℕ) [NeZero M] (hs : 2 ≤ s) (e t : ZMod M) (P : List Instr) :
    mTwistedCyclicProduct M s r e t P = nTwisted M s r (s ^ r) e.val t.val P := by
  simp only [mTwistedCyclicProduct, nTwisted, mInputTwist_eq, mRowTwist_eq, mCyclicProduct_eq M s r hs,
    val_neg_eq]
def nInputStage (M ev : ℕ) : List Instr :=
  ((List.range (2 * M)).map fun k =>
      fSum [.wire ((List.range 1).map fun _ => if k / M = 1 then k % M else M + k % M)]
        (fNeg [.wire ((List.range 1).map fun _ =>
          if k / M = 1 then M + k % M else (k % M + (M - ev)) % M)])).flatten
    ++ [.bundle (2 * M)] ++ [.wire ((List.range (2 * M)).map fun k => k * 1 + 0)] ++ [.comp]
def nOutputStage (M ev : ℕ) : List Instr :=
  ((List.range (2 * M)).map fun k =>
      fSum [.wire ((List.range 1).map fun _ => k)]
        (fNeg [.wire ((List.range 1).map fun _ =>
          k / M * M + (k % M + (M - 2 * ev % M)) % M)])).flatten
    ++ [.bundle (2 * M)] ++ [.wire ((List.range (2 * M)).map fun k => k * 1 + 0)] ++ [.comp]
def nRecovery (M ev : ℕ) : List Instr := nInputStage M ev ++ nOutputStage M ev ++ [.comp]
def nRecoverRows (M n ev : ℕ) : List Instr :=
  ((List.range n).map fun k =>
      [Instr.wire ((List.range (2 * M)).map fun c => c / M * (n * M) + (k * M + c % M))]
        ++ nRecovery M ev ++ [.comp]).flatten ++ [.bundle n]
theorem mTernaryRecoverRows_eq (M n : ℕ) (e : ZMod M) :
    mTernaryRecoverRows M n e = nRecoverRows M n e.val := rfl
def nPair (M r R ev tv : ℕ) (P : List Instr) : List Instr :=
  nCyclicProduct M 3 r R ev P ++ nTwisted M 3 r R ev tv P ++ [.bundle 2]
theorem mTernaryCyclicPair_eq (M r : ℕ) [NeZero M] (e t : ZMod M) (P : List Instr) :
    mTernaryCyclicPair M r e t P = nPair M r (3 ^ r) e.val t.val P := by
  simp [mTernaryCyclicPair, nPair, List.range_succ, mTwistedCyclicProduct_eq M 3 r (by norm_num),
    mCyclicProduct_eq M 3 r (by norm_num)]
def nTProduct (M r R ev tv : ℕ) (P : List Instr) : List Instr :=
  nPair M r R ev tv P ++ (nRecoverRows M R (R * tv % M) ++ mTwoBlockJoin M R ++ [.comp]) ++ [.comp]
theorem mTernaryProduct_eq (M r : ℕ) [NeZero M] (e t : ZMod M) (P : List Instr) :
    mTernaryProduct M r e t P = nTProduct M r (3 ^ r) e.val t.val P := by
  simp only [mTernaryProduct, nTProduct, mTernaryCyclicPair_eq, mTernaryRecoverRows_eq, val_nsmul_eq]
def nTExt (M r R tv : ℕ) (P : List Instr) : List Instr :=
  nSplitInput M R R ++ (nTProduct M r R (M / R % M) tv P ++ nRecombine M R (2 * R) ++ [.comp]) ++ [.comp]
theorem mTernaryExtensionProduct_eq (M r : ℕ) [NeZero M] (t : ZMod M) (P : List Instr) :
    mTernaryExtensionProduct M r t P = nTExt M r (3 ^ r) t.val P := by
  simp only [mTernaryExtensionProduct, nTExt, mSplitInput_eq, mCoefficientRecombine_eq,
    mTernaryProduct_eq, ZMod.val_natCast]
theorem sz_nTwisted (M s r R ev tv : ℕ) (P : List Instr) :
    sz (nTwisted M s r R ev tv P) = sz (nTwisted M s r R ev tv []) + R * sz P := by
  simp only [nTwisted, sz_append]; rw [sz_nCyclicProduct _ _ _ _ _ P]; ring
theorem sz_nTExt (M r R tv : ℕ) (P : List Instr) :
    sz (nTExt M r R tv P) = sz (nTExt M r R tv []) + 2 * R * sz P := by
  simp only [nTExt, nTProduct, nPair, sz_append]
  rw [sz_nCyclicProduct _ _ _ _ _ P, sz_nTwisted _ _ _ _ _ _ P]; ring
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem nRowTwist_pt {M n ev : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hev : ComputableTidilyInPolyTime ev encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nRowTwist (M x) (n x) (ev x)) encIn encProg :=
  wireTab_pt (by fun_prop) (by fun_prop)
theorem nInputTwist_pt {M n ev : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hev : ComputableTidilyInPolyTime ev encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nInputTwist (M x) (n x) (ev x)) encIn encProg :=
  wireTab_pt (by fun_prop) (by fun_prop)
theorem nTwisted_pt {M s r R ev tv : γ → ℕ} {P : γ → List Instr}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hs : ComputableTidilyInPolyTime s encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn encUnary) (hR : ComputableTidilyInPolyTime R encIn encUnary)
    (hev : ComputableTidilyInPolyTime ev encIn encUnary) (htv : ComputableTidilyInPolyTime tv encIn encUnary)
    (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => nTwisted (M x) (s x) (r x) (R x) (ev x) (tv x) (P x)) encIn
      encProg :=
  app (app (nInputTwist_pt hM hR htv) (app (app (nCyclicProduct_pt hM hs hr hR hev hP)
    (nRowTwist_pt hM hR (by fun_prop))) (cP _))) (cP _)
theorem one_wire_pt {f : γ → ℕ → ℕ}
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.wire ((List.range 1).map (f x))]) encIn encProg :=
  wireTab_pt (ComputableTidilyInPolyTime.const 1) hf
theorem nRecovery_pt {M ev : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (hev : ComputableTidilyInPolyTime ev encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nRecovery (M x) (ev x)) encIn encProg := by
  have h1 : ComputableTidilyInPolyTime (fun x => nInputStage (M x) (ev x)) encIn encProg := by
    show ComputableTidilyInPolyTime (fun x => ((List.range (2 * M x)).map fun k =>
      fSum [.wire ((List.range 1).map fun _ => if k / M x = 1 then k % M x else M x + k % M x)]
        (fNeg [.wire ((List.range 1).map fun _ =>
          if k / M x = 1 then M x + k % M x else (k % M x + (M x - ev x)) % M x)])).flatten
      ++ [.bundle (2 * M x)] ++ [.wire ((List.range (2 * M x)).map fun k => k * 1 + 0)] ++ [.comp])
      encIn encProg
    refine app (app (app (flatR_pt (by fun_prop) ?_) (bundle1 (by fun_prop)))
      (wireTab_pt (by fun_prop) (by fun_prop))) (cP _)
    refine fSum_pt (one_wire_pt ?_) (fNeg_pt (one_wire_pt ?_))
    · exact ComputableTidilyInPolyTime.ite_decide (decEq_pt (by fun_prop) (by fun_prop)) (by fun_prop)
        (by fun_prop)
    · exact ComputableTidilyInPolyTime.ite_decide (decEq_pt (by fun_prop) (by fun_prop)) (by fun_prop)
        (by fun_prop)
  have h2 : ComputableTidilyInPolyTime (fun x => nOutputStage (M x) (ev x)) encIn encProg := by
    show ComputableTidilyInPolyTime (fun x => ((List.range (2 * M x)).map fun k =>
      fSum [.wire ((List.range 1).map fun _ => k)]
        (fNeg [.wire ((List.range 1).map fun _ =>
          k / M x * M x + (k % M x + (M x - 2 * ev x % M x)) % M x)])).flatten
      ++ [.bundle (2 * M x)] ++ [.wire ((List.range (2 * M x)).map fun k => k * 1 + 0)] ++ [.comp])
      encIn encProg
    refine app (app (app (flatR_pt (by fun_prop) ?_) (bundle1 (by fun_prop)))
      (wireTab_pt (by fun_prop) (by fun_prop))) (cP _)
    exact fSum_pt (one_wire_pt (by fun_prop)) (fNeg_pt (one_wire_pt (by fun_prop)))
  exact app (app h1 h2) (cP _)
theorem nRecoverRows_pt {M n ev : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hev : ComputableTidilyInPolyTime ev encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => nRecoverRows (M x) (n x) (ev x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (n x)).map fun k =>
      [Instr.wire ((List.range (2 * M x)).map fun c => c / M x * (n x * M x) + (k * M x + c % M x))]
        ++ nRecovery (M x) (ev x) ++ [.comp]).flatten ++ [.bundle (n x)]) encIn encProg
  refine app (flatR_pt hn ?_) (bundle1 hn)
  exact app (app (wireTab_pt (by fun_prop) (by fun_prop)) (nRecovery_pt (by fun_prop) (by fun_prop)))
    (cP _)
theorem mTwoBlockJoin_pt {M n : γ → ℕ} (hM : ComputableTidilyInPolyTime M encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mTwoBlockJoin (M x) (n x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => [Instr.wire ((List.range (2 * n x * M x)).map fun k =>
    if k / M x < n x then k / M x * (2 * M x) + k % M x
    else (k / M x - n x) * (2 * M x) + (M x + k % M x))]) encIn encProg
  exact wireTab_pt (by fun_prop) (ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))
theorem nTExt_pt {M r R tv : γ → ℕ} {P : γ → List Instr}
    (hM : ComputableTidilyInPolyTime M encIn encUnary) (hr : ComputableTidilyInPolyTime r encIn encUnary)
    (hR : ComputableTidilyInPolyTime R encIn encUnary) (htv : ComputableTidilyInPolyTime tv encIn encUnary)
    (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => nTExt (M x) (r x) (R x) (tv x) (P x)) encIn encProg := by
  have h3 : ComputableTidilyInPolyTime (fun _ : γ => 3) encIn encUnary := ComputableTidilyInPolyTime.const 3
  have hev : ComputableTidilyInPolyTime (fun x => M x / R x % M x) encIn encUnary := by fun_prop
  have hpair : ComputableTidilyInPolyTime (fun x => nPair (M x) (r x) (R x) (M x / R x % M x) (tv x) (P x))
      encIn encProg :=
    app (app (nCyclicProduct_pt hM h3 hr hR hev hP) (nTwisted_pt hM h3 hr hR hev htv hP)) (cP _)
  have hprod : ComputableTidilyInPolyTime
      (fun x => nTProduct (M x) (r x) (R x) (M x / R x % M x) (tv x) (P x)) encIn encProg :=
    app (app hpair (app (app (nRecoverRows_pt hM hR (by fun_prop)) (mTwoBlockJoin_pt hM hR)) (cP _)))
      (cP _)
  exact app (app (nSplitInput_pt hM hR hR) (app (app hprod (nRecombine_pt hM hR (by fun_prop)))
    (cP _))) (cP _)
end
def tStep (a : ℕ × ℕ × ℕ) (P : List Instr) : List Instr :=
  if a.2.1 ≤ 2 then nSchoolbook (cpowN 3 a.2.1 (a.2.2 + 1))
  else nTExt (cpowN 3 (innerExponent a.2.1) (a.2.2 + 1)) (outerExponent a.2.1)
    (cpowN 3 (outerExponent a.2.1) (a.2.2 + 1))
    (cpowN 3 (innerExponent a.2.1 - (outerExponent a.2.1 + 1)) (a.2.2 + 1) %
      cpowN 3 (innerExponent a.2.1) (a.2.2 + 1)) P
def tK (a : ℕ × ℕ × ℕ) : ℕ :=
  if a.2.1 ≤ 2 then 1 else 2 * max (cpowN 3 (outerExponent a.2.1) (a.2.2 + 1)) 1
theorem tStep_pt : ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => tStep q.2 q.1)
    (encPair encProg (encPair encUnary (encPair encUnary encUnary))) encProg := by
  have hin : ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => innerExponent q.2.2.1)
      (encPair encProg (encPair encUnary (encPair encUnary encUnary))) encUnary :=
    innerExponent_pt.comp (by fun_prop)
  have hout : ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => outerExponent q.2.2.1)
      (encPair encProg (encPair encUnary (encPair encUnary encUnary))) encUnary := by
    show ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => q.2.2.1 - innerExponent q.2.2.1)
      _ _
    fun_prop
  unfold tStep
  refine ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_le' (by fun_prop)
    (by fun_prop)) (nSchoolbook_pt (by fun_prop)) ?_
  exact nTExt_pt (by fun_prop) hout (by fun_prop) (by fun_prop) (by fun_prop)
theorem sz_tStep (a : ℕ × ℕ × ℕ) (P : List Instr) : sz (tStep a P) ≤ sz (tStep a []) + tK a * sz P := by
  unfold tStep tK
  split_ifs
  · omega
  · rw [sz_nTExt _ _ _ _ P]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _))) _
def tGen (N : ℕ) : List Instr := (chainL 3 3 N).foldl (fun P a => tStep a P) []
theorem tGen_eq (N : ℕ) : tGen N = mTernaryCircuit (Nat.log 3 N) := by
  have hpos : ∀ j, 0 < 3 ^ j := fun j => Nat.pow_pos (by omega)
  have hp : 2 ≤ 3 := by norm_num
  rw [tGen, chainL_eq, List.foldl_map, ← ulogN_eq hp]
  refine chain_fold (T := fun Q P => tStep (3, (Q, N)) P) (m := mTernaryCircuit)
    (fun Q => 3 ^ Q ≤ N + 1) ?_ ?_ _ _ _ (pow_ulog_le_succ hp N) ?_
  · intro Q X hS hQ
    have : NeZero (3 ^ Q) := ⟨(hpos Q).ne'⟩
    simp only [tStep, if_pos hQ, cpowN_eq hS]
    rw [mTernaryCircuit, dif_pos hQ, mCyclicSchoolbook_eq]
  · intro Q hS hQ
    have hi : innerExponent Q ≤ Q := by unfold innerExponent; omega
    have ho' : outerExponent Q ≤ Q := by unfold outerExponent; omega
    have hd : innerExponent Q - (outerExponent Q + 1) ≤ Q := by omega
    have le : ∀ j, j ≤ Q → 3 ^ j ≤ N + 1 := fun j hj => (Nat.pow_le_pow_right (by omega) hj).trans hS
    refine ⟨le _ hi, ?_⟩
    have : NeZero (3 ^ innerExponent Q) := ⟨(hpos _).ne'⟩
    simp only [tStep, if_neg (show ¬ Q ≤ 2 by omega), cpowN_eq (le _ hi), cpowN_eq (le _ ho'),
      cpowN_eq (le _ hd)]
    rw [mTernaryCircuit.eq_def Q, dif_neg (show ¬ Q ≤ 2 by omega), mTernaryExtensionProduct_eq,
      ZMod.val_natCast]
  · have := innerExponent_iter_le (ulogN 3 N) (ulogN 3 N)
    simp at this; omega
theorem tK_prod (N : ℕ) : ((chainL 3 3 N).map tK).prod ≤ 3 ^ 4 * (N + 1) ^ 2 := by
  have key : (((List.range (ulogN 3 N + 1)).reverse.map fun j => innerExponent^[j] (ulogN 3 N)).map
      (fun Q => tK (3, (Q, N)))).prod ≤ 3 ^ (2 * max (ulogN 3 N) 2) := by
    refine chain_prod (k := fun Q => tK (3, (Q, N))) (B := fun Q => 3 ^ (2 * max Q 2)) ?_ ?_ _ _
    · intro Q
      simp only [tK]
      split_ifs with hQ
      · rw [Nat.one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by unfold innerExponent; omega)
      · have hk : 2 * max (cpowN 3 (outerExponent Q) (N + 1)) 1 ≤ 3 ^ (outerExponent Q + 1) := by
          rw [pow_succ]
          have := max_le (min_le_left (3 ^ outerExponent Q) (N + 1)) (Nat.one_le_pow (outerExponent Q) 3
            (by omega))
          unfold cpowN at this ⊢; omega
        calc _ ≤ 3 ^ (outerExponent Q + 1) * 3 ^ (2 * max (innerExponent Q) 2) :=
              Nat.mul_le_mul_right _ hk
          _ = 3 ^ (outerExponent Q + 1 + 2 * max (innerExponent Q) 2) := (pow_add _ _ _).symm
          _ ≤ 3 ^ (2 * max Q 2) := Nat.pow_le_pow_right (by norm_num) (by
              unfold outerExponent innerExponent; omega)
    · intro Q
      simp only [tK]
      split_ifs with hQ
      · exact Nat.one_le_pow _ _ (by omega)
      · have hk : 2 * max (cpowN 3 (outerExponent Q) (N + 1)) 1 ≤ 3 ^ (outerExponent Q + 1) := by
          rw [pow_succ]
          have := max_le (min_le_left (3 ^ outerExponent Q) (N + 1)) (Nat.one_le_pow (outerExponent Q) 3
            (by omega))
          unfold cpowN at this ⊢; omega
        exact hk.trans (Nat.pow_le_pow_right (by norm_num) (by unfold outerExponent innerExponent; omega))
  rw [chainL_eq, List.map_map]
  refine key.trans ?_
  calc 3 ^ (2 * max (ulogN 3 N) 2) ≤ 3 ^ (4 + 2 * ulogN 3 N) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 3 ^ 4 * (3 ^ ulogN 3 N) ^ 2 := by rw [pow_add, ← pow_mul, Nat.mul_comm (ulogN 3 N) 2]
    _ ≤ 3 ^ 4 * (N + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_ulog_le_succ (by norm_num) N) 2)
theorem tGen_pt : ComputableTidilyInPolyTime tGen encUnary encProg :=
  linFold_pt (chainL_pt 3 3) (ComputableTidilyInPolyTime.const []) tStep_pt sz_tStep
    (fun a => by unfold tK; split_ifs <;> omega)
    ((PolyBounded.const (3 ^ 4)).mul (((PolyBounded.self).add (PolyBounded.const 1)).pow 2 |>.mono
      (fun N => by simp)))
    tK_prod
theorem mTernaryCircuit_pt :
    ComputableTidilyInPolyTime (fun N => mTernaryCircuit (Nat.log 3 N)) encUnary encProg := by
  have e : (fun N => mTernaryCircuit (Nat.log 3 N)) = tGen := funext fun N => (tGen_eq N).symm
  rw [e]
  exact tGen_pt
end AlmostLinearModComp.Composition.PF
end
section

end


