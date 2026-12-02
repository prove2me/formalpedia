-- Prove2me | solution 1 for LucknerPhilpott2026.first_brier_tus_prime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T18:28:04.14882+00:00
-- url     : https://prove2.me/submissions/bb4addf1-80e3-452f-a7a9-1ad80e7df8ff

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Std.Data.TreeSet.Lemmas

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP


namespace Richstein.Pratt

/-- The candidate, its Lucas witness and the prime powers in its factorization of `p - 1`.
A prime may appear in more than one pair. Each exponent must be positive. -/
structure Row where
  p : Nat
  witness : Nat
  factors : List (Nat × Nat)

abbrev PrimeSet := Std.TreeSet Nat

/-- The invariant carried between batches. -/
def Certified (prior : PrimeSet) : Prop :=
  ∀ p ∈ prior, Nat.Prime p

/-- The initial certified set. -/
def seed : PrimeSet := (∅ : PrimeSet).insert 2

theorem seed_certified : Certified seed := by
  intro p hp
  rw [seed, Std.TreeSet.mem_insert] at hp
  rcases hp with h | h
  · rw [← Nat.compare_eq_eq.mp h]
    exact Nat.prime_two
  · exact (Std.TreeSet.not_mem_emptyc h).elim

private def powModLoop (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, e, a, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 0 then acc else acc * a % m
      powModLoop m fuel (e / 2) (a * a % m) acc'

/-- Modular exponentiation by repeated squaring, reducing each multiplication modulo `m`. -/
def powMod (a e m : Nat) : Nat :=
  powModLoop m (e.log2 + 1) e (a % m) (1 % m)

private theorem powModLoop_spec (m fuel e a acc : Nat)
    (hfuel : e < 2 ^ fuel) (hacc : acc % m = acc) :
    powModLoop m fuel e a acc = (acc * a ^ e) % m := by
  induction fuel generalizing e a acc with
  | zero =>
    have he : e = 0 := by simpa using hfuel
    simpa [powModLoop, he] using hacc.symm
  | succ fuel ih =>
    rw [powModLoop]
    by_cases he : e = 0
    · simpa [he] using hacc.symm
    rw [if_neg he]
    have hhalf : e / 2 < 2 ^ fuel := by
      rwa [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← Nat.pow_succ]
    have hsquare : ((a * a % m : Nat) : ZMod m) ^ (e / 2) =
        (a : ZMod m) ^ (2 * (e / 2)) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, pow_mul, pow_two]
    have hcast : ((if e % 2 = 0 then acc else acc * a % m : Nat) : ZMod m) *
        ((a * a % m : Nat) : ZMod m) ^ (e / 2) = (acc : ZMod m) * (a : ZMod m) ^ e := by
      rw [hsquare]
      split
      · congr 1
        have : 2 * (e / 2) = e := by omega
        rw [this]
      · rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ']
        have : 2 * (e / 2) + 1 = e := by omega
        rw [this]
    rw [ih _ _ _ hhalf]
    · apply (ZMod.natCast_eq_natCast_iff' _ _ m).1
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    · split <;> simp [hacc]

theorem powMod_spec (a e m : Nat) : powMod a e m = a ^ e % m := by
  have hfuel : e < 2 ^ (e.log2 + 1) := by
    by_cases he : e = 0
    · simp [he]
    · exact (Nat.log2_lt he).mp (Nat.lt_succ_self _)
  rw [powMod, powModLoop_spec _ _ _ _ _ hfuel (Nat.mod_mod _ _)]
  apply (ZMod.natCast_eq_natCast_iff' _ _ m).1
  simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_one, one_mul]

private def factorProduct : List (Nat × Nat) → Nat
  | [] => 1
  | (r, e) :: fs => r ^ e * factorProduct fs

private theorem factor_of_prime_dvd_product {r : Nat} (hr : r.Prime)
    {fs : List (Nat × Nat)} (hfs : ∀ f ∈ fs, f.1.Prime) (hd : r ∣ factorProduct fs) :
    ∃ f ∈ fs, f.1 = r := by
  induction fs with
  | nil => exact (hr.not_dvd_one hd).elim
  | cons f fs ih =>
    rcases hr.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, (Nat.prime_eq_prime_of_dvd_pow hr
        (hfs f List.mem_cons_self) h).symm⟩
    · obtain ⟨g, hg, hgr⟩ := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) h
      exact ⟨g, List.mem_cons_of_mem _ hg, hgr⟩

/-- Check one row using only the given set of previously certified primes. -/
def checkRow (prior : PrimeSet) (row : Row) : Bool :=
  let n := row.p - 1
  let maxExp := n.log2
  (1 < row.p) &&
    row.factors.all (fun (r, e) => prior.contains r && (0 < e) && (e ≤ maxExp)) &&
    (factorProduct row.factors == n) &&
    (powMod row.witness n row.p == 1) &&
    row.factors.all (fun (r, _) => powMod row.witness (n / r) row.p != 1)

theorem row_prime {prior : PrimeSet} (hprior : Certified prior) {row : Row}
    (h : checkRow prior row = true) : row.p.Prime := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hp, hknown⟩, hprod⟩, hfull⟩, hproper⟩ := h
  have hp1 : 1 % row.p = 1 := Nat.mod_eq_of_lt hp
  have hprime (f : Nat × Nat) (hf : f ∈ row.factors) : f.1.Prime :=
    hprior _ (Std.TreeSet.contains_iff_mem.mp (hknown f hf).1.1)
  have hmod (e : Nat) : (row.witness : ZMod row.p) ^ e = 1 ↔
      powMod row.witness e row.p = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one, ← powMod_spec, hp1] using
      ZMod.natCast_eq_natCast_iff' (row.witness ^ e) 1 row.p
  apply lucas_primality row.p (row.witness : ZMod row.p) ((hmod _).mpr hfull)
  intro r hr hdiv
  rw [← hprod] at hdiv
  obtain ⟨f, hf, rfl⟩ := factor_of_prime_dvd_product hr hprime hdiv
  exact fun h => hproper f hf ((hmod _).mp h)

/-- Each row in a batch uses the same prior set. -/
def checkBatch (prior : PrimeSet) (rows : List Row) : Bool :=
  rows.all (checkRow prior)

/-- Extract the primality of a candidate appearing in an accepted batch. -/
theorem batch_prime {prior : PrimeSet} (hprior : Certified prior) {rows : List Row}
    (h : checkBatch prior rows = true) {q : Nat} (hq : q ∈ rows.map Row.p) : q.Prime := by
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hq
  exact row_prime hprior (List.all_eq_true.mp h row hr)

/-- Insert the candidates from `rows`. Use `extend_certified` with the batch check
before relying on the result's primality invariant. Only dependency batches need to be inserted. -/
def extend (prior : PrimeSet) (rows : List Row) : PrimeSet :=
  prior.insertMany (rows.map Row.p)

theorem extend_certified {prior : PrimeSet} (hprior : Certified prior) {rows : List Row}
    (h : checkBatch prior rows = true) : Certified (extend prior rows) := by
  intro q hq
  rw [extend, Std.TreeSet.mem_insertMany_list] at hq
  exact hq.elim (hprior q) (fun hq => batch_prime hprior h (List.contains_iff_mem.mp hq))

end Richstein.Pratt

namespace BrierPrime
open Richstein.Pratt

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def batch1 : List Row := [⟨3, 2, [(2, 1)]⟩]
private theorem check1 : checkBatch seed batch1 = true := by decide +kernel
private def prior1 : PrimeSet := extend seed batch1
private theorem certified1 : Certified prior1 := extend_certified seed_certified check1

private def batch2 : List Row := [⟨5, 2, [(2, 2)]⟩]
private theorem check2 : checkBatch prior1 batch2 = true := by decide +kernel
private def prior2 : PrimeSet := extend prior1 batch2
private theorem certified2 : Certified prior2 := extend_certified certified1 check2

private def batch3 : List Row := [⟨11, 2, [(2, 1), (5, 1)]⟩]
private theorem check3 : checkBatch prior2 batch3 = true := by decide +kernel
private def prior3 : PrimeSet := extend prior2 batch3
private theorem certified3 : Certified prior3 := extend_certified certified2 check3

private def batch4 : List Row := [⟨13, 2, [(2, 2), (3, 1)]⟩]
private theorem check4 : checkBatch prior3 batch4 = true := by decide +kernel
private def prior4 : PrimeSet := extend prior3 batch4
private theorem certified4 : Certified prior4 := extend_certified certified3 check4

private def batch5 : List Row := [⟨17, 3, [(2, 4)]⟩]
private theorem check5 : checkBatch prior4 batch5 = true := by decide +kernel
private def prior5 : PrimeSet := extend prior4 batch5
private theorem certified5 : Certified prior5 := extend_certified certified4 check5

private def batch6 : List Row := [⟨23, 5, [(2, 1), (11, 1)]⟩]
private theorem check6 : checkBatch prior5 batch6 = true := by decide +kernel
private def prior6 : PrimeSet := extend prior5 batch6
private theorem certified6 : Certified prior6 := extend_certified certified5 check6

private def batch7 : List Row := [⟨53, 2, [(2, 2), (13, 1)]⟩]
private theorem check7 : checkBatch prior6 batch7 = true := by decide +kernel
private def prior7 : PrimeSet := extend prior6 batch7
private theorem certified7 : Certified prior7 := extend_certified certified6 check7

private def batch8 : List Row := [⟨137, 3, [(2, 3), (17, 1)]⟩]
private theorem check8 : checkBatch prior7 batch8 = true := by decide +kernel
private def prior8 : PrimeSet := extend prior7 batch8
private theorem certified8 : Certified prior8 := extend_certified certified7 check8

private def batch9 : List Row := [⟨461, 2, [(2, 2), (5, 1), (23, 1)]⟩]
private theorem check9 : checkBatch prior8 batch9 = true := by decide +kernel
private def prior9 : PrimeSet := extend prior8 batch9
private theorem certified9 : Certified prior9 := extend_certified certified8 check9

private def batch10 : List Row := [⟨2741, 2, [(2, 2), (5, 1), (137, 1)]⟩]
private theorem check10 : checkBatch prior9 batch10 = true := by decide +kernel
private def prior10 : PrimeSet := extend prior9 batch10
private theorem certified10 : Certified prior10 := extend_certified certified9 check10

private def batch11 : List Row := [⟨2767, 3, [(2, 1), (3, 1), (461, 1)]⟩]
private theorem check11 : checkBatch prior10 batch11 = true := by decide +kernel
private def prior11 : PrimeSet := extend prior10 batch11
private theorem certified11 : Certified prior11 := extend_certified certified10 check11

private def batch12 : List Row := [⟨9221, 2, [(2, 2), (5, 1), (461, 1)]⟩]
private theorem check12 : checkBatch prior11 batch12 = true := by decide +kernel
private def prior12 : PrimeSet := extend prior11 batch12
private theorem certified12 : Certified prior12 := extend_certified certified11 check12

private def batch13 : List Row := [⟨16603, 2, [(2, 1), (3, 1), (2767, 1)]⟩]
private theorem check13 : checkBatch prior12 batch13 = true := by decide +kernel
private def prior13 : PrimeSet := extend prior12 batch13
private theorem certified13 : Certified prior13 := extend_certified certified12 check13

private def batch14 : List Row := [⟨871639, 3, [(2, 1), (3, 1), (53, 1), (2741, 1)]⟩]
private theorem check14 : checkBatch prior13 batch14 = true := by decide +kernel
private def prior14 : PrimeSet := extend prior13 batch14
private theorem certified14 : Certified prior14 := extend_certified certified13 check14

private def batch15 : List Row := [⟨1067557388680457, 3, [(2, 3), (9221, 1), (16603, 1), (871639, 1)]⟩]
private theorem check15 : checkBatch prior14 batch15 = true := by decide +kernel
private def prior15 : PrimeSet := extend prior14 batch15
private theorem certified15 : Certified prior15 := extend_certified certified14 check15

private def batch16 : List Row := [⟨38432065992496453, 5, [(2, 2), (3, 2), (1067557388680457, 1)]⟩]
private theorem check16 : checkBatch prior15 batch16 = true := by decide +kernel
private theorem leafPrime : Nat.Prime 38432065992496453 := batch_prime certified15 check16 (by decide)

private theorem ecpp1 : Nat.Prime 69485314290895264974326224699 :=
  Hex.ECPP.compact_sound 69485314290895264974326224699 0
    65523306298386088696615723187 34167317891670051355758570710 38432065992496453 leafPrime (by decide +kernel)

private theorem ecpp2 : Nat.Prime 175589389213092357721878211974607 :=
  Hex.ECPP.compact_sound 175589389213092357721878211974607 0
    6143954353329885661433758693772 41478469359714586534107996730107 69485314290895264974326224699 ecpp1 (by decide +kernel)

private theorem ecpp3 : Nat.Prime 446420251763951808149684575272091394885201106139 :=
  Hex.ECPP.compact_sound 446420251763951808149684575272091394885201106139 0
    151848872948526163380577781170349895084560770406 416235403206596813594277605014208181005811952474 175589389213092357721878211974607 ecpp2 (by decide +kernel)

private theorem ecpp4 : Nat.Prime 22639653507022084455077348647424253119025511874545113408361 :=
  Hex.ECPP.compact_sound 22639653507022084455077348647424253119025511874545113408361 18025832140596075833576605494126407373979902965788404861885
    7688037258887773608873667850656027968456234220474513989702 9917967966173350441653242280641238456019183861062392361898 446420251763951808149684575272091394885201106139 ecpp3 (by decide +kernel)

private theorem ecpp5 : Nat.Prime 2442115413816017755052010624327247911590372576437479619950873221205097 :=
  Hex.ECPP.compact_sound 2442115413816017755052010624327247911590372576437479619950873221205097 0
    2396622726185117505824395258111692484304605152218457494975169428065140 2034104629883555942949222973841036943933039416333120638303127414442631 22639653507022084455077348647424253119025511874545113408361 ecpp4 (by decide +kernel)

private theorem ecpp6 : Nat.Prime 281749297407367784418105517739258918826574719421804060357781086110146845573 :=
  Hex.ECPP.compact_sound 281749297407367784418105517739258918826574719421804060357781086110146845573 0
    173646650967171791191846849833903823474893856303582608604662081292273136817 216025893632213961542444697211757515748215933494723690187468018416712275829 2442115413816017755052010624327247911590372576437479619950873221205097 ecpp5 (by decide +kernel)

private theorem ecpp7 : Nat.Prime 9696795392293742986176149068299359696867335693515574311088641868331515798958946421 :=
  Hex.ECPP.compact_sound 9696795392293742986176149068299359696867335693515574311088641868331515798958946421 0
    3755547262438890435651343270863893979593774323626188387842406651593976271785201877 7851506232139293761279256431366792617844153139052831502839817122468385921761663255 281749297407367784418105517739258918826574719421804060357781086110146845573 ecpp6 (by decide +kernel)

private theorem ecpp8 : Nat.Prime 69410124633954502167151324665527809370589108263275335682312032765328834186494028844549584957 :=
  Hex.ECPP.compact_sound 69410124633954502167151324665527809370589108263275335682312032765328834186494028844549584957 26404033957125099563186240100947185987961714818430556283516120853036439041037942271191104848
    47359248272095385176596708954117711432025480795358388024378107248323708234236633653996645428 7600796980436024370702920559583967661185678418908258064001685910001229555444334855203072306 9696795392293742986176149068299359696867335693515574311088641868331515798958946421 ecpp7 (by decide +kernel)

private theorem ecpp9 : Nat.Prime 226762877179129358580083377682279353213714616696423392276282570145328993692730310569066483640991 :=
  Hex.ECPP.compact_sound 226762877179129358580083377682279353213714616696423392276282570145328993692730310569066483640991 141514206813719339865174476178593700918625863625779546522682463312111620905425386545635459489649
    72837663801259106485876669581187921482044656560152945525103733048851138805489178893742742134756 130175927749853867394544799597172865475000440267441745997095611582466402998760709950617376610491 69410124633954502167151324665527809370589108263275335682312032765328834186494028844549584957 ecpp8 (by decide +kernel)

private theorem ecpp10 : Nat.Prime 680288631537388075740250133046838059641143850090815105721601847952710305915563103215892941316391 :=
  Hex.ECPP.compact_sound 680288631537388075740250133046838059641143850090815105721601847952710305915563103215892941316391 277117981856395770405913641926245826920088096873800305783406960294618009511443787926519167801397
    473801837363095977470992893465323398470122021769368499897782070166132829942114362036326456806192 229939943147796804162395845045784257107477132504920717065512952209712370073589477435468589516892 226762877179129358580083377682279353213714616696423392276282570145328993692730310569066483640991 ecpp9 (by decide +kernel)

private theorem ecpp11 : Nat.Prime 33483806444270241087935111548565369295537100301470150543961779065907059752463199480318907393570579447 :=
  Hex.ECPP.compact_sound 33483806444270241087935111548565369295537100301470150543961779065907059752463199480318907393570579447 32461329884563931049969403111735480916338028477476916180148146650726480626070768861167265932403828028
    31456035093303912557815161022313443249809466173111667484302915000666049291095084386017375493395222601 22354414565724986439196634671286616345811348184884214806262659610810641082536510440355709264302919074 680288631537388075740250133046838059641143850090815105721601847952710305915563103215892941316391 ecpp10 (by decide +kernel)

private theorem ecpp12 : Nat.Prime 40682824829788342921841160531506923694077576866286234159499619342169276930705553055201335904228142261483 :=
  Hex.ECPP.compact_sound 40682824829788342921841160531506923694077576866286234159499619342169276930705553055201335904228142261483 40682824829788342921841160531506923694077576866286234159499619342169276930705553055201335904224751166699
    14954662514731081840914234046273439304460831653424085062086842426313531904090968355533459274010122189737 15902593489968671821782753391309762206314275243238790807008681214202479101384467021366062207358348163796 33483806444270241087935111548565369295537100301470150543961779065907059752463199480318907393570579447 ecpp11 (by decide +kernel)

private theorem ecpp13 : Nat.Prime 1202747033267862570141312069953470692091709482474886224566398577533027711198842996142534400270508165715293691 :=
  Hex.ECPP.compact_sound 1202747033267862570141312069953470692091709482474886224566398577533027711198842996142534400270508165715293691 1202747033267862570141312069953470692091709482474886224566398577533027711198842996142534400270505812855453179
    775507849450499673381566247206628314963359741823032823907251721396462263873013894911742393935348449075455450 344485494497037344562942793219088357620213909652416247309416324805543885304385104436981524008466599696645160 40682824829788342921841160531506923694077576866286234159499619342169276930705553055201335904228142261483 ecpp12 (by decide +kernel)

private theorem ecpp14 : Nat.Prime 4839989255447406423072973933534677114896712833991610274766505448572643127570138166545354449503960916226068164538278699 :=
  Hex.ECPP.compact_sound 4839989255447406423072973933534677114896712833991610274766505448572643127570138166545354449503960916226068164538278699 4839989255447406423072973933534677114896712833991610274766505448572643127570138166545354449503960913877790208978854699
    4745773471738516316955495707330448357827082626085869686927423611958312130561290606320459262515380827867743834922819348 3820593138643033118466630626276912078000691996711804596803942039375705380087930177652732806441528688297445367209052883 1202747033267862570141312069953470692091709482474886224566398577533027711198842996142534400270508165715293691 ecpp13 (by decide +kernel)

private theorem ecpp15 : Nat.Prime 2336384728093818545137715302857600448342490418267325694301003271212351632136612051086388742813768192631375800559309472695602249 :=
  Hex.ECPP.compact_sound 2336384728093818545137715302857600448342490418267325694301003271212351632136612051086388742813768192631375800559309472695602249 0
    1124193828010068911849851120246484342367820375738903812943628206973467200182798550551028555086716126759092303434465270965162996 491028622539176004481324857281976069890822450315615450229965218422681219581241881539763434110251502429605688726472067754988601 4839989255447406423072973933534677114896712833991610274766505448572643127570138166545354449503960916226068164538278699 ecpp14 (by decide +kernel)

private theorem ecpp16 : Nat.Prime 774972169630552912602237794295544741699528985696522380525368193007843953495882992866852338927881237475577455990518043195213309812353969 :=
  Hex.ECPP.compact_sound 774972169630552912602237794295544741699528985696522380525368193007843953495882992866852338927881237475577455990518043195213309812353969 380023939068170213911796415953632152152208291064416309144890340677282520730534871743622951448864744904772774300900821859995270203233449
    388055646126256488621485238217498783220502509812075632036709329217625211219616519581520137045819296189824538527282160735276315249432854 370064675975387304359210720219854632796160223766598397813998369641425781551110729201848302801790290007550306601761854241701252714431200 2336384728093818545137715302857600448342490418267325694301003271212351632136612051086388742813768192631375800559309472695602249 ecpp15 (by decide +kernel)

private theorem ecpp17 : Nat.Prime 1549944339261105825204475588591089483399057971393044761050736386015766107859385400196149298445725981137142437671302377495374758491015107 :=
  Hex.ECPP.compact_sound 1549944339261105825204475588591089483399057971393044761050736386015766107859385400196149298445725981137142437671302377495374758491015107 1549944339261105825204475588591089483399057971393044761050736386015766107859385400196149298445725981137142437671302377495374758340487107
    263627915284134097801606666382868810506107535601350924533352837429208804875181226023306193108218262557419466598033961363958653685719729 156937259816111128217848352684478971934482432605585492928920767395640416110090802303573807620197885373163517648349289591381447829876214 774972169630552912602237794295544741699528985696522380525368193007843953495882992866852338927881237475577455990518043195213309812353969 ecpp16 (by decide +kernel)

private theorem ecpp18 : Nat.Prime 11939221245328298171550075458917162290622943553640623794373822381479441024110982077932762096079708192333239719602498611135957673315065156773 :=
  Hex.ECPP.compact_sound 11939221245328298171550075458917162290622943553640623794373822381479441024110982077932762096079708192333239719602498611135957673315065156773 6765191140273151934974962199177592487453252546127222456611900374761594435820222700001319377349883452610317287394125518854321519554667647885
    3308251185720172390770262309400880750163292926481732322973754810947341123422940327623313386671562606950308324637526670054789993380820906426 11699425445693898148362368111374336995274601014387675833549031120014375093627344663775076425499673548007578836643937020432958780413656007980 1549944339261105825204475588591089483399057971393044761050736386015766107859385400196149298445725981137142437671302377495374758491015107 ecpp17 (by decide +kernel)

theorem prime : Nat.Prime (1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * 11 + 292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783) := ecpp18

end BrierPrime

open LucknerPhilpott2026

namespace LP

abbrev A1 : ℕ := 124703827160493827160493827160493827160493827160493827035790
abbrev P1 : List ℕ := [2, 5, 3, 7, 11, 101, 73, 137, 37, 13, 333667, 19, 52579, 757,
  440334654777631, 70541929, 14175966169]
abbrev PS : List ℕ := [3, 5, 17, 257, 65537, 641, 6700417]
abbrev PR : List ℕ := [3, 7, 31, 11, 151, 631, 23311, 18837001, 41, 61681, 4278255361, 414721,
  44479210368001, 331, 61, 1321]

theorem composite_of_dvd {N p : ℕ} (hp : 2 ≤ p) (hpN : p < N) (hd : p ∣ N) : IsComposite N :=
  ⟨by omega, Nat.not_prime_of_dvd_of_lt hd hp hpN⟩

theorem P1_facts : ∀ p ∈ P1, p ∣ A1 ∧ 2 ≤ p ∧ p < 10 ^ 15 := by decide

theorem pow_add_216 (j : ℕ) (hj : 1 ≤ j) : 10 ^ (j + 216) ≡ 10 ^ j [MOD A1] := by
  obtain ⟨u, hu⟩ : ∃ u, 10 ^ 216 = u + 1 := ⟨10 ^ 216 - 1, by
    have := Nat.one_le_pow 216 10 (by norm_num); omega⟩
  have hQ : A1 / 10 ∣ u := by
    have h : A1 / 10 ∣ 10 ^ 216 - 1 := by decide
    rw [hu] at h; simpa using h
  have h10 : 10 ∣ 10 ^ j := dvd_pow_self 10 (by omega)
  have hA : A1 ∣ 10 ^ j * u := by
    have := mul_dvd_mul h10 hQ
    rwa [show 10 * (A1 / 10) = A1 by decide] at this
  have e : 10 ^ (j + 216) = 10 ^ j + 10 ^ j * u := by rw [pow_add, hu]; ring
  rw [e]
  exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hA)).symm

theorem pow_reduce (d : ℕ) (hd : 1 ≤ d) :
    ∃ t, 1 ≤ t ∧ t ≤ 216 ∧ 10 ^ d ≡ 10 ^ t [MOD A1] := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h : d ≤ 216
    · exact ⟨d, hd, h, rfl⟩
    · obtain ⟨t, ht1, ht2, hpow⟩ := ih (d - 216) (by omega) (by omega)
      refine ⟨t, ht1, ht2, ?_⟩
      have := pow_add_216 (d - 216) (by omega)
      rw [show d - 216 + 216 = d by omega] at this
      exact this.trans hpow

def crit1 (B : ℕ) : Bool :=
  (List.range' 1 216).all fun t => (List.range 10).all fun c =>
    P1.any fun p => (B * 10 ^ t + c) % p == 0

def crit2 (B : ℕ) : Bool :=
  (List.range 10).all fun c => c == 3 || P1.any fun p => (B - 3 + c) % p == 0

theorem x_mod (A B m p : ℕ) (hp : p ∣ A) : A * m + B ≡ B [MOD p] := by
  have : A * m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hp m)
  simpa using this.add_right B

/-- `[0,∞)`-translated unit sensitivity of `A m + B`, from Criteria (1) and (2). -/
theorem tus_gen (A B : ℕ) (hA1 : A1 ∣ A) (hA10 : A % 10 = 0) (hB10 : B % 10 = 3)
    (hB : 10 ^ 15 < B) (h1 : crit1 B = true) (h2 : crit2 B = true) (m d : ℕ) :
    IsTranslatedUnitSensitive d (A * m + B) := by
  refine ⟨by omega, fun c hc hne => ?_⟩
  have hx10 : (A * m + B) % 10 = 3 := by
    rw [Nat.add_mod, Nat.mul_mod, hA10, hB10]; simp
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ht : translate 0 c (A * m + B) = A * m + B - 3 + c := by
      simp only [translate, pow_zero, mul_one, hx10]
    have hc3 : c ≠ 3 := by intro h; subst h; apply hne; rw [ht]; omega
    have hcheck := List.all_eq_true.1 h2 c (List.mem_range.2 hc)
    simp only [Bool.or_eq_true, beq_iff_eq, hc3, false_or, List.any_eq_true] at hcheck
    obtain ⟨p, hp, hp0⟩ := hcheck
    obtain ⟨hpA, hp2, hp15⟩ := P1_facts p hp
    rw [ht]
    refine composite_of_dvd hp2 (by omega) ?_
    have h1 := x_mod A B m p (hpA.trans hA1)
    have hB3 : 3 ≤ B := by omega
    have hx3 : 3 ≤ A * m + B := by omega
    have h2' : A * m + B - 3 + c ≡ B - 3 + c [MOD p] := by
      have : A * m + B - 3 + 3 ≡ B - 3 + 3 [MOD p] := by
        rw [Nat.sub_add_cancel hx3, Nat.sub_add_cancel hB3]; exact h1
      exact (Nat.ModEq.add_right_cancel' 3 this).add_right c
    exact Nat.modEq_zero_iff_dvd.1 (h2'.trans (Nat.modEq_zero_iff_dvd.2
      (Nat.dvd_of_mod_eq_zero hp0)))
  · have ht : translate d c (A * m + B) = (A * m + B) * 10 ^ d + c := by
      have : (A * m + B) * 10 ^ d % 10 = 0 :=
        Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (dvd_pow_self 10 (by omega)) _)
      simp only [translate, this, Nat.sub_zero]
    obtain ⟨t, ht1, ht2, hpow⟩ := pow_reduce d hd
    have hcheck := List.all_eq_true.1 h1 t (List.mem_range'_1.2 ⟨ht1, by omega⟩)
    have hcheck2 := List.all_eq_true.1 hcheck c (List.mem_range.2 hc)
    simp only [List.any_eq_true, beq_iff_eq] at hcheck2
    obtain ⟨p, hp, hp0⟩ := hcheck2
    obtain ⟨hpA, hp2, hp15⟩ := P1_facts p hp
    rw [ht]
    have hbig : p < (A * m + B) * 10 ^ d + c := by
      have : B ≤ (A * m + B) * 10 ^ d := le_trans (Nat.le_add_left B (A * m))
        (Nat.le_mul_of_pos_right _ (by positivity))
      omega
    refine composite_of_dvd hp2 hbig ?_
    have h1' : (A * m + B) * 10 ^ d + c ≡ B * 10 ^ t + c [MOD p] :=
      ((x_mod A B m p (hpA.trans hA1)).mul (hpow.of_dvd hpA)).add_right c
    exact Nat.modEq_zero_iff_dvd.1 (h1'.trans (Nat.modEq_zero_iff_dvd.2
      (Nat.dvd_of_mod_eq_zero hp0)))

/-! ### Base-2 coverings -/

theorem pow_period {U m : ℕ} (h : 2 ^ U % m = 1 % m) (n : ℕ) : 2 ^ n ≡ 2 ^ (n % U) [MOD m] := by
  have h' : (2 ^ U) ^ (n / U) ≡ 1 ^ (n / U) [MOD m] := Nat.ModEq.pow _ h
  rw [one_pow] at h'
  have := h'.mul_right (2 ^ (n % U))
  rwa [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this

/-- Sierpiński table: for each `t < L`, some prime `p` of the list divides `B·2^t + 1`. -/
def critS (B L : ℕ) (Ps : List ℕ) : Bool :=
  (List.range L).all fun t => Ps.any fun p => (B * 2 ^ t + 1) % p == 0

/-- Riesel table: for each `t < L`, some prime `p` of the list has `B·2^t ≡ 1 (mod p)`. -/
def critR (B L : ℕ) (Ps : List ℕ) : Bool :=
  (List.range L).all fun t => Ps.any fun p => (B * 2 ^ t) % p == 1 % p

theorem sierp_gen (A B L : ℕ) (Ps : List ℕ) (hL : 0 < L)
    (hP : ∀ p ∈ Ps, p ∣ A ∧ 2 ≤ p ∧ p < B ∧ 2 ^ L % p = 1 % p)
    (hc : critS B L Ps = true) (m n : ℕ) : IsComposite ((A * m + B) * 2 ^ n + 1) := by
  have hcheck := List.all_eq_true.1 hc (n % L) (List.mem_range.2 (Nat.mod_lt _ hL))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hpA, hp2, hpB, hper⟩ := hP p hp
  have hbig : p < (A * m + B) * 2 ^ n + 1 := by
    have : B ≤ (A * m + B) * 2 ^ n := le_trans (Nat.le_add_left B (A * m))
      (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  refine composite_of_dvd hp2 hbig ?_
  have h1 : (A * m + B) * 2 ^ n + 1 ≡ B * 2 ^ (n % L) + 1 [MOD p] :=
    ((x_mod A B m p hpA).mul (pow_period hper n)).add_right 1
  exact Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hp0)))

theorem riesel_gen (A B L : ℕ) (Ps : List ℕ) (hL : 0 < L)
    (hP : ∀ p ∈ Ps, p ∣ A ∧ 2 ≤ p ∧ p + 1 < B ∧ 2 ^ L % p = 1 % p)
    (hc : critR B L Ps = true) (m n : ℕ) : IsComposite ((A * m + B) * 2 ^ n - 1) := by
  have hcheck := List.all_eq_true.1 hc (n % L) (List.mem_range.2 (Nat.mod_lt _ hL))
  simp only [List.any_eq_true, beq_iff_eq] at hcheck
  obtain ⟨p, hp, hp0⟩ := hcheck
  obtain ⟨hpA, hp2, hpB, hper⟩ := hP p hp
  have hge : B ≤ (A * m + B) * 2 ^ n := le_trans (Nat.le_add_left B (A * m))
      (Nat.le_mul_of_pos_right _ (by positivity))
  refine composite_of_dvd hp2 (by omega) ?_
  have h1 : (A * m + B) * 2 ^ n ≡ B * 2 ^ (n % L) [MOD p] :=
    (x_mod A B m p hpA).mul (pow_period hper n)
  have h2 : (A * m + B) * 2 ^ n - 1 + 1 ≡ 0 + 1 [MOD p] := by
    rw [Nat.sub_add_cancel (by omega), zero_add]; exact h1.trans hp0
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' 1 h2)

theorem odd_AP (A B m : ℕ) (hA : 2 ∣ A) (hB : B % 2 = 1) : Odd (A * m + B) := by
  rw [Nat.odd_iff, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hA, hB]; simp

end LP

open LucknerPhilpott2026 LP

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 2000 in
theorem solution :
    Nat.Prime (1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * 11 +
        292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783) ∧
      (∀ d : ℕ, IsTranslatedUnitSensitive d (1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * 11 +
        292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783)) ∧
      IsBrier (1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 * 11 +
        292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783) := by
  refine ⟨BrierPrime.prime, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro d
    exact tus_gen 1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 11 d
  · exact odd_AP 1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783 11 (by decide) (by decide)
  · exact sierp_gen 1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783 64 PS (by decide) (by decide) (by decide) 11
  · exact odd_AP 1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783 11 (by decide) (by decide)
  · exact riesel_gen 1058826054327683637421373901700849013662528837237037593649866983219952824339882555233842344362162520787653763315998320477054896263434901090 292134647723778159914962540207823140335126344033210264225285566059959956372273970360496308095920463669048323126517085888353814417281244783 1440 PR (by decide) (by decide) (by decide) 11
