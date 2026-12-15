-- Prove2me | Definitions.hex_22.hex_b3.Def_NCTSof18
-- name    : NCTSof18
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:46.746488+00:00
-- url     : https://prove2.me/theorems/22b3c741-5b9b-5ed8-9764-a1fb1e8ec38a
-- title:
--   Growth bounds for the halting reduction
-- statement:
--   Polynomial bounds control the string operations and the wrapper around a bounded verifier. These estimates are used to compare the costs of the original computation and the verifier built from it.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Halting/Reduction.lean
--   Companion modules in the same revision include MIPRE.Foundations.Halting.PolyBounded, MIPRE.Foundations.Halting.Bounded, MIPRE.Foundations.Halting.WrapperCost, MIPRE.Foundations.Halting.Strings.

import Mathlib.Tactic.Linarith
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_b9.hex_2c.Def_NCTSof15
import Definitions.hex_06.hex_4e.Def_NCTSof17

/- MIPRE.Foundations.Halting.PolyBounded -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Polynomially bounded functions

The time accounting of the instantiation (`Halting/Wrapper.lean`, `Halting/Compressor.lean`)
composes a dozen explicit cost bounds, each a polynomial in the values it depends on. What the
argument eventually needs is only that the total is bounded by *some* polynomial in the level,
so that it falls under `2 ^ n` above a threshold. `PolyBounded f` records exactly that —
`f n ≤ P.eval n` for some `P : Polynomial ℕ` — with the closure properties that let the
bounds be composed without ever writing the polynomial down:

* constants, the identity, sums, products, powers, `Nat.size`;
* `PolyBounded.comp`: a polynomially bounded function of a polynomially bounded function;
* `PolyBounded.eval`: a fixed polynomial evaluated at a polynomially bounded argument;
* `PolyBounded.mono`: domination by a polynomially bounded function;
* `PolyBounded.exists_le_two_pow`: the threshold, `f n ≤ 2 ^ n` for all `n` above some `n₀`;
  `PolyBounded.exists_le_pow`: a single `λ` with `f n ≤ n ^ λ` for *every* `n ≥ 2`, which is the
  shape `Verifier.IsBounded` asks for.

`PolyCost` and `HasPolyCost` are the same notion for the cost of a program at index `n` on an
input `d`: bounded by `C n · (|d| + 1) ^ k` with `C` polynomially bounded and `k` constant —
exactly what `Decider.TimeBoundAt` asks for, and what the stages of a decider's run compose
into (`PolyCost.add`, `mul`, `poly`, the last being the universal machine's overhead).

The polynomial of a `PolyBounded` function can be extracted (`PolyBounded.choose`) where an
explicit `Polynomial ℕ` is required, as in the `timeBound` field of `PolyTimeFun`.
-/

namespace MIPRE.Cost

open Polynomial

/-- `f` is bounded by a polynomial. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ P : Polynomial ℕ, ∀ n, f n ≤ P.eval n

namespace PolyBounded

theorem const (c : ℕ) : PolyBounded fun _ => c := ⟨C c, fun _ => by simp⟩

theorem id : PolyBounded fun n => n := ⟨X, fun _ => by simp⟩

theorem mono {f g : ℕ → ℕ} (hg : PolyBounded g) (h : ∀ n, f n ≤ g n) : PolyBounded f :=
  let ⟨P, hP⟩ := hg
  ⟨P, fun n => (h n).trans (hP n)⟩

theorem add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => f n + g n :=
  let ⟨P, hP⟩ := hf
  let ⟨Q, hQ⟩ := hg
  ⟨P + Q, fun n => by simp only [eval_add]; exact Nat.add_le_add (hP n) (hQ n)⟩

theorem mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => f n * g n :=
  let ⟨P, hP⟩ := hf
  let ⟨Q, hQ⟩ := hg
  ⟨P * Q, fun n => by simp only [eval_mul]; exact Nat.mul_le_mul (hP n) (hQ n)⟩

theorem pow {f : ℕ → ℕ} (hf : PolyBounded f) (k : ℕ) : PolyBounded fun n => f n ^ k := by
  induction k with
  | zero => exact (const 1).mono fun n => by simp
  | succ k ih => exact (ih.mul hf).mono fun n => by rw [pow_succ]

theorem const_mul {f : ℕ → ℕ} (c : ℕ) (hf : PolyBounded f) : PolyBounded fun n => c * f n :=
  (const c).mul hf

theorem add_const {f : ℕ → ℕ} (hf : PolyBounded f) (c : ℕ) : PolyBounded fun n => f n + c :=
  hf.add (const c)

/-- A fixed polynomial at a polynomially bounded argument. -/
theorem eval (P : Polynomial ℕ) {f : ℕ → ℕ} (hf : PolyBounded f) :
    PolyBounded fun n => P.eval (f n) :=
  let ⟨Q, hQ⟩ := hf
  ⟨P.comp Q, fun n => by rw [eval_comp]; exact polynomial_eval_mono P (hQ n)⟩

/-- A polynomially bounded function of a polynomially bounded argument. Polynomials over `ℕ`
are monotone, so no monotonicity of `g` is needed. -/
theorem comp {g f : ℕ → ℕ} (hg : PolyBounded g) (hf : PolyBounded f) :
    PolyBounded fun n => g (f n) :=
  let ⟨Q, hQ⟩ := hg
  (eval Q hf).mono fun n => hQ (f n)

theorem size : PolyBounded Nat.size :=
  id.mono fun _ => Nat.size_le.2 Nat.lt_two_pow_self

theorem two_mul_add_one : PolyBounded fun n => 2 * n + 1 := (id.const_mul 2).add_const 1

/-- The polynomial of a polynomially bounded function. -/
noncomputable def poly {f : ℕ → ℕ} (hf : PolyBounded f) : Polynomial ℕ := Exists.choose hf

theorem le_poly_eval {f : ℕ → ℕ} (hf : PolyBounded f) (n : ℕ) : f n ≤ hf.poly.eval n :=
  Exists.choose_spec hf n

/-- **The threshold.** A polynomially bounded function is below `2 ^ n` from some `n₀` on. -/
theorem exists_le_two_pow {f : ℕ → ℕ} (hf : PolyBounded f) : ∃ n₀, ∀ n, n₀ ≤ n → f n ≤ 2 ^ n := by
  obtain ⟨P, hP⟩ := hf
  set A := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i with hA
  set D := P.natDegree with hD
  refine ⟨A * (D + 1) ^ (D + 1) + 1, fun n hn => ?_⟩
  have h1 : P.eval n ≤ A * n ^ D := polynomial_eval_le_sum_coeff_mul_pow P (by omega)
  have h2 : A * n ^ D ≤ 2 ^ n := mul_pow_le_two_pow A D n (by omega)
  exact (hP n).trans (h1.trans h2)

/-- **A single exponent for every index.** A polynomially bounded function is below `n ^ λ` for
one `λ` and *all* `n ≥ 2` — the form `Verifier.IsBounded` asks for. -/
theorem exists_le_pow {f : ℕ → ℕ} (hf : PolyBounded f) : ∃ lam, ∀ n, 2 ≤ n → f n ≤ n ^ lam := by
  obtain ⟨P, hP⟩ := hf
  set A := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i with hA
  set D := P.natDegree with hD
  refine ⟨D + A, fun n hn => ?_⟩
  have h1 : P.eval n ≤ A * n ^ D := polynomial_eval_le_sum_coeff_mul_pow P (by omega)
  have h2 : A ≤ 2 ^ A := Nat.le_of_lt Nat.lt_two_pow_self
  have h3 : (2 : ℕ) ^ A ≤ n ^ A := Nat.pow_le_pow_left hn A
  calc f n ≤ A * n ^ D := (hP n).trans h1
    _ ≤ n ^ A * n ^ D := Nat.mul_le_mul_right _ (h2.trans h3)
    _ = n ^ (D + A) := by rw [← pow_add, Nat.add_comm]

end PolyBounded

/-- The size of the binary encoding of `n` is polynomially bounded. -/
theorem polyBounded_esize_nat : PolyBounded fun n => esize n :=
  ((PolyBounded.size.const_mul 4).add_const 1).mono fun n => esize_nat_le n

/-! ## Costs, polynomially bounded in the index and in the input -/

/-- A cost function of an index and an input, bounded by `C n · (|d| + 1) ^ k` with `C`
polynomially bounded and `k` constant. -/
def PolyCost (f : ℕ → Data → ℕ) : Prop :=
  ∃ (C : ℕ → ℕ) (k : ℕ), PolyBounded C ∧ ∀ n d, f n d ≤ C n * (d.size + 1) ^ k

namespace PolyCost

theorem mono {f g : ℕ → Data → ℕ} (hg : PolyCost g) (h : ∀ n d, f n d ≤ g n d) : PolyCost f :=
  let ⟨C, k, hC, hb⟩ := hg
  ⟨C, k, hC, fun n d => (h n d).trans (hb n d)⟩

theorem const (c : ℕ) : PolyCost fun _ _ => c :=
  ⟨fun _ => c, 0, PolyBounded.const c, fun _ d => by simp⟩

theorem ofIndex {g : ℕ → ℕ} (hg : PolyBounded g) : PolyCost fun n _ => g n :=
  ⟨g, 0, hg, fun _ d => by simp⟩

theorem size : PolyCost fun _ d => d.size :=
  ⟨fun _ => 1, 1, PolyBounded.const 1, fun _ d => by simp⟩

theorem add {f g : ℕ → Data → ℕ} (hf : PolyCost f) (hg : PolyCost g) :
    PolyCost fun n d => f n d + g n d := by
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hf
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hg
  refine ⟨fun n => C₁ n + C₂ n, max k₁ k₂, hC₁.add hC₂, fun n d => ?_⟩
  show f n d + g n d ≤ (C₁ n + C₂ n) * (d.size + 1) ^ max k₁ k₂
  have e₁ : (d.size + 1) ^ k₁ ≤ (d.size + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have e₂ : (d.size + 1) ^ k₂ ≤ (d.size + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have b₁ := hb₁ n d
  have b₂ := hb₂ n d
  have m₁ : C₁ n * (d.size + 1) ^ k₁ ≤ C₁ n * (d.size + 1) ^ max k₁ k₂ :=
    Nat.mul_le_mul_left _ e₁
  have m₂ : C₂ n * (d.size + 1) ^ k₂ ≤ C₂ n * (d.size + 1) ^ max k₁ k₂ :=
    Nat.mul_le_mul_left _ e₂
  have hsum : (C₁ n + C₂ n) * (d.size + 1) ^ max k₁ k₂ =
      C₁ n * (d.size + 1) ^ max k₁ k₂ + C₂ n * (d.size + 1) ^ max k₁ k₂ := by ring
  omega

theorem mul {f g : ℕ → Data → ℕ} (hf : PolyCost f) (hg : PolyCost g) :
    PolyCost fun n d => f n d * g n d := by
  obtain ⟨C₁, k₁, hC₁, hb₁⟩ := hf
  obtain ⟨C₂, k₂, hC₂, hb₂⟩ := hg
  refine ⟨fun n => C₁ n * C₂ n, k₁ + k₂, hC₁.mul hC₂, fun n d => ?_⟩
  show f n d * g n d ≤ C₁ n * C₂ n * (d.size + 1) ^ (k₁ + k₂)
  calc f n d * g n d ≤ (C₁ n * (d.size + 1) ^ k₁) * (C₂ n * (d.size + 1) ^ k₂) :=
        Nat.mul_le_mul (hb₁ n d) (hb₂ n d)
    _ = C₁ n * C₂ n * (d.size + 1) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- A fixed polynomial at a polynomially bounded cost: the universal machine's overhead. -/
theorem poly (P : Polynomial ℕ) {f : ℕ → Data → ℕ} (hf : PolyCost f) :
    PolyCost fun n d => P.eval (f n d) := by
  obtain ⟨C, k, hC, hb⟩ := hf
  set A := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i with hA
  set D := P.natDegree with hD
  refine ⟨fun n => A * (C n + 1) ^ D, k * D, ((hC.add_const 1).pow D).const_mul A, fun n d => ?_⟩
  show P.eval (f n d) ≤ A * (C n + 1) ^ D * (d.size + 1) ^ (k * D)
  have h1 : P.eval (f n d) ≤ P.eval (C n * (d.size + 1) ^ k) := polynomial_eval_mono P (hb n d)
  have h2 : P.eval (C n * (d.size + 1) ^ k + 1) ≤ A * (C n * (d.size + 1) ^ k + 1) ^ D :=
    polynomial_eval_le_sum_coeff_mul_pow P (by omega)
  have h3 : P.eval (C n * (d.size + 1) ^ k) ≤ P.eval (C n * (d.size + 1) ^ k + 1) :=
    polynomial_eval_mono P (by omega)
  have h4 : C n * (d.size + 1) ^ k + 1 ≤ (C n + 1) * (d.size + 1) ^ k := by
    have : 1 ≤ (d.size + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h5 : ((C n + 1) * (d.size + 1) ^ k) ^ D = (C n + 1) ^ D * (d.size + 1) ^ (k * D) := by
    rw [mul_pow, ← pow_mul]
  calc P.eval (f n d) ≤ A * (C n * (d.size + 1) ^ k + 1) ^ D := h1.trans (h3.trans h2)
    _ ≤ A * ((C n + 1) * (d.size + 1) ^ k) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 D)
    _ = A * (C n + 1) ^ D * (d.size + 1) ^ (k * D) := by rw [h5]; ring

end PolyCost

/-- A program whose cost at index `n` on input `d` is polynomially bounded: the hypothesis the
deciders of the instantiation carry, and (through `hasPolyCost_iff_exists_isBounded`) what
`λ`-boundedness comes from. -/
def Prog.HasPolyCost (p : Prog) : Prop :=
  ∃ (C : ℕ → ℕ) (k : ℕ), PolyBounded C ∧
    ∀ (n : ℕ) (d : Data), ∃ r t, t ≤ C n * (d.size + 1) ^ k ∧ p.Runs (.cons (encode n) d) r t

/-- A cost bound of the composable shape `PolyCost` is a `HasPolyCost`: the two differ only in
whether the polynomial in the input size is displayed. Cost analyses are assembled in the first
form, where `add`, `mul` and `poly` apply, and consumed in the second. -/
theorem Prog.hasPolyCost_of_polyCost {p : Prog} {B : ℕ → Data → ℕ} (hB : PolyCost B)
    (h : ∀ (n : ℕ) (d : Data), ∃ r t, t ≤ B n d ∧ p.Runs (.cons (encode n) d) r t) :
    p.HasPolyCost := by
  obtain ⟨C, k, hC, hb⟩ := hB
  refine ⟨C, k, hC, fun n d => ?_⟩
  obtain ⟨r, t, ht, hr⟩ := h n d
  exact ⟨r, t, ht.trans (hb n d), hr⟩

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.Bounded -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# From polynomially bounded cost to `λ`-boundedness

`Verifier.IsBounded` (blueprint `def:lambda-bounded`) is the hypothesis every class membership
of the halting reduction carries, and until this file nothing in the repository inhabited it:
every proof of it was conditional on another time bound. This file closes that gap in the
abstract, leaving exactly one thing to supply — that the two programs of the verifier have
polynomially bounded cost (`Prog.HasPolyCost`).

* `Verifier.IsBounded.mono`: `λ`-boundedness is monotone in `λ`. The classes `classA n`,
  `classB n` ask for `IsBounded n` at the level `n` itself, so a verifier bounded at *some* `λ`
  is in them from `λ` on; this is what the thresholds `n₀` of `MIPRE.Halting.Obligations`
  absorb.
* `Decider.timeBoundAt_of_hasPolyCost` and `CL.Sampler.timeBoundAt_of_hasPolyCost`: a cost
  `C n · (|d| + 1) ^ k` with `C` polynomially bounded fits under `n ^ λ · (|d| + 1) ^ λ` for a
  single `λ` and every `n ≥ 2` (`PolyBounded.exists_le_pow`). This is the step that the two
  repairs of `TimeBoundAt` (#57, #61) were about: the bound has to grow with the input, and its
  degree has to be free, or nothing that calls the universal machine can meet it.
* `Verifier.exists_isBounded`: the threshold form, `∃ n₀, ∀ n ≥ n₀, V.IsBounded n`, which is
  what the classes consume.

Nothing here knows about wrappers or descriptions; `Halting/WrapperCost.lean` discharges the
`HasPolyCost` hypotheses for the verifier a string denotes.
-/

namespace MIPRE

open Cost

/-! ## Monotonicity in `λ` -/

namespace Verifier

/-- `λ`-boundedness is monotone in `λ`: every clause of `def:lambda-bounded` weakens as `λ`
grows. Raising `λ` is free, which is what lets a verifier bounded at some fixed `λ` belong to
the classes at every level above it. -/
theorem IsBounded.mono {ℓ : ℕ} {V : Verifier ℓ} {lam lam' : ℕ} (h : V.IsBounded lam)
    (hle : lam ≤ lam') : V.IsBounded lam' := by
  obtain ⟨hmain, hsize⟩ := h
  refine ⟨fun n hn => ?_, hsize.trans hle⟩
  obtain ⟨hdim, hS, hD⟩ := hmain n hn
  have hpow : n ^ lam ≤ n ^ lam' := Nat.pow_le_pow_right (by omega) hle
  exact ⟨hdim.trans hpow, hS.mono hpow hle, hD.mono hpow hle⟩

end Verifier

/-! ## Polynomially bounded cost gives a time bound -/

namespace Cost

/-- A program of polynomially bounded cost meets a single `n ^ λ` time bound at degree `λ`,
for every `n ≥ 2`. The degree and the coefficient are chosen together: `PolyBounded.exists_le_pow`
supplies a `λ` above which the coefficient fits under `n ^ λ`, and the degree of the cost is
absorbed by raising `λ` further. -/
theorem Prog.HasPolyCost.exists_bound {p : Prog} (h : p.HasPolyCost) :
    ∃ lam, ∀ n, 2 ≤ n → ∀ d : Data,
      HaltsWithin p (.cons (encode n) d) (n ^ lam * (d.size + 1) ^ lam) := by
  obtain ⟨C, k, hC, hrun⟩ := h
  obtain ⟨lam₀, hlam₀⟩ := hC.exists_le_pow
  refine ⟨max lam₀ k, fun n hn d => ?_⟩
  obtain ⟨r, t, ht, hrun⟩ := hrun n d
  refine ⟨r, t, ht.trans (Nat.mul_le_mul ?_ ?_), hrun⟩
  · exact (hlam₀ n hn).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact Nat.pow_le_pow_right (by omega) (le_max_right _ _)

end Cost

/-- The decider form of `Prog.HasPolyCost.exists_bound`. -/
theorem Decider.timeBoundAt_of_hasPolyCost {D : Decider} (h : D.prog.HasPolyCost) :
    ∃ lam, ∀ n, 2 ≤ n → D.TimeBoundAt n (n ^ lam) lam := by
  obtain ⟨lam, hlam⟩ := h.exists_bound
  exact ⟨lam, fun n hn d => hlam n hn d⟩

/-- The sampler form of `Prog.HasPolyCost.exists_bound`. -/
theorem CL.Sampler.timeBoundAt_of_hasPolyCost {ℓ : ℕ} {S : CL.Sampler ℓ}
    (h : S.prog.HasPolyCost) : ∃ lam, ∀ n, 2 ≤ n → S.TimeBoundAt n (n ^ lam) lam := by
  obtain ⟨lam, hlam⟩ := h.exists_bound
  exact ⟨lam, fun n hn d => hlam n hn d⟩

/-! ## The converse: a time bound with a polynomially bounded coefficient -/

/-- A uniform time bound whose coefficient is polynomially bounded *is* polynomially bounded
cost. This is the direction `MIPRE.GapCompression` supplies: its `sampler_time` and
`decider_time` fields bound the running times of the compressed verifier by
`bound.eval (n + λ)` at a fixed degree, and `bound.eval (n + λ)` is polynomially bounded in
`n`. -/
theorem Cost.Prog.hasPolyCost_of_bound {p : Prog} {T : ℕ → ℕ} {k : ℕ} (hT : PolyBounded T)
    (h : ∀ (n : ℕ) (d : Data), HaltsWithin p (.cons (encode n) d) (T n * (d.size + 1) ^ k)) :
    p.HasPolyCost :=
  ⟨T, k, hT, fun n d => h n d⟩

/-- The sampler form. -/
theorem CL.Sampler.hasPolyCost_of_timeBound {ℓ : ℕ} {S : CL.Sampler ℓ} {T : ℕ → ℕ} {k : ℕ}
    (hT : PolyBounded T) (h : ∀ n, S.TimeBoundAt n (T n) k) : S.prog.HasPolyCost :=
  Cost.Prog.hasPolyCost_of_bound hT fun n d => h n d

/-! ## `λ`-boundedness of a verifier -/

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- **A verifier whose programs have polynomially bounded cost and whose sampler has
polynomially bounded dimension is `λ`-bounded**, for some `λ`. The three hypotheses are the
three clauses of `def:lambda-bounded`; the fourth, `|𝒱| ≤ λ`, is free, the size of a verifier
being a constant. -/
theorem exists_isBounded_lam (hdim : PolyBounded V.sampler.dim)
    (hS : V.sampler.prog.HasPolyCost) (hD : V.decider.prog.HasPolyCost) :
    ∃ lam, V.IsBounded lam := by
  obtain ⟨lamS, hlamS⟩ := CL.Sampler.timeBoundAt_of_hasPolyCost hS
  obtain ⟨lamD, hlamD⟩ := Decider.timeBoundAt_of_hasPolyCost hD
  obtain ⟨lamdim, hlamdim⟩ := hdim.exists_le_pow
  refine ⟨max (max lamS lamD) (max lamdim V.size), fun n hn => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hlamdim n hn).trans (Nat.pow_le_pow_right (by omega)
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hlamS n hn).mono
      (Nat.pow_le_pow_right (by omega) ((le_max_left _ _).trans (le_max_left _ _)))
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hlamD n hn).mono
      (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans (le_max_left _ _)))
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- **The threshold form**: such a verifier is `n`-bounded at every level `n` from some `n₀` on.
This is the shape the classes `MIPRE.Halting.classA`, `classB` consume, `IsBounded n` being
asked at the level itself. -/
theorem exists_isBounded (hdim : PolyBounded V.sampler.dim)
    (hS : V.sampler.prog.HasPolyCost) (hD : V.decider.prog.HasPolyCost) :
    ∃ n₀, ∀ n, n₀ ≤ n → V.IsBounded n := by
  obtain ⟨lam, hlam⟩ := V.exists_isBounded_lam hdim hS hD
  exact ⟨lam, fun _ hn => hlam.mono hn⟩

end Verifier

end MIPRE

end

/- MIPRE.Foundations.Halting.WrapperCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The running time of the wrapper

`Decider.wrap` reads a string as a decider (`Halting/Wrapper.lean`); this file bounds its
running time. That bound is what makes the verifier a string denotes `λ`-bounded, and so what
makes the classes `MIPRE.Halting.classA`, `classB` inhabited at all: until it, every proof of
`Verifier.IsBounded` in the repository was conditional on another time bound.

The shape throughout is `Cost.Prog.HasPolyCost`: cost at most `C n · (|d| + 1) ^ k` at index
`n` on input `d`, with `C` polynomially bounded and `k` constant — what `Decider.TimeBoundAt`
asks for after `Halting/Bounded.lean`, and what composes (`Cost.PolyCost`). Nothing here is
tight: each stage is bounded by a generous square and the stages are summed, since
`λ`-boundedness quantifies the constants away.

**Everything is proved on arbitrary data.** `TimeBoundAt` quantifies over every input at the
index, well formed or not, so no stage may assume it is handed a question pair:

* `Data.toSpine` and `Prog.lenProgD_runs`: the length program on any datum, walking its right
  spine, not only on a list built by `Data.list`.
* `Prog.wrapCheckEnvN` and `wrapCheckD_cost_of_eq`, `wrapCheckD_cost_of_ne`: one length check,
  which compares `Data.spine` with the sampler's dimension — on `encode l` that is `l.length`,
  and on anything else it is what the program actually computes.
* `Prog.wrapCore_hasPolyCost`: the whole, by the three outcomes — the first check fails, the
  second fails, or both pass and the string's own decider runs through the universal machine.
* `Verifier.ofSamplerDecider_isBounded`: the verifier a pair denotes is `n`-bounded at every
  level from some `n₀` on, by `Verifier.exists_isBounded`.

The hypotheses are exactly three: the sampler's program and the string's decider have
polynomially bounded cost, and the sampler's dimension is polynomially bounded. For a sampler
coming from `MIPRE.GapCompression` all three are its fields, through
`CL.Sampler.hasPolyCost_of_timeBound`.
-/
namespace MIPRE

open Cost

namespace Cost

/-! ## The right spine of a datum -/

namespace Data

/-- The right spine of a datum, as a list: `list (toSpine d) = d`. -/
def toSpine : Data → List Data
  | nil => []
  | cons a b => a :: toSpine b

theorem list_toSpine (d : Data) : list (toSpine d) = d := by
  induction d with
  | nil => rfl
  | cons a b _ ihb => rw [toSpine, list_cons, ihb]

theorem length_toSpine (d : Data) : (toSpine d).length = spine d := by
  induction d with
  | nil => rfl
  | cons a b _ ihb => rw [toSpine, List.length_cons, ihb, spine_cons]

end Data

namespace Prog

open Data

/-- The length program on arbitrary data: it walks the right spine. -/
theorem lenProgD_runs (d : Data) :
    ∃ t ≤ (d.spine + 2) * (d.size + 2 * d.spine + 14),
      lenProg.Runs d (Data.ofNat d.spine) t := by
  obtain ⟨t, ht, hrun⟩ := lenProg_runs (toSpine d)
  rw [length_toSpine] at ht hrun
  rw [list_toSpine] at ht hrun
  exact ⟨t, ht.trans (le_of_eq (by ring)), hrun⟩

/-! ## The stages -/

section Stages

variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ)

/-- The environment the head hands to its continuation. -/
def wrapHeadEnv (n : ℕ) (d : Data) : Env :=
  [Data.ofNat (S.dim n), encode (S.dim n),
    .cons (encode S.prog) (.cons (encode n) (encode CL.Sampler.Query.dimension)),
    encode n, d, .cons (encode n) d]

/-- The quantity whose square bounds the head's cost at index `n`, for a sampler running
within `Cf n · (|d| + 1) ^ kf`: the sizes and running times of the dimension query, its
simulation, and the conversion of the dimension to unary. Explicit, so that the accounting of
the compressor's output can be uniform in its parameters. -/
noncomputable def wrapHeadZ (Cf : ℕ → ℕ) (kf n : ℕ) : ℕ :=
  esize S.prog + esize n + (encode CL.Sampler.Query.dimension : Data).size + esize (S.dim n) +
    Cf n * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ kf +
    U.bound.eval (esize S.prog + (esize n + (encode CL.Sampler.Query.dimension : Data).size + 1) +
      Cf n * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ kf) +
    (Nat.size (S.dim n) + 2) * ((S.dim n + 1) * (4 * S.dim n + 14) + 7 * esize (S.dim n) +
      8 * S.dim n + 90) + 10

/-- `wrapHeadZ` is polynomially bounded in the index when the sampler's cost and dimension
are. -/
theorem polyBounded_wrapHeadZ {Cf : ℕ → ℕ} (hCf : PolyBounded Cf) (kf : ℕ)
    (hdim : PolyBounded S.dim) : PolyBounded fun n => wrapHeadZ U S Cf kf n := by
  set q : Data := encode CL.Sampler.Query.dimension with hq
  have h1 : PolyBounded fun _ : ℕ => esize S.prog := PolyBounded.const _
  have h2 : PolyBounded fun n : ℕ => esize n := polyBounded_esize_nat
  have h3 : PolyBounded fun _ : ℕ => q.size := PolyBounded.const _
  have h4 : PolyBounded fun n : ℕ => esize (S.dim n) := polyBounded_esize_nat.comp hdim
  have h5 : PolyBounded fun n : ℕ => Cf n * (q.size + 1) ^ kf :=
    hCf.mul (PolyBounded.const _)
  have h6 : PolyBounded fun n : ℕ =>
      U.bound.eval (esize S.prog + (esize n + q.size + 1) + Cf n * (q.size + 1) ^ kf) :=
    PolyBounded.eval _ (((h1.add (h2.add_const (q.size + 1))).add h5))
  have h7 : PolyBounded fun n : ℕ => (Nat.size (S.dim n) + 2) *
      ((S.dim n + 1) * (4 * S.dim n + 14) + 7 * esize (S.dim n) + 8 * S.dim n + 90) :=
    ((PolyBounded.size.comp hdim).add_const 2).mul
      ((((hdim.add_const 1).mul ((hdim.const_mul 4).add_const 14)).add
        (h4.const_mul 7)).add ((hdim.const_mul 8).add_const 90))
  exact ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add_const 10

/-- **The head, with explicit constants.** For a sampler running within
`Cf n · (|d| + 1) ^ kf`, the head costs at most `60 · wrapHeadZ n ^ 2` beyond its continuation:
the dimension query runs on a fixed input, and the conversion to unary on the dimension. -/
theorem wrapHead_cost' (Cf : ℕ → ℕ) (kf : ℕ)
    (hf : ∀ (n : ℕ) (d : Data), ∃ r t, t ≤ Cf n * (d.size + 1) ^ kf ∧
      S.prog.Runs (.cons (encode n) d) r t) :
    ∀ (c : Prog) (n : ℕ) (d r : Data) (t : ℕ),
      Eval (wrapHeadEnv S n d) c r t →
        ∃ t', t' ≤ t + 60 * wrapHeadZ U S Cf kf n ^ 2 ∧
          Eval [.cons (encode n) d] (wrapHead U.univ S.prog c) r t' := by
  -- the sampler's own run on the dimension query, bounded uniformly in `n`
  have hdimrun : ∀ n : ℕ,
      ∃ t ≤ Cf n * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ kf,
      S.prog.Runs (.cons (encode n) (encode CL.Sampler.Query.dimension)) (encode (S.dim n)) t := by
    intro n
    obtain ⟨r, t, ht, hrun⟩ := hf n (encode CL.Sampler.Query.dimension)
    obtain ⟨t₀, h₀⟩ := S.runs_dimension n
    obtain ⟨rfl, rfl⟩ := Eval.deterministic hrun h₀
    exact ⟨t, ht, hrun⟩
  -- the unary conversion
  have htu : ∀ m : ℕ, ∃ t ≤ (Nat.size m + 2) * ((m + 1) * (4 * m + 14) + 7 * esize m + 8 * m + 90),
      toUnaryProg.Runs (encode m) (Data.ofNat m) t := fun m => toUnaryProg_runs m
  intro c n d r t hc
  set Z : ℕ := wrapHeadZ U S Cf kf n with hZ
  obtain ⟨t₁, ht₁, h₁⟩ := hdimrun n
  obtain ⟨t₂, ht₂, h₂⟩ := htu (S.dim n)
  obtain ⟨t₃, ht₃, h₃⟩ := U.time_le S.prog (.cons (encode n) (encode CL.Sampler.Query.dimension))
    (encode (S.dim n)) t₁ h₁
  refine ⟨_, ?_, Eval.elim_cons (env := [.cons (encode n) d]) (i := 0) (a := encode n) (b := d)
    (by simp)
    (Eval.let_ (Eval.cons (Eval.const _ _)
        (Eval.cons (Eval.var_of_get (i := 0) (v := encode n) (by simp)) (Eval.const _ _)))
      (Eval.let_ (callVar_eval U.closed (i := 0)
          (v := .cons (encode S.prog) (.cons (encode n) (encode CL.Sampler.Query.dimension)))
          (by simp) h₃)
        (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 0) (v := encode (S.dim n))
            (by simp) h₂) hc)))⟩
  -- the arithmetic: every piece is at most `Z`, and there are fewer than sixty of them
  have hZ1 : 1 ≤ Z := by simp only [hZ, wrapHeadZ]; omega
  have hZsq : Z ≤ Z ^ 2 := Nat.le_self_pow (by norm_num) _
  have e0 : t₁ ≤ Z := ht₁.trans (by simp only [hZ, wrapHeadZ]; omega)
  have e1 : esize S.prog ≤ Z := by simp only [hZ, wrapHeadZ]; omega
  have e2 : esize n ≤ Z := by simp only [hZ, wrapHeadZ]; omega
  have e3 : (encode CL.Sampler.Query.dimension : Data).size ≤ Z := by
    simp only [hZ, wrapHeadZ]; omega
  have e4 : esize (S.dim n) ≤ Z := by simp only [hZ, wrapHeadZ]; omega
  have e5 : t₂ ≤ Z := ht₂.trans (by simp only [hZ, wrapHeadZ]; omega)
  have e6 : t₃ ≤ Z := by
    refine ht₃.trans ?_
    have : esize S.prog + (Data.cons (encode n) (encode CL.Sampler.Query.dimension)).size + t₁ ≤
        esize S.prog + (esize n + (encode CL.Sampler.Query.dimension : Data).size + 1) +
          Cf n * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ kf := by
      have : (Data.cons (encode n) (encode CL.Sampler.Query.dimension)).size =
          esize n + (encode CL.Sampler.Query.dimension : Data).size + 1 := rfl
      omega
    exact (polynomial_eval_mono U.bound this).trans (by simp only [hZ, wrapHeadZ]; omega)
  have hsz : (encode n : Data).size = esize n := rfl
  have hszS : (encode S.prog : Data).size = esize S.prog := rfl
  have hszD : (encode (S.dim n) : Data).size = esize (S.dim n) := rfl
  simp only [Data.size_cons, hsz, hszS, hszD]
  omega

end Stages

/-! ## The length check, on arbitrary data -/

/-- The environment one length check hands to its continuation, parameterized by the spine
length it measured rather than by a bit string: the wrapper is run on malformed inputs too. -/
def wrapCheckEnvN (k m : ℕ) (env : Env) : Env :=
  .nil :: .nil :: encode true :: .cons (Data.ofNat k) (Data.ofNat m) :: Data.ofNat k :: env

/-- A generous bound on the cost of one length check, in the size of the datum tested and the
number it is compared with. -/
def checkCost (E m : ℕ) : ℕ := 60 * (E + m + 30) ^ 2

theorem eq_runB (p q : ℕ) :
    ∃ t ≤ (p + 1) * (2 * p + 2 * q + 23),
      eqBitsProg.Runs (.cons (Data.ofNat p) (Data.ofNat q)) (encode (decide (p = q))) t := by
  obtain ⟨t, ht, h⟩ := eqBitsProg_runs (Data.ofNat p) (Data.ofNat q) []
    ((Data.ofNat p).size + (Data.ofNat q).size) le_rfl
  rw [eqBits_ofNat] at h
  refine ⟨t, ht.trans ?_, h⟩
  rw [Data.spine_ofNat, Data.size_ofNat, Data.size_ofNat]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Every factor appearing in the check's cost is at most three times `E + m + 30`. -/
theorem check_mul_le {E m a b : ℕ} (ha : a ≤ E + m + 30) (hb : b ≤ 3 * (E + m + 30)) :
    a * b ≤ 3 * (E + m + 30) ^ 2 :=
  (Nat.mul_le_mul ha hb).trans (le_of_eq (by ring))

/-- **The check passes.** -/
theorem wrapCheckD_cost_of_eq {i j : ℕ} {c : Prog} {env : Env} {v : Data} {m : ℕ}
    (hi : env.get i = v) (hj : env.get j = Data.ofNat m) (heq : v.spine = m)
    {r : Data} {t : ℕ} (hc : Eval (wrapCheckEnvN m m env) c r t) :
    ∃ t' ≤ t + checkCost v.size m, Eval env (wrapCheck i j c) r t' := by
  obtain ⟨t₁, ht₁, h₁⟩ := lenProgD_runs v
  obtain ⟨t₂, ht₂, h₂⟩ := eq_runB v.spine m
  have hc' : Eval (Data.nil :: Data.nil :: encode (decide (v.spine = m)) ::
      Data.cons (Data.ofNat v.spine) (Data.ofNat m) :: Data.ofNat v.spine :: env) c r t := by
    simpa [wrapCheckEnvN, heq] using hc
  refine ⟨_, ?_, Eval.let_ (callVar_eval lenProg_wellScoped hi h₁)
    (Eval.let_ (Eval.cons
        (Eval.var_of_get (env := Data.ofNat v.spine :: env) (i := 0)
          (v := Data.ofNat v.spine) (by simp))
        (Eval.var_of_get (env := Data.ofNat v.spine :: env) (i := j + 1)
          (v := Data.ofNat m) (by simpa using hj)))
      (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0)
          (v := .cons (Data.ofNat v.spine) (Data.ofNat m)) (by simp) h₂)
        (Eval.elim_cons (i := 0) (a := .nil) (b := .nil)
          (by simp [heq, encode_bool, Data.ofBool]) hc')))⟩
  have hE : v.spine ≤ v.size := Data.spine_le_size v
  have hQ0 : v.size + m + 30 ≤ (v.size + m + 30) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hQ1 : t₁ ≤ 3 * (v.size + m + 30) ^ 2 := ht₁.trans (check_mul_le (by omega) (by omega))
  have hQ2 : t₂ ≤ 3 * (v.size + m + 30) ^ 2 := ht₂.trans (check_mul_le (by omega) (by omega))
  simp only [Data.size_cons, Data.size_ofNat, checkCost]
  omega

/-- **The check fails**, and the whole wrapper rejects. -/
theorem wrapCheckD_cost_of_ne {i j : ℕ} {c : Prog} {env : Env} {v : Data} {m : ℕ}
    (hi : env.get i = v) (hj : env.get j = Data.ofNat m) (hne : v.spine ≠ m) :
    ∃ t' ≤ checkCost v.size m, Eval env (wrapCheck i j c) .nil t' := by
  obtain ⟨t₁, ht₁, h₁⟩ := lenProgD_runs v
  obtain ⟨t₂, ht₂, h₂⟩ := eq_runB v.spine m
  refine ⟨_, ?_, Eval.let_ (callVar_eval lenProg_wellScoped hi h₁)
    (Eval.let_ (Eval.cons
        (Eval.var_of_get (env := Data.ofNat v.spine :: env) (i := 0)
          (v := Data.ofNat v.spine) (by simp))
        (Eval.var_of_get (env := Data.ofNat v.spine :: env) (i := j + 1)
          (v := Data.ofNat m) (by simpa using hj)))
      (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0)
          (v := .cons (Data.ofNat v.spine) (Data.ofNat m)) (by simp) h₂)
        (Eval.elim_nil (i := 0)
          (show Env.get (encode (decide (v.spine = m)) ::
              Data.cons (Data.ofNat v.spine) (Data.ofNat m) ::
              Data.ofNat v.spine :: env) 0 = Data.nil by
            simp [hne, encode_bool, Data.ofBool])
          (Eval.nil _))))⟩
  have hE : v.spine ≤ v.size := Data.spine_le_size v
  have hQ0 : v.size + m + 30 ≤ (v.size + m + 30) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hQ1 : t₁ ≤ 3 * (v.size + m + 30) ^ 2 := ht₁.trans (check_mul_le (by omega) (by omega))
  have hQ2 : t₂ ≤ 3 * (v.size + m + 30) ^ 2 := ht₂.trans (check_mul_le (by omega) (by omega))
  simp only [Data.size_cons, Data.size_ofNat, checkCost]
  omega

/-! ## The prefix -/

section Pre

variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ)

/-- The environment the prefix hands to the first length check, for an input whose tail is
`cons A (cons B C)` — the only shape on which the checks run at all. -/
def wrapPreEnvD (n : ℕ) (A B C : Data) : Env :=
  B :: C :: A :: (Data.cons B C) :: wrapHeadEnv S n (Data.cons A (Data.cons B C))

/-- **The prefix, on every input, with explicit constants.** On a tail of the shape
`cons A (cons B C)` it hands the environment `wrapPreEnvD` to its continuation; on a shorter
tail it rejects outright. Both cost `60 · wrapHeadZ n ^ 2 + 4` beyond the continuation. -/
theorem wrapPre_cost' (Cf : ℕ → ℕ) (kf : ℕ)
    (hf : ∀ (n : ℕ) (d : Data), ∃ r t, t ≤ Cf n * (d.size + 1) ^ kf ∧
      S.prog.Runs (.cons (encode n) d) r t) :
    (∀ (c : Prog) (n : ℕ) (A B C r : Data) (t : ℕ),
        Eval (wrapPreEnvD S n A B C) c r t →
          ∃ t' ≤ t + (60 * wrapHeadZ U S Cf kf n ^ 2 + 4), Eval [.cons (encode n) (.cons A (.cons B C))]
            (wrapPre U.univ S.prog c) r t') ∧
      (∀ (c : Prog) (n : ℕ) (d : Data), d.spine ≤ 1 →
        ∃ t ≤ 60 * wrapHeadZ U S Cf kf n ^ 2 + 4, Eval [.cons (encode n) d] (wrapPre U.univ S.prog c) .nil t) := by
  have hhead := wrapHead_cost' U S Cf kf hf
  refine ⟨fun c n A B C r t hc => ?_, fun c n d hd => ?_⟩
  · obtain ⟨t', ht', h'⟩ := hhead (.elim 4 .nil (.elim 1 .nil c)) n
      (.cons A (.cons B C)) r (t + 1 + 1)
      (Eval.elim_cons (i := 4) (a := A) (b := .cons B C) (by simp [wrapHeadEnv])
        (Eval.elim_cons (i := 1) (a := B) (b := C) (by simp) hc))
    exact ⟨t', by omega, h'⟩
  · -- a tail of spine at most one: the first `elim` finds `nil` at index 4, or the second at 1
    have hrej : ∃ u ≤ 3, Eval (wrapHeadEnv S n d) (.elim 4 .nil (.elim 1 .nil c)) .nil u := by
      match d, hd with
      | .nil, _ =>
        exact ⟨2, by omega,
          Eval.elim_nil (i := 4) (by simp [wrapHeadEnv]) (Eval.nil _)⟩
      | .cons A .nil, _ =>
        exact ⟨3, by omega,
          Eval.elim_cons (i := 4) (a := A) (b := .nil) (by simp [wrapHeadEnv])
            (Eval.elim_nil (i := 1) (by simp) (Eval.nil _))⟩
      | .cons A (.cons B C), h => exact absurd h (by simp)
    obtain ⟨u, hu, hrun⟩ := hrej
    obtain ⟨t', ht', h'⟩ := hhead (.elim 4 .nil (.elim 1 .nil c)) n d .nil u hrun
    exact ⟨t', by omega, h'⟩

end Pre

/-! ## The whole wrapper -/

theorem checkCost_mono {E E' m : ℕ} (h : E ≤ E') : checkCost E m ≤ checkCost E' m :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

section Core

variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ) (dec : Prog)

/-- The wrapper's cost at index `n` on an input of size `s`, when the string's decider runs
within `T` on it: the prefix, the two checks, the copies, and the universal machine on the
string's decider. -/
noncomputable def wrapCoreCost (Cf : ℕ → ℕ) (kf n T s : ℕ) : ℕ :=
  (60 * wrapHeadZ U S Cf kf n ^ 2 + 4) + 2 * checkCost s (S.dim n) +
    (2 * (esize dec + esize n + s + 2) + U.bound.eval (esize dec + (esize n + s + 1) + T)) + 20

/-- **The wrapper halts within an explicit cost on every input**, well formed or not, at an
index `n` at which the string's decider runs within `Td |d|` on every input `d`. -/
theorem wrapCore_cost' (Cf : ℕ → ℕ) (kf : ℕ)
    (hf : ∀ (n : ℕ) (d : Data), ∃ r t, t ≤ Cf n * (d.size + 1) ^ kf ∧
      S.prog.Runs (.cons (encode n) d) r t)
    (n : ℕ) (Td : ℕ → ℕ)
    (hdec : ∀ d : Data, ∃ r t, t ≤ Td d.size ∧ dec.Runs (.cons (encode n) d) r t) (d : Data) :
    ∃ r t, t ≤ wrapCoreCost U S dec Cf kf n (Td d.size) d.size ∧
      (wrapCore U.univ S.prog (encode dec)).Runs (.cons (encode n) d) r t := by
  obtain ⟨hpre, hrej⟩ := wrapPre_cost' U S Cf kf hf
  rcases Nat.lt_or_ge d.spine 2 with hd | hd
  · -- a tail too short for two questions: the prefix rejects
    obtain ⟨t, ht, hrun⟩ := hrej _ n d (by omega)
    exact ⟨.nil, t, by simp only [wrapCoreCost]; omega, hrun⟩
  · -- `d = cons A (cons B C)`
    match d, hd with
    | .cons A (.cons B C), _ =>
      set d : Data := Data.cons A (Data.cons B C) with hdef
      have hA : A.size ≤ d.size := by rw [hdef]; simp; omega
      have hB : B.size ≤ d.size := by rw [hdef]; simp; omega
      by_cases hxa : A.spine = S.dim n
      · by_cases hyb : B.spine = S.dim n
        · -- both checks pass: the string's decider runs, through the universal machine
          obtain ⟨r, td, htd, hdr⟩ := hdec d
          obtain ⟨t₇, ht₇, h₇⟩ := U.time_le dec (.cons (encode n) d) r td hdr
          have htail : Eval (wrapCheckEnvN (S.dim n) (S.dim n)
              (wrapCheckEnvN (S.dim n) (S.dim n) (wrapPreEnvD S n A B C)))
              (wrapTail U.univ (encode dec)) r _ :=
            Eval.let_ (Eval.cons (Eval.const _ _)
              (Eval.var_of_get (i := 19) (v := .cons (encode n) d)
                (by simp [wrapCheckEnvN, wrapPreEnvD, wrapHeadEnv, hdef])))
              (callVar_eval U.closed (i := 0)
                (v := .cons (encode dec) (.cons (encode n) d)) (by simp) h₇)
          obtain ⟨t₂, ht₂, h₂⟩ := wrapCheckD_cost_of_eq (i := 5) (j := 9)
            (env := wrapCheckEnvN (S.dim n) (S.dim n) (wrapPreEnvD S n A B C))
            (v := B) (m := S.dim n)
            rfl rfl
            hyb htail
          obtain ⟨t₁, ht₁, h₁⟩ := wrapCheckD_cost_of_eq (i := 2) (j := 4)
            (env := wrapPreEnvD S n A B C) (v := A) (m := S.dim n)
            rfl rfl
            hxa h₂
          obtain ⟨t₀, ht₀, h₀⟩ := hpre _ n A B C r t₁ h₁
          refine ⟨r, t₀, ?_, hdef ▸ h₀⟩
          have hc1 : checkCost A.size (S.dim n) ≤ checkCost d.size (S.dim n) :=
            checkCost_mono hA
          have hc2 : checkCost B.size (S.dim n) ≤ checkCost d.size (S.dim n) :=
            checkCost_mono hB
          have hUb : t₇ ≤ U.bound.eval (esize dec + (esize n + d.size + 1) + Td d.size) :=
            ht₇.trans (polynomial_eval_mono U.bound (by
              have : (Data.cons (encode n) d).size = esize n + d.size + 1 := rfl
              omega))
          have hsz1 : (encode dec : Data).size = esize dec := rfl
          have hsz2 : (Data.cons (encode n) d).size = esize n + d.size + 1 := rfl
          simp only [Data.size_cons, hsz1, hsz2] at ht₂
          simp only [wrapCoreCost]
          omega
        · -- the second check fails
          obtain ⟨t₂, ht₂, h₂⟩ := wrapCheckD_cost_of_ne (i := 5) (j := 9)
            (env := wrapCheckEnvN (S.dim n) (S.dim n) (wrapPreEnvD S n A B C))
            (v := B) (m := S.dim n) (c := wrapTail U.univ (encode dec))
            rfl rfl hyb
          obtain ⟨t₁, ht₁, h₁⟩ := wrapCheckD_cost_of_eq (i := 2) (j := 4)
            (env := wrapPreEnvD S n A B C) (v := A) (m := S.dim n)
            rfl rfl hxa h₂
          obtain ⟨t₀, ht₀, h₀⟩ := hpre _ n A B C .nil t₁ h₁
          refine ⟨.nil, t₀, ?_, hdef ▸ h₀⟩
          have hc1 : checkCost A.size (S.dim n) ≤ checkCost d.size (S.dim n) :=
            checkCost_mono hA
          have hc2 : checkCost B.size (S.dim n) ≤ checkCost d.size (S.dim n) :=
            checkCost_mono hB
          simp only [wrapCoreCost]
          omega
      · -- the first check fails
        obtain ⟨t₁, ht₁, h₁⟩ := wrapCheckD_cost_of_ne (i := 2) (j := 4)
          (env := wrapPreEnvD S n A B C) (v := A) (m := S.dim n)
          (c := wrapCheck 5 9 (wrapTail U.univ (encode dec)))
          rfl rfl hxa
        obtain ⟨t₀, ht₀, h₀⟩ := hpre _ n A B C .nil t₁ h₁
        refine ⟨.nil, t₀, ?_, hdef ▸ h₀⟩
        have hc1 : checkCost A.size (S.dim n) ≤ checkCost d.size (S.dim n) :=
          checkCost_mono hA
        simp only [wrapCoreCost]
        omega

/-- **The wrapper halts within a polynomially bounded cost on every input**, well formed or
not, provided the sampler and the string's own decider do. This is what inhabits
`Verifier.IsBounded` for the verifier a string denotes. -/
theorem wrapCore_hasPolyCost (hS : S.prog.HasPolyCost) (hdim : PolyBounded S.dim)
    (hdec : dec.HasPolyCost) : (wrapCore U.univ S.prog (encode dec)).HasPolyCost := by
  obtain ⟨Cf, kf, hCf, hf⟩ := hS
  obtain ⟨Cd, kd, hCd, hdrun⟩ := hdec
  refine Prog.hasPolyCost_of_polyCost
    (B := fun n d => wrapCoreCost U S dec Cf kf n (Cd n * (d.size + 1) ^ kd) d.size) ?_
    (fun n d => wrapCore_cost' U S dec Cf kf hf n (fun s => Cd n * (s + 1) ^ kd) (hdrun n) d)
  -- the bound is polynomial in the index and the input size
  have hH : PolyBounded fun n => 60 * wrapHeadZ U S Cf kf n ^ 2 + 4 :=
    (((polyBounded_wrapHeadZ U S hCf kf hdim).pow 2).const_mul 60).add_const 4
  have hsz : PolyCost fun (_ : ℕ) (d : Data) => d.size := PolyCost.size
  have hn : PolyCost fun (n : ℕ) (_ : Data) => esize n :=
    PolyCost.ofIndex polyBounded_esize_nat
  have hdm : PolyCost fun (n : ℕ) (_ : Data) => S.dim n := PolyCost.ofIndex hdim
  have hchk : PolyCost fun (n : ℕ) (d : Data) => checkCost d.size (S.dim n) := by
    have hb : PolyCost fun (n : ℕ) (d : Data) => d.size + S.dim n + 30 :=
      ((hsz.add hdm).add (PolyCost.const 30))
    exact ((PolyCost.const 60).mul (hb.mul hb)).mono fun n d => by
      simp only [checkCost]; nlinarith [sq_nonneg (d.size + S.dim n + 30)]
  have hpow : PolyCost fun (_ : ℕ) (d : Data) => (d.size + 1) ^ kd :=
    (PolyCost.poly ((Polynomial.X + Polynomial.C 1) ^ kd) hsz).mono fun n d => by simp
  have hU : PolyCost fun (n : ℕ) (d : Data) =>
      U.bound.eval (esize dec + (esize n + d.size + 1) + Cd n * (d.size + 1) ^ kd) :=
    PolyCost.poly U.bound
      (((PolyCost.const (esize dec)).add ((hn.add hsz).add (PolyCost.const 1))).add
        ((PolyCost.ofIndex hCd).mul hpow))
  exact ((((PolyCost.ofIndex hH).add ((PolyCost.const 2).mul hchk)).add
    (((PolyCost.const 2).mul ((((PolyCost.const (esize dec)).add hn).add hsz).add
      (PolyCost.const 2))).add hU)).add (PolyCost.const 20))

end Core

end Prog

end Cost

open Cost.Prog

namespace Verifier

/-- **The verifier a string denotes is `λ`-bounded**, at every level from some `n₀` on,
provided the sampler and the string's own decider have polynomially bounded cost and the
sampler's dimension is polynomially bounded. This is what inhabits `Verifier.IsBounded`. -/
theorem ofSamplerDecider_isBounded {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ)
    (dec : Prog) (hS : S.prog.HasPolyCost) (hdim : PolyBounded S.dim)
    (hdec : dec.HasPolyCost) :
    ∃ n₀, ∀ n, n₀ ≤ n → (ofSamplerDecider U S dec).IsBounded n :=
  (ofSamplerDecider U S dec).exists_isBounded hdim hS
    (wrapCore_hasPolyCost U S dec hS hdim hdec)

end Verifier

end MIPRE

end

/- MIPRE.Foundations.Halting.Strings -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The two distinguished strings

Obligation **O1** of the halting reduction (`Halting/Reduction.lean`, which applies `yYes_mem`
and `yNo_mem` directly): a string whose verifier lies in `classA n` at every level above a
threshold, and one whose verifier lies in `classB n`.

Both are descriptions `descOf 0 𝒟` with the compressed sampler at parameter `0` and a decider
program of three or four nodes:

* `decNo` is the program `nil`. Its result is `nil`, never `encode true`, so the wrapped
  decider accepts nothing, the verifier is synchronous at every index for want of an accepting
  tuple, and `val* = 0` (`Verifier.inClassB_of_rejects_all`).
* `decYes` takes the input `(n, x, y, a, b)` apart and returns `encode true` exactly when both
  answers are the empty string. The paper's halting case is a decider that accepts
  *everything*; in the synchronous framework that verifier is not synchronous at all — equal
  questions with unequal answers must be rejected — so the fixed-answer form is what item 1 of
  `thm:halting` takes here (`Verifier.inClassA_of_accepts_diagonal`, the paper's trivial
  strategy).

`λ`-boundedness of both comes from `Verifier.ofSamplerDecider_isBounded`, whose three
hypotheses are fields of `MIPRE.GapCompression` for the sampler and immediate for these two
programs, each of which halts at constant cost.
-/

namespace MIPRE.Halting

open Cost

/-! ## The two decider programs -/

/-- **The rejecting decider**: the program `nil`, which returns `nil` on every input. -/
def decNo : Prog := .nil

/-- **The fixed-answer decider**: on `(n, x, y, a, b)` it returns `encode true` exactly when
`a` and `b` are both the empty bit string. Four `elim`s take the tuple apart and two more test
the answers. -/
def decYes : Prog :=
  .elim 0 .nil (.elim 1 .nil (.elim 1 .nil (.elim 1 .nil
    (.elim 0 (.elim 1 (.const (encode true)) .nil) .nil))))

theorem decNo_runs (v : Data) : decNo.Runs v .nil 1 := Eval.nil _

theorem decNo_hasPolyCost : decNo.HasPolyCost :=
  ⟨fun _ => 1, 0, PolyBounded.const 1, fun n d => ⟨.nil, 1, by simp, decNo_runs _⟩⟩

/-- The rejecting decider never returns `encode true`. -/
theorem decNo_not_runs_true (v : Data) (t : ℕ) : ¬ decNo.Runs v (encode true) t := by
  intro h
  obtain ⟨he, -⟩ := (decNo_runs v).deterministic h
  exact absurd he.symm (by simp [encode_bool, Data.ofBool])

/-! ## The fixed-answer decider -/

/-- On an input with at least four nodes on its right spine — the shape of a well-formed tuple
`(n, x, y, a, b)` — `decYes` returns `encode true` exactly when the last two components are
both `nil`. -/
theorem decYes_run_deep (A B C D E : Data) :
    ∃ t ≤ 10, decYes.Runs (.cons A (.cons B (.cons C (.cons D E))))
      (if D = .nil ∧ E = .nil then encode true else .nil) t := by
  rcases D with _ | ⟨D₁, D₂⟩
  · rcases E with _ | ⟨E₁, E₂⟩
    · refine ⟨9, by omega, ?_⟩
      rw [if_pos ⟨rfl, rfl⟩]
      exact Eval.elim_cons rfl (Eval.elim_cons rfl (Eval.elim_cons rfl
        (Eval.elim_cons rfl (Eval.elim_nil rfl (Eval.elim_nil rfl (Eval.const _ _))))))
    · refine ⟨7, by omega, ?_⟩
      rw [if_neg (by simp)]
      exact Eval.elim_cons rfl (Eval.elim_cons rfl (Eval.elim_cons rfl
        (Eval.elim_cons rfl (Eval.elim_nil rfl (Eval.elim_cons rfl (Eval.nil _))))))
  · refine ⟨6, by omega, ?_⟩
    rw [if_neg (by simp)]
    exact Eval.elim_cons rfl (Eval.elim_cons rfl (Eval.elim_cons rfl
      (Eval.elim_cons rfl (Eval.elim_cons rfl (Eval.nil _)))))

/-- `decYes` halts on every input, well formed or not, at constant cost: each of its `elim`s
either returns `nil` at once or descends one node. -/
theorem decYes_halts (v : Data) : ∃ r t, t ≤ 10 ∧ decYes.Runs v r t := by
  match v with
  | .nil => exact ⟨.nil, 2, by omega, Eval.elim_nil rfl (Eval.nil _)⟩
  | .cons A .nil => exact ⟨.nil, 3, by omega, Eval.elim_cons rfl (Eval.elim_nil rfl (Eval.nil _))⟩
  | .cons A (.cons B .nil) =>
    exact ⟨.nil, 4, by omega,
      Eval.elim_cons rfl (Eval.elim_cons rfl (Eval.elim_nil rfl (Eval.nil _)))⟩
  | .cons A (.cons B (.cons C .nil)) =>
    exact ⟨.nil, 5, by omega,
      Eval.elim_cons rfl (Eval.elim_cons rfl (Eval.elim_cons rfl
        (Eval.elim_nil rfl (Eval.nil _))))⟩
  | .cons A (.cons B (.cons C (.cons D E))) =>
    obtain ⟨t, ht, h⟩ := decYes_run_deep A B C D E
    exact ⟨_, t, ht, h⟩

theorem decYes_hasPolyCost : decYes.HasPolyCost :=
  ⟨fun _ => 10, 0, PolyBounded.const 10, fun n d =>
    let ⟨r, t, ht, hr⟩ := decYes_halts (.cons (encode n) d); ⟨r, t, by simpa using ht, hr⟩⟩

/-- **What `decYes` accepts**: the empty answer from both players, on every question pair. -/
theorem decYes_runs_true_iff (n : ℕ) (x y a b : BitStr) :
    (∃ t, decYes.Runs (encode (n, x, y, a, b)) (encode true) t) ↔ (a = [] ∧ b = []) := by
  have hin : (encode (n, x, y, a, b) : Data) =
      .cons (encode n) (.cons (encode x) (.cons (encode y) (.cons (encode a) (encode b)))) := rfl
  have henc : ∀ l : BitStr, (encode l : Data) = .nil ↔ l = [] := by
    intro l
    cases l with
    | nil => simp [encode_bitStr_nil]
    | cons c l => simp [encode_bitStr_cons]
  obtain ⟨t', -, h'⟩ := decYes_run_deep (encode n) (encode x) (encode y) (encode a) (encode b)
  rw [← hin] at h'
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨he, -⟩ := h'.deterministic h
    by_contra hc
    rw [if_neg (by rw [henc, henc]; exact hc)] at he
    exact absurd he.symm (by simp [encode_bool, Data.ofBool])
  · rintro ⟨ha, hb⟩
    rw [if_pos ⟨(henc a).2 ha, (henc b).2 hb⟩] at h'
    exact ⟨t', h'⟩

/-! ## The compressed sampler -/

variable (G : GapCompression) (U : UniversalMachine)

/-- The compressed sampler's cost is polynomially bounded: its time bound is
`bound (n + λ)` at the fixed degree `deg` (`GapCompression.sampler_time`). -/
theorem sampler_hasPolyCost (lam : ℕ) : (G.sampler lam).prog.HasPolyCost :=
  CL.Sampler.hasPolyCost_of_timeBound (T := fun n => G.bound.eval (n + lam)) (k := G.deg)
    (PolyBounded.eval G.bound (PolyBounded.id.add_const lam)) fun n => G.sampler_time lam n

/-- Its dimension is polynomially bounded (`GapCompression.sampler_dim`). -/
theorem sampler_polyBounded_dim (lam : ℕ) : PolyBounded (G.sampler lam).dim :=
  (PolyBounded.eval G.bound (PolyBounded.id.add_const lam)).mono (G.sampler_dim lam)

/-! ## The two strings -/

/-- **The string of the class `B`**: parameter `0`, decider `nil`. -/
def yNo : BitStr := descOf 0 decNo

/-- **The string of the class `A`**: parameter `0`, the fixed-answer decider. -/
def yYes : BitStr := descOf 0 decYes

@[simp] theorem Vof_yNo : Vof G U yNo = Verifier.ofSamplerDecider U (G.sampler 0) decNo := by
  simp [Vof, yNo, Verifier.ofSamplerDecider]

@[simp] theorem Vof_yYes : Vof G U yYes = Verifier.ofSamplerDecider U (G.sampler 0) decYes := by
  simp [Vof, yYes, Verifier.ofSamplerDecider]

/-- **O1, the rejecting side.** `yNo` lies in the class `B` of every value model at every level
from some `n₀` on: its verifier accepts nothing, hence is synchronous and has value `0`, and it
is `n`-bounded above the threshold of `Verifier.ofSamplerDecider_isBounded`. -/
theorem yNo_mem (ω : ValueModel) : ∃ n₀, ∀ n, n₀ ≤ n → yNo ∈ classB G U ω n := by
  obtain ⟨n₀, hn₀⟩ := Verifier.ofSamplerDecider_isBounded U (G.sampler 0) decNo
    (sampler_hasPolyCost G 0) (sampler_polyBounded_dim G 0) decNo_hasPolyCost
  refine ⟨n₀, fun n hn => ?_⟩
  show (Vof G U yNo).InClassB ω n (ansBound G yNo n)
  rw [Vof_yNo]
  refine Verifier.inClassB_of_rejects_all _ ω (hn₀ n hn) fun x y a b hacc => ?_
  rw [Verifier.ofSamplerDecider_accepts] at hacc
  obtain ⟨-, -, t, ht⟩ := hacc
  exact decNo_not_runs_true _ _ ht

/-- **O1, the accepting side.** `yYes` lies in the class `A` at every level from some `n₀` on:
its verifier accepts the empty answer from both players on every question pair and nothing
else, so the constant strategy is a value-`1` PCC strategy and every long answer is
rejected. -/
theorem yYes_mem : ∃ n₀, ∀ n, n₀ ≤ n → yYes ∈ classA G U n := by
  obtain ⟨n₀, hn₀⟩ := Verifier.ofSamplerDecider_isBounded U (G.sampler 0) decYes
    (sampler_hasPolyCost G 0) (sampler_polyBounded_dim G 0) decYes_hasPolyCost
  refine ⟨n₀, fun n hn => ?_⟩
  show (Vof G U yYes).InClassA n (ansBound G yYes n)
  rw [Vof_yYes]
  refine Verifier.inClassA_of_accepts_diagonal _ (hn₀ n hn) ?_
    (⟨[], by simp⟩ : Verifier.Answers (ansBound G yYes n)) fun p q => ?_
  · -- only the empty answers are accepted, so every long one is rejected
    intro x y a b hlen hacc
    rw [Verifier.ofSamplerDecider_accepts] at hacc
    obtain ⟨-, -, hrun⟩ := hacc
    obtain ⟨rfl, rfl⟩ := (decYes_runs_true_iff n x y a b).1 hrun
    simp at hlen
  · rw [Verifier.ofSamplerDecider_accepts]
    exact ⟨CL.length_toBits p, CL.length_toBits q, (decYes_runs_true_iff n _ _ [] []).2 ⟨rfl, rfl⟩⟩

end MIPRE.Halting

end

/- MIPRE.Foundations.Halting.Reduction -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The halting reduction, assembled, in any value model

Blueprint `thm:halting` and `thm:halting-co`: the computable map from machines to game
descriptions whose game has value `1` when the machine halts and value at most `1/2` when it
does not — or the reverse — proved from gap-preserving compression as a hypothesis
(`MIPRE.GapCompression`, blueprint `thm:compression`) through the compressibility criterion
(`MIPRE.Cost.compressibility_criterion_levels` and its nested form
`compressibility_criterion_nested`, blueprint `lem:compressible-criterion`), along the
dictionary of blueprint `rem:compression-abstract`. The objects — the verifier a string
denotes, the classes, the tabulation — are in `Halting/Instantiation.lean`. This module sits
below that file, below `Halting/Strings.lean` and below `Halting/Semidecider.lean` in the import
order, which is what lets `Obligations` say exactly what is left.

Everything is written once in a value model `ω` (`ValueModel`, `Foundations/ValueModel.lean`).
The two theorems differ only in which direction the value is semidecidable:

* **`RE` shape** (`halting_reduction_lower`): halting machines go to value `1`, the others to
  value at most `1/2`. It needs the value r.e. from *below* (`ValueModel.LowerRE`), and runs the
  criterion with `A` the class of perfect PCC strategies (`classA`, preserved by the tensor
  completeness of compression) and `B` the class of small value (`classB ω`, preserved by
  soundness in the model). At `ValueModel.tensor` this is `thm:halting`
  (`halting_reduction`).
* **`coRE` shape** (`halting_reduction_upper`): halting machines go to value at most `1/2`, the
  others to value `1`. It needs the value r.e. from *above* (`ValueModel.UpperRE`), and runs the
  nested criterion with `A := classB ω`, `B₀ := classA` and `B₁ := classOne ω`, the class of
  value `1` read on the tabulation, whose complement the upper semidecider recognizes and which
  contains `classA` because a perfect PCC strategy gives value `1` in every model. No perfect
  strategy of the model is ever constructed: the non-halting conclusion is `¬ (value < 1)`.
  At `ValueModel.commuting` this is `thm:halting-co`, and the tensor completeness is all the
  completeness it uses (`planning/mipco-track.md` §3).

Both come in a *strings* form (`halting_reduction_lower_strings`, `_upper_strings`) — the
reduction's map to strings and levels, with the class memberships — from which the value
statements follow by the tabulation (`tab_val`); `halting_reduction_both_of`
(`Halting/CompressorProgram.lean`) reads the synchronous value off the same map.

## What is proved and what is assumed

`halting_reduction_lower` and `halting_reduction_upper` are complete: no `unfinished proof`, and their only
hypotheses are a `GapCompression`, a `UniversalMachine` (`exists_efficient_universal` provides
one), the semidecidability of the value in the model, and an `Obligations` structure. Of the
four obligations of `rem:compression-abstract`, three are theorems that the proofs apply
directly, and the structure's content is the fourth:

* **O1** — the two distinguished strings, `yYes_mem` and `yNo_mem` (`Halting/Strings.lean`),
  on the wrapper's time bound (`Halting/WrapperCost.lean`) and the verifier-level statements
  `Verifier.inClassA_of_accepts_diagonal` and `inClassB_of_rejects_all`. Each comes with its
  own threshold; the proof takes the larger.
* **O2** — the tabulation of `𝒱_n` as a game description matching it along relabelings of the
  two alphabets: `tab`, `tab_computable`, `tab_match`, `tab_val` and `gameValue_tab_eq_one`
  (`Halting/Instantiation.lean`). The game it matches is the *doubled* one,
  `(Vof G U x).doubledGame`, so that the diagonal a `GameData` vetoes carries no weight and no
  synchronicity is asked of the verifier; that is what lets O3 use it, and the module docstring
  of `Instantiation.lean` says how.
* **O3** — a program halting on `(x, n)` exactly off `classB ω n`, respectively off
  `classOne ω n`: `exists_sem_lower` and `exists_sem_upper` (`Halting/Semidecider.lean`), from
  the semidecider of the model.
* **O4** (`compr`, `compr_spec`) — the compressor: the decider that reads its description by
  bit queries, freezes the verifier at index `2n + 1` (`Verifier.freeze`), runs `Compress`,
  and its time accounting. Its `λ` is chosen by `lem:lambda-bound`
  (`MIPRE.Halting.lambda_bound`), which turns the output's `poly(n, λ)` running times into the
  `n ^ λ` that `IsBounded` asks for. The field's fourth hypothesis, `x.length ≤ n + 1`, is what
  makes it satisfiable at all; its docstring says why, and
  `Cost.compressibility_criterion_levels` supplies it from a bound its own proof already had,
  and `exists_ansBound_le` (`Halting/Instantiation.lean`, checked) is the step that consumes
  it: it puts the answer budget of level `2n + 1` under the one `GapCompression.completeness`
  supplies strategies at.

`CompressorSpec` says what the compressor's program has to satisfy — the parameter it carries,
the agreement of its decider with the compressed decider of the frozen verifier, its
boundedness, the growth of the parameter — and `CompressorSpec.toObligations` is the class
transfer from those fields alone, in any model in which compression is sound
(`GapCompression.Sound ω`), so that the construction (`Halting/CompressorProgram.lean`) owes the
fields and nothing that would come out in a proof later.

## What this is not

`halting_reduction` concludes in `val*`: the quantum value of the game is `1`, respectively at
most `1/2`. The blueprint's item 1 says more — the witness is a value-`1` *PCC* strategy, so
`synval = val* = 1` — and the headline `HaltingGameValue.halting_reduces_to_gameValue` is
stated in `synval`. The two steps that carry the conclusion there are in Lean and neither is
part of this assembly: a synchronous strategy transports along a relabeling of the alphabets
(`MIPRE.syncValue_eq_of_equiv`), and `MIPRE.syncValue` and `HaltingGameValue.gameValue` are the
same number on the same description (`HaltingGameValue.GameData.gameValue_eq_syncValue`).
`MIPRE.Verifier.gameValue_toGame_eq_one` is the two composed, in `Foundations/SyncTransport.lean`.

Both take the tabulation's agreement with `𝒱_n` as the *matching data* — the two alphabet
equivalences with `hμ` and `hD` — rather than the equality of values it implies, which is why
`tab_match` has the shape it has. The soundness half needs neither step, only
`synval ≤ val*` (`MIPRE.syncValue_le_quantumValue`, blueprint `lem:sync-le-valstar`);
`Verifier.gameValue_toGame_le_of_valStar_le` is it in that vocabulary.
-/

namespace MIPRE.Halting

open Cost
open HaltingGameValue (GameData)

variable (G : GapCompression) (U : UniversalMachine)

/-! ## The obligation -/

/-- **What the halting reduction still owes: obligation O4, the compressor**, in a value model
`ω`. The other three obligations of blueprint `rem:compression-abstract` are theorems —
`yYes_mem` and `yNo_mem` (O1), the tabulation `tab` with `tab_computable` and `tab_val` (O2),
`exists_sem_lower` and `exists_sem_upper` (O3) — and the reductions below apply them; this
structure holds what is not a theorem of this module, so that what is open can be enumerated
rather than searched for. `CompressorSpec.toObligations` inhabits it from the compressor's
specification and soundness of compression in the model. -/
structure Obligations (ω : ValueModel) (G : GapCompression) (U : UniversalMachine) where
  /-- The level above which the guarantees hold. -/
  n₀ : ℕ
  /-- **O4.** The compressor: a polynomial-time map on `(description, level)` pairs. -/
  compr : PolyTimeFun (Prog × ℕ) BitStr
  /-- **O4.** On a succinct description of a string at level `2n + 1`, with the size slack and
  the length bound the criterion provides, the compressor preserves both classes down to level
  `n`.

  The clause `x.length ≤ n + 1` is not slack either, and it is what makes the field
  *satisfiable*. `classA G U (2n+1)` asks for a value-`1` PCC strategy at the answer bound
  `ansBound G x (2n+1) = G.bound.eval (2n+1 + descLam x)`, while the only source of such a
  strategy for a compressed verifier is `GapCompression.completeness`, which takes its input at
  the bound `(2 ^ n) ^ λ` with `λ` the parameter the compressor writes into its output — so `λ`
  is bounded by the compressor's own output size and cannot be made arbitrarily large. Without a
  bound on `descLam x` the two cannot be related: nothing in `IsBounded` constrains a string's
  compression parameter (for a `G` whose compressed sampler does not vary with `λ`, membership
  in either class is insensitive to it), while `ansBound` grows with it. With
  `x.length ≤ n + 1` we get `descLam x < 2 ^ (n+1)`, hence
  `ansBound G x (2n+1) ≤ G.bound.eval (2n+1 + 2^(n+1)) ≤ (2 ^ n) ^ λ` already for
  `λ ≥ 2 · deg(G.bound) + 1` and `n` above a threshold read off `G.bound` too, and
  `hasPerfectPCC_of_le` carries the hypothesis across. `exists_ansBound_le`
  (`Halting/Instantiation.lean`) is that step, checked; note the threshold is set by the
  polynomial `G.bound`, not by `G.deg`.

  **Both directions close from these hypotheses, and the second needs the rejection clause of
  the classes.** The `classA` direction is the argument above, `hasPerfectPCC_of_le` raising the
  answer bound. The `classB` direction runs the other way: soundness in the model wants
  `val ω (2 ^ n) ((2 ^ n) ^ λ) ≤ 1/2`, membership in `classB G U ω (2n+1)` gives it at
  `ansBound G x (2n+1)`, and `val_le_of_le` only *raises* a value with its bound. What
  carries it is `val_eq_of_rejects`: membership carries `Verifier.RejectsLong`, the decider
  rejecting every answer longer than `ansBound G x (2n+1)` at index `2n + 1`, so raising the
  bound to `(2 ^ n) ^ λ` does not move the value. In return the output has to reject beyond
  `ansBound G (compr (c, n)) n` to be in either class, which `GapCompression.output_rejects_long`
  supplies once the output's decider is a compressed decider. The paper's `V^halt` has both by
  construction, Step 6 of its decider `F` being an explicit length check spent in the amended
  proof of `lem:dhalt-values`; `planning/h4-assembly.md` §4 item 4 has the argument and the
  choice to put the clause in the classes rather than through the criterion. -/
  compr_spec : ∀ (c : Prog) (x : BitStr) (n : ℕ), n₀ ≤ n → 2 * esize c ≤ n →
    IsSuccinctDesc c n x → x.length ≤ n + 1 →
      (x ∈ classA G U (2 * n + 1) → compr (c, n) ∈ classA G U n) ∧
      (x ∈ classB G U ω (2 * n + 1) → compr (c, n) ∈ classB G U ω n)

/-! ## What the compressor must supply

The consumer of obligation O4, written before its construction (`planning/h4-assembly.md` §1,
"write the consumer first"): a structure `CompressorSpec` of the properties the compressor's
program has to have, and the definition `CompressorSpec.toObligations` turning one into an
`Obligations`. It is the class transfer of `rem:compression-abstract` item 2 done once, against
named hypotheses, so that what the construction owes is exactly the fields below and nothing
that comes out in a proof later.

The reading. On a succinct description `c` of a short string `x` at level `n`, the output
`compr (c, n)` is a string denoting the parameter `lam n` and a decider that, at every index,
accepts what the compressed decider of *the verifier of `x` frozen at index `2n + 1`* accepts
(`accepts_compr`); its verifier is `n`-bounded (`isBounded_compr`, the accounting); and `lam n`
grows fast enough for the frozen verifier to be `lam n`-bounded (`lam_ge`, consumed by
`Verifier.freeze_isBounded`) and for the answer budget of level `2n + 1` to fit under the one
`GapCompression.completeness` takes its hypothesis at (`ansBound_le`, from `exists_ansBound_le`
with `n₀` past its threshold). -/

/-- **The specification of the compressor.** What obligation O4's construction has to prove of
its program; `toObligations` is the class transfer on top. -/
structure CompressorSpec (G : GapCompression) (U : UniversalMachine) where
  /-- The level above which everything holds; at least `G.C₀`. -/
  n₀ : ℕ
  C₀_le : G.C₀ ≤ n₀
  /-- The compressor. -/
  compr : PolyTimeFun (Prog × ℕ) BitStr
  /-- The parameter the output carries at level `n`. -/
  lam : ℕ → ℕ
  /-- The output at level `n` denotes the parameter `lam n`. -/
  descLam_compr : ∀ (c : Prog) (n : ℕ), descLam (compr (c, n)) = lam n
  /-- **Acceptance agreement.** The output's decider accepts, at every index, exactly what the
  compressed decider of the verifier of `x` frozen at `2n + 1` accepts. -/
  accepts_compr : ∀ (c : Prog) (x : BitStr) (n : ℕ), n₀ ≤ n → 2 * esize c ≤ n →
    IsSuccinctDesc c n x → x.length ≤ n + 1 →
    ∀ (m : ℕ) (x' y' a b : BitStr),
      (Vof G U (compr (c, n))).decider.Accepts m x' y' a b ↔
        (G.output (((Vof G U x).freeze (2 * n + 1)).sampler.prog,
          ((Vof G U x).freeze (2 * n + 1)).decider.prog) (lam n)).decider.Accepts m x' y' a b
  /-- **The accounting.** The output's verifier is `n`-bounded, given that the described
  verifier is `(2n + 1)`-bounded. -/
  isBounded_compr : ∀ (c : Prog) (x : BitStr) (n : ℕ), n₀ ≤ n → 2 * esize c ≤ n →
    IsSuccinctDesc c n x → x.length ≤ n + 1 → (Vof G U x).IsBounded (2 * n + 1) →
    (Vof G U (compr (c, n))).IsBounded n
  /-- **Growth of the parameter**, as `Verifier.freeze_isBounded` consumes it: the running
  times and dimension of a `(2n + 1)`-bounded verifier at index `2n + 1`, shifted by the cost
  of freezing, fit under `2 ^ lam n`, and the index and the size fit under `lam n`. -/
  lam_ge : ∀ n, n₀ ≤ n →
    (2 * n + 1) ^ (2 * n + 1) + esize (2 * n + 1) + 4 ≤ 2 ^ lam n ∧
    2 * n + 1 + esize (2 * n + 1) + 53 ≤ lam n
  /-- **The answer budget fits**: `exists_ansBound_le` with `n₀` past its threshold and `lam n`
  past `lam₀`. -/
  ansBound_le : ∀ (x : BitStr) (n : ℕ), n₀ ≤ n → x.length ≤ n + 1 →
    ansBound G x (2 * n + 1) ≤ (2 ^ n) ^ lam n

namespace CompressorSpec

variable {G U} (S : CompressorSpec G U)

/-- The verifier of `x` frozen at `2n + 1` is `lam n`-bounded, from its `(2n + 1)`-boundedness
and the growth of `lam`. -/
theorem frozen_isBounded {x : BitStr} {n : ℕ} (hn : S.n₀ ≤ n)
    (hb : (Vof G U x).IsBounded (2 * n + 1)) :
    ((Vof G U x).freeze (2 * n + 1)).IsBounded (S.lam n) := by
  obtain ⟨h1, h2⟩ := S.lam_ge n hn
  obtain ⟨hdim, hS, hD⟩ := hb.1 (2 * n + 1) hb.two_le
  exact (Vof G U x).freeze_isBounded (2 * n + 1) (S.lam n) _ _ _ _ hS hD
    (hdim.trans (by omega)) h1 h1 (by omega) (by omega) (by have := hb.2; omega)

/-- The output's verifier has the compressed sampler at `lam n`, as the compression theorem's
output does. -/
theorem sampler_eq (c : Prog) (n : ℕ) (V : Prog × Prog) :
    (G.output V (S.lam n)).sampler = (Vof G U (S.compr (c, n))).sampler := by
  rw [G.output_sampler, Vof, Verifier.ofSamplerDeciderD_sampler, S.descLam_compr]

/-- The answer budget the output's class is read with is the one the compression theorem's
output is judged at. -/
theorem ansBound_compr (c : Prog) (n : ℕ) :
    ansBound G (S.compr (c, n)) n = G.bound.eval (n + S.lam n) := by
  rw [ansBound, S.descLam_compr]

/-- **The class transfer.** A compressor meeting the specification inhabits `Obligations` in
every value model in which compression is sound: the `classA` clause by the tensor completeness
of compression, and the `classB` clause by soundness in the model — the described verifier
rejects beyond its answer bound, so raising the bound keeps the value
(`Verifier.val_eq_of_rejects`); freezing keeps it (`Verifier.freeze_val`); soundness carries it
through compression; and the output's decider accepts what the compressed decider accepts
(`Verifier.val_congr`). -/
def toObligations (ω : ValueModel) (hs : G.Sound ω) : Obligations ω G U where
  n₀ := S.n₀
  compr := S.compr
  compr_spec := by
    intro c x n hn hc hsd hlen
    -- the objects: the described verifier, frozen; the compression theorem's output
    set V := Vof G U x with hV
    set W := G.output ((V.freeze (2 * n + 1)).sampler.prog, (V.freeze (2 * n + 1)).decider.prog)
      (S.lam n) with hW
    have hacc := S.accepts_compr c x n hn hc hsd hlen
    have hS : (Vof G U (S.compr (c, n))).sampler = W.sampler := (S.sampler_eq c n _).symm
    have hC₀ : G.C₀ ≤ n := S.C₀_le.trans hn
    have hans := S.ansBound_le x n hn hlen
    -- the output rejects long answers, as every compressed decider does
    have hrej : (Vof G U (S.compr (c, n))).RejectsLong n (ansBound G (S.compr (c, n)) n) := by
      intro x' y' a b hl h
      rw [S.ansBound_compr] at hl
      exact G.output_rejects_long _ (S.lam n) n x' y' a b hl ((hacc n x' y' a b).1 h)
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · obtain ⟨hb, -, hpcc⟩ := hA
      refine ⟨S.isBounded_compr c x n hn hc hsd hlen hb, hrej, ?_⟩
      -- raise the answer bound, freeze, compress, and read the result on the output's verifier
      have h1 : V.HasPerfectPCC (2 * n + 1) ((2 ^ n) ^ S.lam n) :=
        V.hasPerfectPCC_of_le hans hpcc
      have h2 : (V.freeze (2 * n + 1)).HasPerfectPCC (2 ^ n) ((2 ^ n) ^ S.lam n) :=
        (V.freeze_hasPerfectPCC (2 * n + 1) (2 ^ n) _).2 h1
      have h3 : W.HasPerfectPCC n (G.bound.eval (n + S.lam n)) :=
        G.completeness _ (S.lam n) n (S.frozen_isBounded hn hb) hC₀ h2
      rw [S.ansBound_compr]
      exact (Verifier.hasPerfectPCC_congr hS fun x' y' a b => (hacc n x' y' a b).symm).1 h3
    · obtain ⟨hb, hrejx, hval⟩ := hB
      refine ⟨S.isBounded_compr c x n hn hc hsd hlen hb, hrej, ?_⟩
      -- the described verifier rejects beyond its answer bound, so raising it keeps the value
      have h1 : V.val ω (2 * n + 1) ((2 ^ n) ^ S.lam n) ≤ 1 / 2 := by
        rw [V.val_eq_of_rejects ω hans hrejx]; exact hval
      have h2 : (V.freeze (2 * n + 1)).val ω (2 ^ n) ((2 ^ n) ^ S.lam n) ≤ 1 / 2 := by
        rw [V.freeze_val]; exact h1
      have h3 : W.val ω n (G.bound.eval (n + S.lam n)) ≤ 1 / 2 :=
        hs _ (S.lam n) n (S.frozen_isBounded hn hb) hC₀ h2
      rw [S.ansBound_compr, ← Verifier.val_congr ω hS fun x' y' a b => (hacc n x' y' a b).symm]
      exact h3

end CompressorSpec

/-! ## The reduction -/

/-- `2 ^ ·` is primitive recursive: the level at which the recursion of the criterion runs is
`2 ^ (K + 1 + esize e)`, and the reduction has to compute it. -/
theorem primrec_two_pow : Primrec fun n : ℕ => 2 ^ n :=
  primrec_nat_pow.comp (Primrec.const 2) Primrec.id

-- The tabulation is opaque from here on. The reductions only ever feed it to
-- `tab_computable` and `tab_val` (once as an equality, once through `.le`); letting
-- unification unfold it into `tabOf` and the two budgeted runs instead costs more heartbeats
-- than any budget worth setting.
attribute [local irreducible] tab

/-- **The halting reduction, `RE` shape, on strings**: from the two distinguished strings, the
lower semidecider, and the obligation, a computable map from `Nat.Partrec.Code` to strings and
a computable level, such that the string lies in `classA` at its level when the machine halts
on the empty input and in `classB ω` when it does not. This is the compressibility criterion
at the classes `classA`, `classB ω`; the value statements read it through the tabulation. -/
theorem halting_reduction_lower_strings (ω : ValueModel) (hlow : ω.LowerRE)
    (O : Obligations ω G U) :
    ∃ (s : Nat.Partrec.Code → BitStr) (lvl : Nat.Partrec.Code → ℕ),
      Computable s ∧ Computable lvl ∧
      ∀ pc : Nat.Partrec.Code,
        ((pc.eval 0).Dom → s pc ∈ classA G U (lvl pc)) ∧
        (¬ (pc.eval 0).Dom → s pc ∈ classB G U ω (lvl pc)) := by
  obtain ⟨nY, hyes⟩ := yYes_mem G U
  obtain ⟨nN, hno⟩ := yNo_mem G U ω
  obtain ⟨sem, hsem_closed, hsem⟩ := exists_sem_lower G U ω hlow
  -- the criterion's threshold: the two strings' and the compressor's, whichever is larger
  obtain ⟨g, K, hg⟩ := Cost.compressibility_criterion_levels
    (classA G U) (classB G U ω) (max (max nY nN) O.n₀)
    yYes (fun n hn => hyes n (by omega)) yNo (fun n hn => hno n (by omega))
    sem hsem_closed hsem O.compr (fun c x n hn => O.compr_spec c x n (by omega))
  obtain ⟨compile, hc, hspec⟩ := exists_compile
  have hsize : Computable fun pc : Nat.Partrec.Code => esize (compile pc) :=
    Data.primrec_size.to_comp.comp hc
  refine ⟨fun pc => g (compile pc), fun pc => 2 ^ (K + 1 + esize (compile pc)),
    PolyTimeFun.computable_comp g compile hc Data.primrec_decode_bitStr.to_comp,
    (primrec_two_pow.comp (Primrec.nat_add.comp (Primrec.const (K + 1)) Primrec.id)).to_comp.comp
      hsize,
    fun pc => ⟨fun hdom => (hg (compile pc)).2.1 ((hspec pc).2 hdom),
      fun hdom => (hg (compile pc)).2.2 fun h => hdom ((hspec pc).1 h)⟩⟩

/-- **The halting reduction, `RE` shape** (blueprint `thm:halting` at `ValueModel.tensor`), in
any value model r.e. from below: from gap-preserving compression sound in the model, the two
distinguished strings, the semidecider, the tabulation and the one remaining obligation, a
computable map from `Nat.Partrec.Code` to game descriptions whose game has value `1` when the
machine halts on the empty input and at most `1/2` when it does not.

The proof is `halting_reduction_lower_strings` followed by the value agreement of the
tabulation: a value-`1` PCC strategy gives value `1` in the model
(`Verifier.val_eq_one_of_hasPerfectPCC`), and `tab_val` carries both verdicts to the tabulated
game — the same equality in both branches, the doubled question set having removed the
synchronicity hypothesis that once split them. -/
theorem halting_reduction_lower (ω : ValueModel) (hlow : ω.LowerRE) (O : Obligations ω G U) :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ pc : Nat.Partrec.Code,
        ((pc.eval 0).Dom → ω.val (g pc).game = 1) ∧
        (¬ (pc.eval 0).Dom → ω.val (g pc).game ≤ 1 / 2) := by
  obtain ⟨s, lvl, hs, hlvl, hcls⟩ := halting_reduction_lower_strings G U ω hlow O
  refine ⟨fun pc => tab G U (s pc) (lvl pc), (tab_computable G U).comp (hs.pair hlvl),
    fun pc => ⟨fun hdom => ?_, fun hdom => ?_⟩⟩
  · have hx := (hcls pc).1 hdom
    rw [tab_val G U ω _ _ hx.1]
    exact (Vof G U _).val_eq_one_of_hasPerfectPCC ω hx.2.2
  · have hx := (hcls pc).2 hdom
    exact (tab_val G U ω _ _ hx.1).le.trans hx.2.2

/-- **The halting reduction** (blueprint `thm:halting`), in `val*` form: the `RE` shape at the
tensor-product model, whose value is r.e. from below by `lem:value-lower-approx`. -/
theorem halting_reduction (O : Obligations .tensor G U) :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ pc : Nat.Partrec.Code,
        ((pc.eval 0).Dom → quantumValue (g pc).game = 1) ∧
        (¬ (pc.eval 0).Dom → quantumValue (g pc).game ≤ 1 / 2) :=
  halting_reduction_lower G U .tensor ValueModel.tensor_lowerRE O

/-- **The halting reduction, `coRE` shape, on strings**: from the two distinguished strings, the
upper semidecider, and the obligation, a computable map from `Nat.Partrec.Code` to strings and
a computable level, such that the string lies in `classB ω` at its level when the machine halts
on the empty input and in `classOne ω` when it does not. This is the nested compressibility
criterion (`Cost.compressibility_criterion_nested`) at `A := classB ω`, `B₀ := classA`,
`B₁ := classOne ω`: the compressor preserves the two former, by soundness in the model and by
the tensor completeness of compression, and the upper semidecider recognizes the complement of
the latter, which contains `classA` (`classA_subset_classOne`). -/
theorem halting_reduction_upper_strings (ω : ValueModel) (hup : ω.UpperRE)
    (O : Obligations ω G U) :
    ∃ (s : Nat.Partrec.Code → BitStr) (lvl : Nat.Partrec.Code → ℕ),
      Computable s ∧ Computable lvl ∧
      ∀ pc : Nat.Partrec.Code,
        ((pc.eval 0).Dom → s pc ∈ classB G U ω (lvl pc)) ∧
        (¬ (pc.eval 0).Dom → s pc ∈ classOne G U ω (lvl pc)) := by
  obtain ⟨nY, hyes⟩ := yYes_mem G U
  obtain ⟨nN, hno⟩ := yNo_mem G U ω
  obtain ⟨sem, hsem_closed, hsem⟩ := exists_sem_upper G U ω hup
  obtain ⟨g, K, hg⟩ := Cost.compressibility_criterion_nested
    (classB G U ω) (classA G U) (classOne G U ω) (max (max nY nN) O.n₀)
    (classA_subset_classOne G U ω)
    yNo (fun n hn => hno n (by omega)) yYes (fun n hn => hyes n (by omega))
    sem hsem_closed hsem O.compr
    (fun c x n hn hc hsd hlen => (O.compr_spec c x n (by omega) hc hsd hlen).symm)
  obtain ⟨compile, hc, hspec⟩ := exists_compile
  have hsize : Computable fun pc : Nat.Partrec.Code => esize (compile pc) :=
    Data.primrec_size.to_comp.comp hc
  refine ⟨fun pc => g (compile pc), fun pc => 2 ^ (K + 1 + esize (compile pc)),
    PolyTimeFun.computable_comp g compile hc Data.primrec_decode_bitStr.to_comp,
    (primrec_two_pow.comp (Primrec.nat_add.comp (Primrec.const (K + 1)) Primrec.id)).to_comp.comp
      hsize,
    fun pc => ⟨fun hdom => (hg (compile pc)).2.1 ((hspec pc).2 hdom),
      fun hdom => (hg (compile pc)).2.2 fun h => hdom ((hspec pc).1 h)⟩⟩

/-- **The halting reduction, `coRE` shape** (blueprint `thm:halting-co` at
`ValueModel.commuting`), in any value model r.e. from above: a computable map from
`Nat.Partrec.Code` to game descriptions whose game has value at most `1/2` when the machine
halts on the empty input and `1` when it does not. From `halting_reduction_upper_strings`: for
a halting machine the string lies in `classB ω`, so its tabulated game has value at most `1/2`
(`tab_val`); for a non-halting one it lies in `classOne ω`, so its tabulated game does not have
value below `1`. No perfect strategy of the model is constructed. -/
theorem halting_reduction_upper (ω : ValueModel) (hup : ω.UpperRE) (O : Obligations ω G U) :
    ∃ g : Nat.Partrec.Code → GameData, Computable g ∧
      ∀ pc : Nat.Partrec.Code,
        ((pc.eval 0).Dom → ω.val (g pc).game ≤ 1 / 2) ∧
        (¬ (pc.eval 0).Dom → ω.val (g pc).game = 1) := by
  obtain ⟨s, lvl, hs, hlvl, hcls⟩ := halting_reduction_upper_strings G U ω hup O
  refine ⟨fun pc => tab G U (s pc) (lvl pc), (tab_computable G U).comp (hs.pair hlvl),
    fun pc => ⟨fun hdom => ?_, fun hdom => ?_⟩⟩
  · have hx := (hcls pc).1 hdom
    rw [tab_val G U ω _ _ hx.1]
    exact hx.2.2
  · exact val_tab_eq_one_of_mem_classOne G U ((hcls pc).2 hdom)

end MIPRE.Halting

end


