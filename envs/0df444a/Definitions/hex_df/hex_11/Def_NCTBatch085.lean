-- Prove2me | Definitions.hex_df.hex_11.Def_NCTBatch085
-- name    : NCTBatch085
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:24:52.320477+00:00
-- url     : https://prove2.me/theorems/df1130c1-5607-5cbd-9f3b-e55367235a04
-- title:
--   Scalar operator matrices and the entangled register
-- statement:
--   Contraction against a vector computes the action of a matrix of scalar operators on a register. For the maximally entangled register these formulas express the state expectations used to compare the two players.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/EPR.lean
--   Companion modules in the same revision include MIPRE.Foundations.Pipeline.PowDom, MIPRE.Foundations.Introspection.CommutatorParseval, MIPRE.Foundations.EPRContraction, MIPRE.Foundations.Introspection.TwoSidedCommutation, MIPRE.Foundations.Introspection.SamplingTests.

import Definitions.hex_26.hex_f0.Def_NCTBatch028
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_c8.hex_33.Def_NCTBatch072
import Definitions.hex_10.hex_c1.Def_NCTBatch071
import Definitions.hex_75.hex_97.Def_NCTBatch042
import Definitions.hex_3d.hex_6e.Def_NCTSof09
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_5a.hex_f1.Def_NCTBatch079
import Definitions.hex_b3.hex_7c.Def_NCTBatch075

/- MIPRE.Foundations.Pipeline.PowDom -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Domination by a power of a monomial

The time bounds of the answer-reduced verifier (`thm:answer-reduction`) have the shape
`(c (W + 1)^m X^e)^{K + 1}`: `W` a number dominating the parameters at index `n`, `X = |d| + 1`
the size of the input and `K = μ` the input sampler's degree. It is the shape of the contract's
`outBound bound λ μ σ n = P(L + σ)^{μ + 1}` at degree `d (μ + 1)`: one call to a sampler of
coefficient `B ≤ W` and degree `K` on a query of size below `c (W + 1)^m X^e` costs
`B (c (W + 1)^m X^e)^K`, which is of this shape (`ofCall`), and so is any fixed polynomial of
such a cost (`poly`). `MIPRE.Repeat.Dom` is the unpowered shape `c (W + 1)^m X^{e (K + 1)}`,
which suffices when the coefficient of the simulated program does not depend on `K`; here the
powered coefficient carries the constants that a query larger than the input by a constant
factor raises to the power `K`, and the index-independent `K + 1 ≤ 2^{K + 1}` (`ofLeK`).

`PDom W X K c m e v` says `v` is below `(c (W + 1)^m X^e)^{K + 1}`; the combinators assemble the
constants, and `le_final` reads off the coefficient `(c (W + 1)^m)^{K + 1}` and degree
`e (K + 1)`.
-/

namespace MIPRE.Pipeline

open Cost

/-- `v ≤ (c (W + 1)^m X^e)^{K + 1}`. -/
def PDom (W X K c m e v : ℕ) : Prop := v ≤ (c * (W + 1) ^ m * X ^ e) ^ (K + 1)

namespace PDom

variable {W X K : ℕ}

theorem of_le {c m e v v' : ℕ} (h : PDom W X K c m e v) (hv : v' ≤ v) : PDom W X K c m e v' :=
  hv.trans h

/-- The coefficient and the degree. -/
theorem le_final {c m e v : ℕ} (h : PDom W X K c m e v) :
    v ≤ (c * (W + 1) ^ m) ^ (K + 1) * X ^ (e * (K + 1)) := by
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, pow_mul]

theorem mono (hX : 1 ≤ X) {c c' m m' e e' v : ℕ} (h : PDom W X K c m e v) (hc : c ≤ c')
    (hm : m ≤ m') (he : e ≤ e') : PDom W X K c' m' e' v := by
  refine h.trans (Nat.pow_le_pow_left ?_ _)
  exact Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hm))
    (Nat.pow_le_pow_right hX he)

/-- A base of at least one is below its `(K + 1)`-st power. -/
theorem le_pow_succ {a : ℕ} : a ≤ a ^ (K + 1) :=
  Nat.le_self_pow (by omega) a

theorem const (c : ℕ) : PDom W X K (c + 1) 0 0 c := by
  simp only [PDom, pow_zero, Nat.mul_one]
  exact (Nat.le_succ c).trans (le_pow_succ)

theorem ofLeW {v : ℕ} (h : v ≤ W) : PDom W X K 1 1 0 v := by
  simp only [PDom, pow_one, pow_zero, Nat.mul_one, Nat.one_mul]
  exact (h.trans (Nat.le_succ W)).trans (le_pow_succ)

/-- An affine function of `W`. -/
theorem ofAffine {a b v : ℕ} (h : v ≤ a * W + b) : PDom W X K (a + b + 1) 1 0 v := by
  simp only [PDom, pow_one, pow_zero, Nat.mul_one]
  refine h.trans ((?_ : a * W + b ≤ (a + b + 1) * (W + 1)).trans le_pow_succ)
  nlinarith

theorem ofLeX {v : ℕ} (h : v ≤ X) : PDom W X K 1 0 1 v := by
  simp only [PDom, pow_zero, pow_one, Nat.mul_one, Nat.one_mul]
  exact h.trans (le_pow_succ)

/-- `K + 1 ≤ 2^{K + 1}`: the input sampler's degree itself is dominated. -/
theorem ofLeK {v : ℕ} (h : v ≤ K + 1) : PDom W X K 2 0 0 v := by
  simp only [PDom, pow_zero, Nat.mul_one]
  exact h.trans (Nat.lt_two_pow_self).le

theorem add (hX : 1 ≤ X) {c₁ c₂ m₁ m₂ e₁ e₂ v₁ v₂ : ℕ} (h₁ : PDom W X K c₁ m₁ e₁ v₁)
    (h₂ : PDom W X K c₂ m₂ e₂ v₂) :
    PDom W X K (c₁ + c₂) (max m₁ m₂) (max e₁ e₂) (v₁ + v₂) := by
  have h₁' := h₁.mono hX (c' := c₁) (m' := max m₁ m₂) (e' := max e₁ e₂) le_rfl (le_max_left _ _)
    (le_max_left _ _)
  have h₂' := h₂.mono hX (c' := c₂) (m' := max m₁ m₂) (e' := max e₁ e₂) le_rfl (le_max_right _ _)
    (le_max_right _ _)
  unfold PDom at h₁' h₂' ⊢
  refine (Nat.add_le_add h₁' h₂').trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  exact pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)

theorem mul {c₁ c₂ m₁ m₂ e₁ e₂ v₁ v₂ : ℕ} (h₁ : PDom W X K c₁ m₁ e₁ v₁)
    (h₂ : PDom W X K c₂ m₂ e₂ v₂) : PDom W X K (c₁ * c₂) (m₁ + m₂) (e₁ + e₂) (v₁ * v₂) := by
  unfold PDom at h₁ h₂ ⊢
  refine (Nat.mul_le_mul h₁ h₂).trans (le_of_eq ?_)
  rw [← mul_pow, pow_add, pow_add]
  ring_nf

theorem pow {c m e v : ℕ} (h : PDom W X K c m e v) (p : ℕ) :
    PDom W X K (c ^ p) (m * p) (e * p) (v ^ p) := by
  unfold PDom at h ⊢
  refine (Nat.pow_le_pow_left h p).trans (le_of_eq ?_)
  rw [← pow_mul, Nat.mul_comm (K + 1) p, pow_mul]
  simp only [mul_pow, ← pow_mul]

/-- **A fixed polynomial of a dominated quantity.** -/
theorem poly (hX : 1 ≤ X) (P : Polynomial ℕ) {c m e y : ℕ} (h : PDom W X K c m e y) :
    PDom W X K ((∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i + 1) * (c + 2) ^ P.natDegree)
      (m * P.natDegree) (e * P.natDegree) (P.eval y) := by
  have h1 : PDom W X K (c + 2) m e (y + 1) :=
    (h.add hX (const 1)).mono hX (by omega) (by omega) (by omega)
  have hP : P.eval y ≤ (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i + 1) *
      (y + 1) ^ P.natDegree :=
    (polynomial_eval_mono P (Nat.le_succ y)).trans ((polynomial_eval_le_sum_coeff_mul_pow P
      (by omega)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  refine PDom.of_le ?_ hP
  have hS : PDom W X K (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i + 1) 0 0
      (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i + 1) := by
    unfold PDom; simp only [pow_zero, Nat.mul_one]; exact le_pow_succ
  simpa using hS.mul (h1.pow P.natDegree)

/-- **One call to a sampler** of coefficient `B ≤ W` and degree `K`, on a query of size below the
unpowered monomial `c (W + 1)^m X^e`. -/
theorem ofCall {B q t c m e : ℕ} (hB : B ≤ W) (hq : q + 1 ≤ c * (W + 1) ^ m * X ^ e)
    (ht : t ≤ B * (q + 1) ^ K) : PDom W X K c (m + 1) e t := by
  unfold PDom
  refine ht.trans ?_
  have hA : 1 ≤ c * (W + 1) ^ m * X ^ e := by omega
  calc B * (q + 1) ^ K ≤ (W + 1) * (c * (W + 1) ^ m * X ^ e) ^ K :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hq K)
    _ ≤ (W + 1) ^ (K + 1) * (c * (W + 1) ^ m * X ^ e) ^ (K + 1) :=
        Nat.mul_le_mul (le_pow_succ) (Nat.pow_le_pow_right hA (by omega))
    _ = (c * (W + 1) ^ (m + 1) * X ^ e) ^ (K + 1) := by
        rw [← mul_pow]; congr 1; ring

/-- **One call to a program** of coefficient `B ≤ c₀ (W + 1)^{m₀}` and degree `e' (K + 1)`, on a
query of size below the unpowered monomial `c₁ (W + 1)^{m₁} X^{e₁}`. -/
theorem ofCallPow {B q t c₀ m₀ c₁ m₁ e₁ e' : ℕ} (hB : B ≤ c₀ * (W + 1) ^ m₀)
    (hq : q + 1 ≤ c₁ * (W + 1) ^ m₁ * X ^ e₁) (ht : t ≤ B * (q + 1) ^ (e' * (K + 1))) :
    PDom W X K (c₀ * c₁ ^ e') (m₀ + m₁ * e') (e₁ * e') t := by
  unfold PDom
  refine ht.trans ?_
  calc B * (q + 1) ^ (e' * (K + 1))
      ≤ c₀ * (W + 1) ^ m₀ * ((c₁ * (W + 1) ^ m₁ * X ^ e₁) ^ e') ^ (K + 1) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul hB (Nat.pow_le_pow_left hq _)
    _ ≤ (c₀ * (W + 1) ^ m₀) ^ (K + 1) * ((c₁ * (W + 1) ^ m₁ * X ^ e₁) ^ e') ^ (K + 1) :=
        Nat.mul_le_mul_right _ le_pow_succ
    _ = (c₀ * c₁ ^ e' * (W + 1) ^ (m₀ + m₁ * e') * X ^ (e₁ * e')) ^ (K + 1) := by
        rw [← mul_pow]
        congr 1
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
        ring

/-- **A run of a program whose coefficient is already powered**, `B ≤ (c₀ (W + 1)^{m₀})^{K + 1}`,
at degree `e' (K + 1)`, on an input of size below the unpowered monomial `c₁ (W + 1)^{m₁} X^{e₁}`. -/
theorem ofPoweredCall {B q t c₀ m₀ c₁ m₁ e₁ e' : ℕ} (hB : B ≤ (c₀ * (W + 1) ^ m₀) ^ (K + 1))
    (hq : q ≤ c₁ * (W + 1) ^ m₁ * X ^ e₁) (ht : t ≤ B * q ^ (e' * (K + 1))) :
    PDom W X K (c₀ * c₁ ^ e') (m₀ + m₁ * e') (e₁ * e') t := by
  unfold PDom
  refine ht.trans ?_
  calc B * q ^ (e' * (K + 1))
      ≤ (c₀ * (W + 1) ^ m₀) ^ (K + 1) * ((c₁ * (W + 1) ^ m₁ * X ^ e₁) ^ e') ^ (K + 1) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul hB (Nat.pow_le_pow_left hq _)
    _ = (c₀ * c₁ ^ e' * (W + 1) ^ (m₀ + m₁ * e') * X ^ (e₁ * e')) ^ (K + 1) := by
        rw [← mul_pow]
        congr 1
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
        ring

/-- Below the unpowered monomial. -/
theorem ofMono {c m e v : ℕ} (h : v ≤ c * (W + 1) ^ m * X ^ e) : PDom W X K c m e v :=
  h.trans le_pow_succ

/-- A linear function of `W` and `K + 1`. -/
theorem ofLin (hX : 1 ≤ X) {a b c v : ℕ} (h : v ≤ a * W + b * (K + 1) + c) :
    PDom W X K (a + 2 * b + c + 3) 1 0 v := by
  have h1 : PDom W X K (a + c + 1) 1 0 (a * W + c) := ofAffine le_rfl
  have h2 : PDom W X K ((b + 1) * 2) 0 0 (b * (K + 1)) := (const b).mul (ofLeK le_rfl)
  refine ((h1.add hX h2).mono hX (by nlinarith) (by simp) (by simp)).of_le ?_
  omega

end PDom

end MIPRE.Pipeline

end

/- MIPRE.Foundations.Introspection.CommutatorParseval -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Parseval for commutators with linear-map readouts

The character transform on the kernel's perpendicular identifies the outcome-summed
commutator error of a linear-map measurement with the uniformly averaged error of its
Pauli observables. This proves the characteristic-two form of the paper's `lem:W`.
The identity holds on every state, with ancillary spaces and empty fibres allowed.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`) whose first player's algebra
carries the register, `Matrix (Fin n → F) (Fin n → F) 𝒜`, with a register operator `P` acting as
`smulKron 1 P`, and Parseval in any complex inner product space.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Weyl Matrix Classical
open scoped InnerProductSpace

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2

/-- A chosen preimage maps to its target whenever the target lies in the range. -/
theorem linearPreimage_mem_range (L : (Fin n → F) →ₗ[F] (Fin n → F))
    {y : Fin n → F} (hy : y ∈ L.range) : L (linearPreimage L y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact linearPreimage_image L x

/-- Distinct nonempty fibres have orthogonal characters on the kernel's perpendicular. -/
theorem sum_linear_fiber_sign (L : (Fin n → F) →ₗ[F] (Fin n → F))
    {a b : Fin n → F} (ha : a ∈ L.range) (hb : b ∈ L.range) :
    (∑ v : CL.perp L.ker, sgn (trDot v.1 (linearPreimage L a + linearPreimage L b))) =
      if a = b then (Fintype.card (CL.perp L.ker) : ℂ) else 0 := by
  rw [sum_subspace_sign, CL.perp_perp]
  have h : linearPreimage L a + linearPreimage L b ∈ L.ker ↔ a = b := by
    rw [LinearMap.mem_ker, map_add, linearPreimage_mem_range L ha,
      linearPreimage_mem_range L hb, Weyl.add_eq_zero_iff_vec]
  simp only [h]

/-- Parseval for vector families supported on the range of a linear map, in any complex inner
product space. -/
theorem sum_norm_linearFourier_sq
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (T : (Fin n → F) → E)
    (hT : ∀ y, y ∉ L.range → T y = 0) :
    (Fintype.card (CL.perp L.ker) : ℝ)⁻¹ *
        (∑ v : CL.perp L.ker, ‖∑ y : Fin n → F,
          sgn (trDot v.1 (linearPreimage L y)) • T y‖ ^ 2) =
      ∑ y : Fin n → F, ‖T y‖ ^ 2 := by
  let G (v : CL.perp L.ker) : E :=
    ∑ y : Fin n → F, sgn (trDot v.1 (linearPreimage L y)) • T y
  have hexpand (v : CL.perp L.ker) : ⟪G v, G v⟫_ℂ =
      ∑ a : Fin n → F, ∑ b : Fin n → F,
        sgn (trDot v.1 (linearPreimage L a + linearPreimage L b)) * ⟪T a, T b⟫_ℂ := by
    dsimp only [G]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right, ← RCLike.star_def, star_sgn, trDot_add_right, sgn_add,
      mul_assoc]
  have hdiag (a b : Fin n → F) :
      (∑ v : CL.perp L.ker,
        sgn (trDot v.1 (linearPreimage L a + linearPreimage L b))) * ⟪T a, T b⟫_ℂ =
      if a = b then (Fintype.card (CL.perp L.ker) : ℂ) * ⟪T a, T a⟫_ℂ else 0 := by
    by_cases ha : a ∈ L.range
    · by_cases hb : b ∈ L.range
      · rw [sum_linear_fiber_sign L ha hb]
        split_ifs with hab
        · subst b; rfl
        · exact zero_mul _
      · rw [hT b hb]
        by_cases hab : a = b
        · exact False.elim (hb (hab ▸ ha))
        · simp [hab]
    · rw [hT a ha]
      simp
  have hsum : (∑ v : CL.perp L.ker, ⟪G v, G v⟫_ℂ) =
      (Fintype.card (CL.perp L.ker) : ℂ) * ∑ a : Fin n → F, ⟪T a, T a⟫_ℂ := by
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hdiag]
    simp
  have hreal : (∑ v : CL.perp L.ker, ‖G v‖ ^ 2) =
      (Fintype.card (CL.perp L.ker) : ℝ) * ∑ a : Fin n → F, ‖T a‖ ^ 2 := by
    have h := congrArg Complex.re hsum
    simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero] at h
    simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq] using h
  change (Fintype.card (CL.perp L.ker) : ℝ)⁻¹ * (∑ v, ‖G v‖ ^ 2) = _
  rw [hreal, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast (Fintype.card_pos (α := CL.perp L.ker)).ne'

/-- The readout/observable Parseval identity after any linear action on vectors. -/
theorem linear_measurement_parseval
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (f : Matrix (Fin n → F) (Fin n → F) ℂ →ₗ[ℂ] E) :
    (∑ y : Fin n → F, ‖f (synOf w L y)‖ ^ 2) =
      (Fintype.card (CL.perp L.ker) : ℝ)⁻¹ *
        (∑ v : CL.perp L.ker, ‖f (w v.1)‖ ^ 2) := by
  have h := sum_norm_linearFourier_sq L (fun y => f (synOf w L y))
    (fun y hy => by rw [synOf_eq_zero_of_not_mem_range w L y hy, map_zero])
  have hv (v : CL.perp L.ker) : f (w v.1) =
      ∑ y : Fin n → F, sgn (trDot v.1 (linearPreimage L y)) • f (synOf w L y) := by
    rw [linear_measurement_fourier w L v.1 v.2, map_sum]
    simp only [map_smul]
  simpa only [hv] using h.symm

section Model

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- Commute a register operator with `M` and apply the result to the state of a model whose
first player's algebra carries the register, `Matrix (Fin n → F) (Fin n → F) 𝒜`: a register
operator `P` is `smulKron 1 P`. -/
def commutatorAction (Ψ : BipartiteModel 𝒞 (Matrix (Fin n → F) (Fin n → F) 𝒜) ℬ)
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    Matrix (Fin n → F) (Fin n → F) ℂ →ₗ[ℂ] Ψ.H where
  toFun P := Ψ.π (Ψ.πA (M * smulKron 1 P - smulKron 1 P * M)) Ψ.ψ
  map_add' P Q := by
    simp only [smulKron_add_right, mul_add, add_mul, add_sub_add_comm, map_add,
      _root_.add_apply]
  map_smul' c P := by
    simp only [smulKron_smul_right, mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul,
      _root_.smul_apply, RingHom.id_apply]

/-- `lem:W`: the two commutator errors agree exactly, without a dimension factor. -/
theorem linear_measurement_commutator_parseval
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (Ψ : BipartiteModel 𝒞 (Matrix (Fin n → F) (Fin n → F) 𝒜) ℬ)
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (∑ y : Fin n → F, Ψ.stateSqNorm
      (M * smulKron 1 (synOf w L y) - smulKron 1 (synOf w L y) * M)) =
    (Fintype.card (CL.perp L.ker) : ℝ)⁻¹ *
      ∑ v : CL.perp L.ker, Ψ.stateSqNorm (M * smulKron 1 (w v.1) - smulKron 1 (w v.1) * M) :=
  linear_measurement_parseval w L (commutatorAction Ψ M)

/-- The same identity summed over outcomes and averaged over questions. -/
theorem linear_measurement_commutator_parseval_avg
    {X A : Type*} [Fintype X] [Fintype A]
    (D : X → ℝ)
    (w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ)
    (L : X → (Fin n → F) →ₗ[F] (Fin n → F))
    (Ψ : BipartiteModel 𝒞 (Matrix (Fin n → F) (Fin n → F) 𝒜) ℬ)
    (M : X → A → Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (∑ x, D x * ∑ a, ∑ y : Fin n → F, Ψ.stateSqNorm
      (M x a * smulKron 1 (synOf w (L x) y) - smulKron 1 (synOf w (L x) y) * M x a)) =
    ∑ x, D x * ((Fintype.card (CL.perp (L x).ker) : ℝ)⁻¹ *
      ∑ v : CL.perp (L x).ker, ∑ a,
        Ψ.stateSqNorm (M x a * smulKron 1 (w v.1) - smulKron 1 (w v.1) * M x a)) := by
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  simp_rw [linear_measurement_commutator_parseval]
  rw [← Finset.mul_sum, Finset.sum_comm]

end Model

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.EPRContraction -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Matrices of scalars on a register, and the contraction against a vector

A finite register `ι` adjoined to a Hilbert space `H` is the `ℓ²` sum
`OperatorMatrix.Ampl ι H` (`H ⊗ ℂ^ι`, the register the outer index). A matrix `R` of scalars on the
register acts on it as `R ⊗ 1_H`: `regAct R`, a unital `⋆`-algebra homomorphism from
`Matrix ι ι ℂ`, so that sums, products and adjoints of register matrices are computed on the
register alone. Two computations are all the analyses need of it.

* **On a product vector** `e ⊗ ξ` (`WithLp.toLp 2 fun i => e i • ξ`) it acts on the register's
  factor alone: `regAct R (e ⊗ ξ) = (R e) ⊗ ξ` (`regAct_toLp_smul`).
* **The rank-one matrix `|e⟩⟨f|` contracts**: it sends `θ` to `e ⊗ (∑_j f_j θ_j)`
  (`regAct_vecMulVec`). At the maximally entangled vector of a pair of registers this is the EPR
  contraction of the Pauli basis test's swap isometry: the range of `|EPR⟩⟨EPR| ⊗ 1` is the set of
  products `EPR ⊗ aux`, and the contraction is the `aux`.

And one link with the ancilla extension of a bipartite model
(`MIPRE/Foundations/AncillaModel.lean`): in `M.expand e`, whose space is `Ampl (α × β) M.H`, a
matrix of scalars `P` on the first player's register times one `Q` on the second's acts as the
register matrix `P ⊗ Q` (`BipartiteModel.expand_π_smulKron_one_mul`), whatever the model. So a
quadratic form of such a product on any vector of the extension is a quadratic form of `regAct`.
-/

noncomputable section

namespace MIPRE

open scoped InnerProductSpace Kronecker
open Matrix

namespace OperatorMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The matrices of scalars acting on the register** of `ℂ^ι ⊗ H`, `R ↦ R ⊗ 1_H`, as a unital
`⋆`-algebra homomorphism: the entrywise inclusion of the scalars, followed by the action of
operator matrices. -/
def regActHom : Matrix ι ι ℂ →⋆ₐ[ℂ] (Ampl ι H →L[ℂ] Ampl ι H) :=
  toCLMStarAlgHom.comp (mapMatrixStarAlgHom (StarAlgHom.ofId ℂ (H →L[ℂ] H)))

/-- **A matrix of scalars acting on the register** of `ℂ^ι ⊗ H`: `R ⊗ 1_H`. -/
def regAct (R : Matrix ι ι ℂ) : Ampl ι H →L[ℂ] Ampl ι H :=
  regActHom (ι := ι) (H := H) R

theorem regActHom_apply (R : Matrix ι ι ℂ) : regActHom (H := H) R = regAct R :=
  rfl

/-- `regAct R` is the operator matrix with the entries `R i j • 1`. -/
theorem regAct_eq_toCLM (R : Matrix ι ι ℂ) :
    regAct (H := H) R = toCLM (R.map fun r => r • (1 : H →L[ℂ] H)) := by
  show toCLM (R.map (algebraMap ℂ (H →L[ℂ] H))) = _
  exact congrArg toCLM (Matrix.ext fun i j => Algebra.algebraMap_eq_smul_one (R i j))

theorem regAct_mul (R S : Matrix ι ι ℂ) : regAct (H := H) (R * S) = regAct R * regAct S :=
  map_mul (regActHom (ι := ι) (H := H)) R S

theorem regAct_one : regAct (H := H) (1 : Matrix ι ι ℂ) = 1 :=
  map_one (regActHom (ι := ι) (H := H))

theorem regAct_conjTranspose (R : Matrix ι ι ℂ) : regAct (H := H) Rᴴ = star (regAct R) :=
  map_star (regActHom (ι := ι) (H := H)) R

theorem regAct_add (R S : Matrix ι ι ℂ) : regAct (H := H) (R + S) = regAct R + regAct S :=
  map_add (regActHom (ι := ι) (H := H)) R S

theorem regAct_smul (c : ℂ) (R : Matrix ι ι ℂ) : regAct (H := H) (c • R) = c • regAct R :=
  map_smul (regActHom (ι := ι) (H := H)) c R

theorem regAct_sum {κ : Type*} (s : Finset κ) (R : κ → Matrix ι ι ℂ) :
    regAct (H := H) (∑ k ∈ s, R k) = ∑ k ∈ s, regAct (R k) :=
  map_sum (regActHom (ι := ι) (H := H)) R s

/-- The register action of a self-adjoint idempotent is an orthogonal projection. -/
theorem isStarProjection_regAct {P : Matrix ι ι ℂ} (hsa : Pᴴ = P) (hid : P * P = P) :
    IsStarProjection (regAct (H := H) P) :=
  ⟨by rw [IsIdempotentElem, ← regAct_mul, hid], by
    rw [IsSelfAdjoint, ← regAct_conjTranspose, hsa]⟩

/-- The components of `regAct R θ`: `(R θ)_i = ∑_j R_{ij} θ_j`. -/
theorem regAct_apply (R : Matrix ι ι ℂ) (θ : Ampl ι H) (i : ι) :
    regAct R θ i = ∑ j, R i j • θ j := by
  rw [regAct_eq_toCLM, toCLM_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_apply, _root_.smul_apply, one_apply_eq_self]

/-- **On a product vector a register matrix acts on the register's factor alone**:
`(R ⊗ 1)(e ⊗ ξ) = (R e) ⊗ ξ`. -/
theorem regAct_toLp_smul (R : Matrix ι ι ℂ) (e : ι → ℂ) (ξ : H) :
    regAct R (WithLp.toLp 2 fun i => e i • ξ : Ampl ι H)
      = WithLp.toLp 2 fun i => (R *ᵥ e) i • ξ := by
  ext i
  rw [regAct_apply, PiLp.toLp_apply, mulVec, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.toLp_apply, smul_smul]

/-- **The contraction against a vector**: the rank-one register matrix `|e⟩⟨f|` sends `θ` to the
product vector `e ⊗ ∑_j f_j θ_j`. -/
theorem regAct_vecMulVec (e f : ι → ℂ) (θ : Ampl ι H) :
    regAct (vecMulVec e f) θ = WithLp.toLp 2 fun i => e i • ∑ j, f j • θ j := by
  ext i
  rw [regAct_apply, PiLp.toLp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_apply, smul_smul]

omit [DecidableEq ι] [CompleteSpace H] in
/-- **The norm of a product vector is the product of the norms.** -/
theorem norm_toLp_smul (e : ι → ℂ) (ξ : H) :
    ‖(WithLp.toLp 2 fun i => e i • ξ : Ampl ι H)‖ = ‖evec e‖ * ‖ξ‖ := by
  have h : ‖(WithLp.toLp 2 fun i => e i • ξ : Ampl ι H)‖ ^ 2 = (‖evec e‖ * ‖ξ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, evec, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.toLp_apply, PiLp.toLp_apply, norm_smul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h

end OperatorMatrix

open OperatorMatrix

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α × β → ℂ)

/-- **A matrix of scalars on the first player's register of an extension** acts as the register
matrix `P ⊗ 1`. -/
theorem expand_π_πA_smulKron_one (P : Matrix α α ℂ) :
    (M.expand e).π ((M.expand e).πA (smulKron 1 P)) = regAct (P ⊗ₖ (1 : Matrix β β ℂ)) := by
  rw [expand_πA_smulKron, map_one, expand_π_apply, regAct_eq_toCLM]
  congr 1
  ext p q
  rw [map_apply, liftLeft_apply, map_apply, kronecker_apply, one_apply]
  by_cases h : p.2 = q.2
  · rw [if_pos h, if_pos h, smulKron_apply, map_smul, map_one, mul_one]
  · rw [if_neg h, if_neg h, map_zero, mul_zero, zero_smul]

/-- **A matrix of scalars on the second player's register of an extension** acts as the register
matrix `1 ⊗ Q`. -/
theorem expand_π_πB_smulKron_one (Q : Matrix β β ℂ) :
    (M.expand e).π ((M.expand e).πB (smulKron 1 Q)) = regAct ((1 : Matrix α α ℂ) ⊗ₖ Q) := by
  rw [expand_πB_smulKron, map_one, expand_π_apply, regAct_eq_toCLM]
  congr 1
  ext p q
  rw [map_apply, liftRight_apply, map_apply, kronecker_apply, one_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h, if_pos h, smulKron_apply, map_smul, map_one, one_mul]
  · rw [if_neg h, if_neg h, map_zero, zero_mul, zero_smul]

/-- **A product of matrices of scalars on the two players' registers of an extension** acts as
the register matrix `P ⊗ Q`. -/
theorem expand_π_smulKron_one_mul (P : Matrix α α ℂ) (Q : Matrix β β ℂ) :
    (M.expand e).π ((M.expand e).πA (smulKron 1 P) * (M.expand e).πB (smulKron 1 Q))
      = regAct (P ⊗ₖ Q) := by
  rw [expand_πA_smulKron, expand_πB_smulKron, map_one, map_one, expand_π_apply,
    regAct_eq_toCLM]
  congr 1
  ext p q
  rw [map_apply, liftLeft_mul_liftRight, smulKron_apply, smulKron_apply, smul_mul_smul_comm,
    mul_one, map_apply, kronecker_apply, map_smul, map_one]

end BipartiteModel

end MIPRE

end
end

/- MIPRE.Foundations.Introspection.TwoSidedCommutation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Combining approximate commutations across a bipartite state

Transfer the second unitary to the other party, commute the first, and transfer back.
The POVM square-sum bound controls both transfer errors without an alphabet factor.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the four-link argument for a
state model, with the family in front a column contraction (`StateModel.IsColContraction`); the
bipartite version with the mirror of Alice's `V` on the second player's side, where it commutes
with everything of the first player's.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

section State

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {A : Type*} [Fintype A]

/-- The four-link commutation argument, with an arbitrary commuting mirror `W`. -/
theorem commutator_product_bound (M : A → 𝒞) (hM : Ψ.IsColContraction M)
    (U V W : 𝒞) (hU : star U * U = 1) (hW : star W * W = 1)
    (hWU : W * U = U * W) (hWM : ∀ a, W * M a = M a * W) :
    (∑ a, Ψ.snorm (M a * (U * V) - (U * V) * M a) ^ 2) ≤
      4 * (∑ a, Ψ.snorm (M a * U - U * M a) ^ 2) +
      4 * (∑ a, Ψ.snorm (M a * V - V * M a) ^ 2) +
      8 * Ψ.snorm (V - W) ^ 2 := by
  let P₀ a := M a * U * V
  let P₁ a := M a * U * W
  let P₂ a := U * M a * W
  let P₃ a := U * M a * V
  let P₄ a := U * V * M a
  have h01 : (∑ a, Ψ.snorm (P₀ a - P₁ a) ^ 2) ≤ Ψ.snorm (V - W) ^ 2 := by
    have h := Ψ.sum_snorm_sq_mul_le M hM (U * (V - W))
    simp only [Ψ.snorm_mul_of_isometry hU] at h
    convert h using 1
    congr 1
    funext a
    congr 2
    dsimp [P₀, P₁]
    noncomm_ring
  have h12 : (∑ a, Ψ.snorm (P₁ a - P₂ a) ^ 2) =
      ∑ a, Ψ.snorm (M a * U - U * M a) ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    have he : P₁ a - P₂ a = W * (M a * U - U * M a) := by
      dsimp [P₁, P₂]
      have h₁ : W * (M a * U) = M a * U * W := by
        rw [← mul_assoc, hWM, mul_assoc, hWU, ← mul_assoc]
      have h₂ : W * (U * M a) = U * M a * W := by
        rw [← mul_assoc, hWU, mul_assoc, hWM, ← mul_assoc]
      rw [mul_sub, h₁, h₂]
    rw [he, Ψ.snorm_mul_of_isometry hW]
  have h23 : (∑ a, Ψ.snorm (P₂ a - P₃ a) ^ 2) ≤ Ψ.snorm (V - W) ^ 2 := by
    have he a : P₂ a - P₃ a = U * (M a * (W - V)) := by
      dsimp [P₂, P₃]
      noncomm_ring
    simp_rw [he, Ψ.snorm_mul_of_isometry hU]
    exact (Ψ.sum_snorm_sq_mul_le M hM (W - V)).trans_eq
      (congrArg (fun x : ℝ => x ^ 2) (Ψ.snorm_sub_comm W V))
  have h34 : (∑ a, Ψ.snorm (P₃ a - P₄ a) ^ 2) =
      ∑ a, Ψ.snorm (M a * V - V * M a) ^ 2 := by
    have he a : P₃ a - P₄ a = U * (M a * V - V * M a) := by
      dsimp [P₃, P₄]
      noncomm_ring
    simp_rw [he, Ψ.snorm_mul_of_isometry hU]
  have h04 := Ψ.sum_snorm_sq_triangle univ P₀ P₂ P₄
  have h02 := Ψ.sum_snorm_sq_triangle univ P₀ P₁ P₂
  have h24 := Ψ.sum_snorm_sq_triangle univ P₂ P₃ P₄
  have hend : (∑ a, Ψ.snorm (M a * (U * V) - (U * V) * M a) ^ 2) =
      ∑ a, Ψ.snorm (P₀ a - P₄ a) ^ 2 := by simp only [P₀, P₄, mul_assoc]
  rw [hend]
  linarith

end State

section Bipartite

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  (Ψ : BipartiteModel 𝒞 𝒜 ℬ) {A : Type*} [Fintype A]

/-- The bipartite version: `W` is the second party's mirror of Alice's `V`. -/
theorem two_sided_commutation (M : POVMIn A 𝒜) (U V : 𝒜) (W : ℬ)
    (hU : star U * U = 1) (hW : star W * W = 1) :
    (∑ a, Ψ.stateSqNorm (M.op a * (U * V) - (U * V) * M.op a)) ≤
      4 * (∑ a, Ψ.stateSqNorm (M.op a * U - U * M.op a)) +
      4 * (∑ a, Ψ.stateSqNorm (M.op a * V - V * M.op a)) +
      8 * Ψ.xSqNorm V W := by
  have h := commutator_product_bound Ψ.toStateModel (fun a => Ψ.πA (M.op a))
    (Ψ.isColContraction_πA M) (Ψ.πA U) (Ψ.πA V) (Ψ.πB W)
    (by rw [← map_star, ← map_mul, hU, map_one]) (by rw [← map_star, ← map_mul, hW, map_one])
    (Ψ.commute U W).eq.symm (fun a => (Ψ.commute (M.op a) W).eq.symm)
  have e : ∀ X : 𝒜, Ψ.stateSqNorm X = Ψ.snorm (Ψ.πA X) ^ 2 := fun X => rfl
  simpa only [e, BipartiteModel.xSqNorm, BipartiteModel.xNorm, map_mul, map_sub] using h

/-- Independent conditional unitary distributions preserve the same explicit constants. -/
theorem two_sided_commutation_avg {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]
    (D : X → ℝ) (hD : ∀ x, 0 ≤ D x)
    (μ : X → I → ℝ) (ν : X → J → ℝ)
    (hμ0 : ∀ x i, 0 ≤ μ x i) (hν0 : ∀ x j, 0 ≤ ν x j)
    (hμ1 : ∀ x, ∑ i, μ x i = 1) (hν1 : ∀ x, ∑ j, ν x j = 1)
    (M : X → POVMIn A 𝒜) (U : X → I → 𝒜) (V : X → J → 𝒜) (W : X → J → ℬ)
    (hU : ∀ x i, star (U x i) * U x i = 1) (hW : ∀ x j, star (W x j) * W x j = 1) :
    (∑ x, D x * ∑ i, μ x i * ∑ j, ν x j * ∑ a,
      Ψ.stateSqNorm ((M x).op a * (U x i * V x j) - (U x i * V x j) * (M x).op a)) ≤
      4 * (∑ x, D x * ∑ i, μ x i * ∑ a,
        Ψ.stateSqNorm ((M x).op a * U x i - U x i * (M x).op a)) +
      4 * (∑ x, D x * ∑ j, ν x j * ∑ a,
        Ψ.stateSqNorm ((M x).op a * V x j - V x j * (M x).op a)) +
      8 * (∑ x, D x * ∑ j, ν x j * Ψ.xSqNorm (V x j) (W x j)) := by
  have hpoint x i j := two_sided_commutation Ψ (M x) (U x i) (V x j) (W x j)
    (hU x i) (hW x j)
  calc
    _ ≤ ∑ x, D x * ∑ i, μ x i * ∑ j, ν x j *
        (4 * (∑ a, Ψ.stateSqNorm ((M x).op a * U x i - U x i * (M x).op a)) +
        4 * (∑ a, Ψ.stateSqNorm ((M x).op a * V x j - V x j * (M x).op a)) +
        8 * Ψ.xSqNorm (V x j) (W x j)) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hD x)
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hμ0 x i)
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpoint x i j) (hν0 x j)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      have hconst (x : X) (r : ℝ) : (∑ j, ν x j * r) = r := by
        rw [← Finset.sum_mul, hν1, one_mul]
      have hconst' (x : X) (r : ℝ) : (∑ i, μ x i * r) = r := by
        rw [← Finset.sum_mul, hμ1, one_mul]
      simp_rw [hconst, hconst']
      simp only [mul_left_comm (b := (4 : ℝ)), mul_left_comm (b := (8 : ℝ)),
        ← Finset.mul_sum]

end Bipartite

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.SamplingTests -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Sampling tests after answer coarse-graining

The selection probability is retained explicitly. The question map need not
be injective: many sampler seeds may give the same question pair. Prefix
coarse-graining is done on the acceptance predicate, before passing to squared
distance, so no answer-fibre cardinality enters the error.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical

set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {X Y A B C J : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- A tested equality of processed answers gives averaged cross-party closeness, including
all output values of the processing maps. -/
theorem agreement_subtest_average (G : Game X Y A B) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue G MA MB ≤ ε)
    (D : J → ℝ) (hD : ∀ j, 0 ≤ D j) (q : J → X × Y)
    {c : ℝ} (hc : 0 < c)
    (hpush : ∀ p : X × Y, c * ∑ j ∈ univ.filter (fun j => q j = p), D j ≤ G.μ p.1 p.2)
    (f : J → A → C) (g : J → B → C)
    (hcheck : ∀ j a b, G.D (q j).1 (q j).2 a b = true → f j a = g j b) :
    (∑ j, D j * ∑ z, Ψ.xSqNorm (((MA (q j).1).map (f j)).op z)
      (((MB (q j).2).map (g j)).op z)) ≤ 2 * (ε / c) := by
  have hcond := Ψ.sum_condFail_le_of_pushforward hΨ hfail D q hc hpush
  have hpoint j := Ψ.xSqNorm_sum_le_condFail (G := G) (MA := MA) (MB := MB)
    hΨ (f j) (g j) (hcheck j)
  calc
    _ ≤ ∑ j, D j * (2 * Ψ.condFail G MA MB (q j).1 (q j).2) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpoint j) (hD j)
    _ = 2 * ∑ j, D j * Ψ.condFail G MA MB (q j).1 (q j).2 := by
      simp only [mul_left_comm (b := (2 : ℝ)), ← Finset.mul_sum]
    _ ≤ 2 * (ε / c) := mul_le_mul_of_nonneg_left hcond (by norm_num)

/-- The Pauli sampling test remains sound after replacing the tested Pauli measurement
by its ideal one. The explicit loss is `2 η + 4 ε / c`. -/
theorem sampling_pauli_estimate (G : Game X Y A B) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue G MA MB ≤ ε)
    (D : J → ℝ) (hD : ∀ j, 0 ≤ D j) (q : J → X × Y)
    {c : ℝ} (hc : 0 < c)
    (hpush : ∀ p : X × Y, c * ∑ j ∈ univ.filter (fun j => q j = p), D j ≤ G.μ p.1 p.2)
    (f : J → A → C) (g : J → B → C)
    (hcheck : ∀ j a b, G.D (q j).1 (q j).2 a b = true → f j a = g j b)
    (P : J → C → 𝒜) {η : ℝ}
    (hP : ∑ j, D j * ∑ z, Ψ.stateSqNorm (P j z - ((MA (q j).1).map (f j)).op z) ≤ η) :
    (∑ j, D j * ∑ z, Ψ.xSqNorm (P j z) (((MB (q j).2).map (g j)).op z)) ≤
      2 * η + 4 * (ε / c) := by
  have htest := agreement_subtest_average Ψ G hΨ MA MB hfail D hD q hc hpush f g hcheck
  have hpoint j := Ψ.sum_xSqNorm_le_of_two_step (P j)
    (fun z => ((MA (q j).1).map (f j)).op z)
    (fun z => ((MB (q j).2).map (g j)).op z) le_rfl le_rfl
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) =>
    mul_le_mul_of_nonneg_left (hpoint j) (hD j)
  simp only [mul_add, Finset.sum_add_distrib,
    mul_left_comm (b := (2 : ℝ)), ← Finset.mul_sum] at hsum
  linarith

section Prefix

variable {F ι O : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O] {ℓ : ℕ}

/-- The introspection sampling test, at every CL prefix. The output sum is over the entire
ambient answer alphabet, including vectors outside the marginal CL image. -/
theorem sampling_prefix_estimate (G : Game X Y ((ι → F) × O) ((ι → F) × O))
    (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : X → POVMIn ((ι → F) × O) 𝒜) (MB : Y → POVMIn ((ι → F) × O) ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue G MA MB ≤ ε)
    (D : J → ℝ) (hD : ∀ j, 0 ≤ D j) (q : J → X × Y)
    {c : ℝ} (hc : 0 < c)
    (hpush : ∀ p : X × Y, c * ∑ j ∈ univ.filter (fun j => q j = p), D j ≤ G.μ p.1 p.2)
    (P : J → CL.CLFun F ι ℓ) (hP : ∀ j, (P j).SupportedOn univ)
    (hcheck : ∀ j a b, G.D (q j).1 (q j).2 a b = true → a = ((P j).eval b.1, b.2))
    (k : ℕ) :
    (∑ j, D j * ∑ z : (ι → F) × O, Ψ.xSqNorm
      (((MA (q j).1).map (fun a => ((P j).outputPrefix k a.1, a.2))).op z)
      (((MB (q j).2).map (fun b => (((P j).truncate k).eval b.1, b.2))).op z)) ≤
        2 * (ε / c) := by
  apply agreement_subtest_average Ψ G hΨ MA MB hfail D hD q hc hpush
  intro j a b hab
  rw [hcheck j a b hab]
  exact Prod.ext ((hP j).outputPrefix_eval k b.1) rfl

end Prefix

/-- A coarse-grained outcome outside the image has exactly the zero operator. -/
theorem mapped_operator_zero_of_not_range (N : POVMIn B ℬ) (g : B → C) {z : C}
    (hz : z ∉ Set.range g) : (N.map g).op z = 0 := by
  rw [POVMIn.map_op]
  have hf : univ.filter (fun b => g b = z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hz ⟨b, (Finset.mem_filter.mp hb).2⟩
  rw [hf, Finset.sum_empty]

/-- The consistency estimate controls the total squared weight of all impossible answers.
No restriction to the honest image is made in a later use of the sampling estimate. -/
theorem off_range_weight_le (M : POVMIn C 𝒜) (N : POVMIn B ℬ) (g : B → C) :
    (∑ z ∈ univ.filter (fun z => z ∉ Set.range g), Ψ.stateSqNorm (M.op z)) ≤
      ∑ z, Ψ.xSqNorm (M.op z) ((N.map g).op z) := by
  calc
    _ = ∑ z ∈ univ.filter (fun z => z ∉ Set.range g), Ψ.xSqNorm (M.op z) ((N.map g).op z) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [mapped_operator_zero_of_not_range N g (Finset.mem_filter.mp hz).2]
      simp only [BipartiteModel.xSqNorm, BipartiteModel.xNorm, map_zero, sub_zero,
        BipartiteModel.stateSqNorm, BipartiteModel.stateNorm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun z _ _ => Ψ.xSqNorm_nonneg _ _)

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.ClockedQueryProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Polynomial-time source calls with an explicit unary resource

The outer verifier computes its exponential clock once. Passing that clock
as unary data makes each bounded source query a genuine `PolyTimeFun`, so
matrix-column queries and attained-prefix scans can use the existing bounded
map and fold combinators. No polynomial bound in the binary clock is claimed.
-/

noncomputable section
namespace MIPRE.Introspection.ClockedQuery
open Cost Cost.PolyTimeFun

def run (U : ClockedUniversalMachine) : PolyTimeFun (Unary × Prog × Data) Data where
  toFun p := clockedResult p.2.1 p.2.2 p.1.length
  code := U.univT
  closed := U.closed
  timeBound := U.bound
  computes p := by
    rcases p with ⟨budget, source, input⟩
    obtain ⟨t, ht, hr⟩ := U.run source input budget.length
    have hb : encode budget = Data.ofNat budget.length := by
      rw [← unary_length budget, encode_unary]
      simp
    have hs : budget.length + esize source + input.size ≤ esize (budget, source, input) := by
      simp only [esize_prod, esize_data]
      have he : esize budget = 2 * budget.length + 1 := by
        rw [esize, hb, Data.size_ofNat]
      omega
    refine ⟨t, ht.trans (polynomial_eval_mono U.bound hs), ?_⟩
    simpa only [encode_prod, hb, encode_data] using hr

@[simp] theorem run_apply (U : ClockedUniversalMachine) (budget : Unary)
    (source : Prog) (input : Data) :
    run U (budget, source, input) = clockedResult source input budget.length := rfl

end MIPRE.Introspection.ClockedQuery
end

end

/- MIPRE.Foundations.Introspection.RegisterModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The EPR register in a bipartite model

Introspection's soundness analysis runs on a state `|EPR_I⟩ ⊗ |ξ⟩`: a maximally entangled
register `I`, shared by the two players, next to whatever else they hold. In the tensor-product
model `ξ` is a vector of `ℂ^{H} ⊗ ℂ^{K}` and the players' operators are matrices on
`ℂ^{I} ⊗ ℂ^{H}` and `ℂ^{I} ⊗ ℂ^{K}` (`MIPRE.Introspection.registerState`). Phase 4 of
`planning/mipco-track.md` keeps the register and abstracts the rest: `ξ` becomes a bipartite model
`N`, and the state `|EPR_I⟩ ⊗ |ξ⟩` its extension by the register (`BipartiteModel.reg`, the
ancilla extension of `MIPRE/Foundations/AncillaModel.lean` in the vector `registerEPR I`). The
first player's operators are then the `I × I` matrices over the first player's algebra of `N`,
the second's over the second's; a matrix `P` on the register acting as `P ⊗ 1` is `smulKron 1 P`.

* **The mirror identity** (`reg_mirror`, `reg_mirror_smulKron`): an operator `P` on the first
  player's register acts on the state as its transpose on the second player's. This is the
  switching trick of the analysis, and it is exact in any model, the register being a matrix
  factor.
* **The register is carried along bijections** (`regRelabel`), **split** into two registers
  (`regSplit`), and **extended** by one on which nothing acts (`regExtend`), each by a local
  isometry carrying the state exactly (`MIPRE/Foundations/AncillaIsometry.lean`); and the players
  are exchanged (`regSwap`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- The maximally entangled state, indexed by an arbitrary finite basis. -/
def registerEPR (I : Type*) [Fintype I] [DecidableEq I] : I × I → ℂ :=
  fun p => if p.1 = p.2 then (((Real.sqrt (Fintype.card I))⁻¹ : ℝ) : ℂ) else 0

/-- The finite-basis EPR definition agrees literally with the Weyl-register definition. -/
theorem registerEPR_eq_weyl {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    registerEPR (ι → F) = Weyl.epr (F := F) (n := ι) := rfl

/-- Simultaneous relabelling of both EPR halves leaves the state unchanged. -/
theorem registerEPR_equiv (e : I ≃ J) :
    registerEPR J ∘ e.prodCongr e = registerEPR I := by
  funext p
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    registerEPR, e.injective.eq_iff,
    Fintype.card_congr e]

/-- EPR on a product basis factors exactly into the two EPR states. -/
theorem registerEPR_prod :
    registerEPR (I × J) = expVec (registerEPR I) (registerEPR J) := by
  funext p
  obtain ⟨⟨i, j⟩, ⟨i', j'⟩⟩ := p
  simp only [registerEPR, expVec, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), _root_.mul_inv_rev, Complex.ofReal_mul]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, mul_comm]

/-- Unit normalization for a nonempty finite EPR basis. -/
theorem registerEPR_norm [Nonempty I] : ‖evec (registerEPR I)‖ = 1 := by
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card I) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  rw [evec, EuclideanSpace.norm_eq]
  simp only [registerEPR, Fintype.sum_prod_type]
  simp only [apply_ite norm, norm_zero, zero_pow (by decide : 2 ≠ 0),
    ite_pow, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc.le]
  rw [mul_inv_cancel₀ hc.ne', Real.sqrt_one]

/-- The EPR state is symmetric under the exchange of its halves. -/
theorem registerEPR_swap (p : I × I) : registerEPR I p.swap = registerEPR I p := by
  simp only [registerEPR, Prod.fst_swap, Prod.snd_swap, eq_comm]

/-- **The mirror identity of the EPR state**: an operator on the first half acts on the state as
its transpose on the second half. -/
theorem kron_one_mulVec_registerEPR (P : Matrix I I ℂ) :
    (P ⊗ₖ (1 : Matrix I I ℂ)) *ᵥ registerEPR I = ((1 : Matrix I I ℂ) ⊗ₖ Pᵀ) *ᵥ registerEPR I := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    transpose_apply, registerEPR, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ## Splitting a register of block matrices -/

section Split

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- **The reindexing of block matrices along `e : I ≃ J × R`**: a block matrix over `J` of block
matrices over `R`, read as a block matrix over `I`. It is the players' homomorphism of the
register splitting `BipartiteModel.regSplit`, and depends on nothing else. -/
def regSplitHom (e : I ≃ J × R) : Matrix J J (Matrix R R A) →⋆ₙₐ[ℂ] Matrix I I A :=
  (submatrixHom e).comp compHom

/-- Its inverse: a block matrix over `I` as a block matrix over `J` of block matrices over `R`. -/
def regSplitInvHom (e : I ≃ J × R) : Matrix I I A →⋆ₙₐ[ℂ] Matrix J J (Matrix R R A) :=
  uncompHom.comp (submatrixHom e.symm)

theorem regSplitHom_apply (e : I ≃ J × R) (X : Matrix J J (Matrix R R A)) (i i' : I) :
    regSplitHom e X i i' = X (e i).1 (e i').1 (e i).2 (e i').2 := rfl

theorem regSplitInvHom_apply (e : I ≃ J × R) (X : Matrix I I A) (j j' : J) (r r' : R) :
    regSplitInvHom e X j j' r r' = X (e.symm (j, r)) (e.symm (j', r')) := rfl

@[simp]
theorem regSplitHom_inv (e : I ≃ J × R) (X : Matrix I I A) :
    regSplitHom e (regSplitInvHom e X) = X := by
  ext i i'
  rw [regSplitHom_apply, regSplitInvHom_apply, Prod.mk.eta, Prod.mk.eta, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

@[simp]
theorem regSplitInvHom_hom (e : I ≃ J × R) (X : Matrix J J (Matrix R R A)) :
    regSplitInvHom e (regSplitHom e X) = X := by
  ext j j' r r'
  rw [regSplitInvHom_apply, regSplitHom_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem regSplitHom_one (e : I ≃ J × R) : regSplitHom e (1 : Matrix J J (Matrix R R A)) = 1 := by
  simp only [regSplitHom, NonUnitalStarAlgHom.comp_apply, compHom_one, submatrixHom_one]

theorem regSplitInvHom_one (e : I ≃ J × R) : regSplitInvHom e (1 : Matrix I I A) = 1 := by
  rw [← regSplitHom_one e, regSplitInvHom_hom]

/-- **Extending a register of block matrices** along `e : I ≃ J × R` by a register `R` on which
nothing acts: `X ↦ X ⊗ 1_R`, read along `e`. It is the players' homomorphism of the register
extension `BipartiteModel.regExtend`, and depends on nothing else. -/
def regExtendHom (e : I ≃ J × R) : Matrix J J A →⋆ₙₐ[ℂ] Matrix I I A :=
  (submatrixHom (e.trans (Equiv.prodComm J R))).comp (compHom.comp diagHom)

theorem regExtendHom_one (e : I ≃ J × R) : regExtendHom e (1 : Matrix J J A) = 1 := by
  simp only [regExtendHom, NonUnitalStarAlgHom.comp_apply, diagHom_one, compHom_one,
    submatrixHom_one]

end Split

end MIPRE.Introspection

namespace MIPRE.BipartiteModel

open Introspection OperatorMatrix Matrix
open scoped Kronecker

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (N : BipartiteModel 𝒞 𝒜 ℬ)
variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- **The register model**: `N` with an EPR register `I` adjoined for the two players, in the
state `|EPR_I⟩ ⊗ ψ`. The first player's operators are the `I × I` matrices over the first
player's algebra of `N`, the second's over the second's. -/
abbrev reg (I : Type*) [Fintype I] [DecidableEq I] :
    BipartiteModel (Matrix (I × I) (I × I) 𝒞) (Matrix I I 𝒜) (Matrix I I ℬ) :=
  N.expand (registerEPR I)

/-- The state of the register model has the norm of the state of `N`. -/
theorem norm_reg_ψ [Nonempty I] : ‖(N.reg I).ψ‖ = ‖N.ψ‖ := by
  rw [norm_expand_state, registerEPR_norm, one_mul]

/-- **The mirror identity in the register model**: the first player's register operator
`X ⊗ P` acts on the state as `X ⊗ 1` for the first player times `1 ⊗ Pᵀ` for the second. -/
theorem reg_mirror_smulKron (X : 𝒜) (P : Matrix I I ℂ) :
    (N.reg I).π ((N.reg I).πA (smulKron X P)) (N.reg I).ψ =
      (N.reg I).π ((N.reg I).πA (smulKron X 1) * (N.reg I).πB (smulKron 1 Pᵀ)) (N.reg I).ψ := by
  have h1 : (N.reg I).πA (smulKron X P) =
      (N.reg I).πA (smulKron X P) * (N.reg I).πB (smulKron (1 : ℬ) (1 : Matrix I I ℂ)) := by
    rw [smulKron_one_one, map_one, mul_one]
  rw [h1, expand_π_smulKron_ψ, expand_π_smulKron_ψ, kron_one_mulVec_registerEPR]

/-- **The mirror identity**: a matrix `P` on the first player's register acts on the state as
its transpose on the second player's. -/
theorem reg_mirror (P : Matrix I I ℂ) :
    (N.reg I).π ((N.reg I).πA (smulKron 1 P)) (N.reg I).ψ =
      (N.reg I).π ((N.reg I).πB (smulKron 1 Pᵀ)) (N.reg I).ψ := by
  rw [reg_mirror_smulKron, smulKron_one_one, map_one, one_mul]

/-! ## Moving the register -/

/-- **Relabelling the register** along a bijection `f : I ≃ J`: the register model on `J` into
the register model on `I`, the players' operators relabelled by `f`. -/
def regRelabel (f : I ≃ J) : LocalIsometry (N.reg J) (N.reg I) :=
  N.relabel (registerEPR J) (registerEPR I) f f

theorem regRelabel_W_ψ (f : I ≃ J) : (N.regRelabel f).W (N.reg J).ψ = (N.reg I).ψ :=
  N.relabel_W_ψ _ _ f f fun p => (congrFun (registerEPR_equiv f) p).symm

@[simp]
theorem regRelabel_ΦA (f : I ≃ J) (X : Matrix J J 𝒜) :
    (N.regRelabel f).ΦA X = X.submatrix f f := rfl

@[simp]
theorem regRelabel_ΦB (f : I ≃ J) (Y : Matrix J J ℬ) :
    (N.regRelabel f).ΦB Y = Y.submatrix f f := rfl

/-- **Splitting the register** along `e : I ≃ J × R`: the register model on `J` over the register
model on `R` into the register model on `I`, the players' block matrices of block matrices read
as block matrices along `e`. -/
def regSplit (e : I ≃ J × R) : LocalIsometry ((N.reg R).reg J) (N.reg I) :=
  (N.relabel (registerEPR (J × R)) (registerEPR I) e e).comp
    (N.assoc (registerEPR R) (registerEPR J) (registerEPR (J × R)))

theorem regSplit_W_ψ (e : I ≃ J × R) : (N.regSplit e).W ((N.reg R).reg J).ψ = (N.reg I).ψ :=
  LocalIsometry.comp_W_ψ
    (N.assoc_W_ψ _ _ _ fun q => by rw [registerEPR_prod]; rfl)
    (N.relabel_W_ψ _ _ e e fun p => (congrFun (registerEPR_equiv e) p).symm)

theorem regSplit_ΦA_eq (e : I ≃ J × R) : (N.regSplit e).ΦA = regSplitHom e := rfl

/-- **Extending the register** along `e : I ≃ J × R` by a register `R` on which nothing acts: the
register model on `J` into the register model on `I`, an operator `X` on `J` becoming `X ⊗ 1_R`
read along `e`. -/
def regExtend [Nonempty R] (e : I ≃ J × R) : LocalIsometry (N.reg J) (N.reg I) :=
  (N.relabel (registerEPR (R × J)) (registerEPR I) (e.trans (Equiv.prodComm J R))
      (e.trans (Equiv.prodComm J R))).comp
    ((N.assoc (registerEPR J) (registerEPR R) (registerEPR (R × J))).comp
      ((N.reg J).inert (registerEPR R) registerEPR_norm))

theorem regExtend_W_ψ [Nonempty R] (e : I ≃ J × R) :
    (N.regExtend e).W (N.reg J).ψ = (N.reg I).ψ :=
  LocalIsometry.comp_W_ψ
    (LocalIsometry.comp_W_ψ ((N.reg J).inert_W_ψ _ _)
      (N.assoc_W_ψ _ _ _ fun q => by rw [registerEPR_prod]; rfl))
    (N.relabel_W_ψ _ _ _ _ fun p =>
      (congrFun (registerEPR_equiv (e.trans (Equiv.prodComm J R))) p).symm)

theorem regExtend_ΦA_eq [Nonempty R] (e : I ≃ J × R) : (N.regExtend e).ΦA = regExtendHom e :=
  rfl

/-- **Exchanging the players** of the register model. -/
def regSwap : LocalIsometry (N.reg I).swap (N.swap.reg I) :=
  N.swapExpand (registerEPR I) (registerEPR I)

theorem regSwap_W_ψ : (N.regSwap (I := I)).W (N.reg I).swap.ψ = (N.swap.reg I).ψ :=
  N.swapExpand_W_ψ _ _ fun p => (registerEPR_swap p).symm

@[simp]
theorem regSwap_ΦA (Y : Matrix I I ℬ) : (N.regSwap (I := I)).ΦA Y = Y := rfl

@[simp]
theorem regSwap_ΦB (X : Matrix I I 𝒜) : (N.regSwap (I := I)).ΦB X = X := rfl

end MIPRE.BipartiteModel

end
end

/- MIPRE.Foundations.Introspection.ComposedTwirl -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Composed twirling from two commutator estimates

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
  {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]

/-- Successive twirls equal the twirl by the independently sampled product. -/
theorem unitaryTwirl_comp (μ : I → ℝ) (ν : J → ℝ) (U : I → 𝒜) (V : J → 𝒜) (M : 𝒜) :
    unitaryTwirl ν V (unitaryTwirl μ U M) =
      unitaryTwirl (fun p : I × J => μ p.1 * ν p.2) (fun p => V p.2 * U p.1) M := by
  classical
  simp only [unitaryTwirl, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_smul, Fintype.sum_prod_type, star_mul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (ν j : ℂ) (μ i : ℂ)]
  congr 1
  noncomm_ring

/-- Two reflective twirls stay close if each commutator is small and the second has an exact
mirror. -/
theorem composed_twirl_dist_le [PartialOrder 𝒜] [StarOrderedRing 𝒜] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
    (μ : I → ℝ) (ν : J → ℝ)
    (hμ0 : ∀ i, 0 ≤ μ i) (hν0 : ∀ j, 0 ≤ ν j)
    (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ j, ν j = 1)
    (M : POVMIn A 𝒜) (U : I → 𝒜) (V : J → 𝒜) (W : J → ℬ)
    (hUsa : ∀ i, star (U i) = U i) (hUid : ∀ i, U i * U i = 1)
    (hVsa : ∀ j, star (V j) = V j) (hVid : ∀ j, V j * V j = 1)
    (hW : ∀ j, star (W j) * W j = 1) (hmirror : ∀ j, Ψ.xSqNorm (V j) (W j) = 0) :
    (∑ a, Ψ.stateSqNorm (unitaryTwirl ν V (unitaryTwirl μ U (M.op a)) - M.op a)) ≤
      4 * (∑ i, μ i * ∑ a, Ψ.stateSqNorm (M.op a * U i - U i * M.op a)) +
      4 * (∑ j, ν j * ∑ a, Ψ.stateSqNorm (M.op a * V j - V j * M.op a)) := by
  classical
  have hprob : (∑ p : I × J, μ p.1 * ν p.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hν1, mul_one]
    exact hμ1
  have hprod (p : I × J) : star (V p.2 * U p.1) * (V p.2 * U p.1) = 1 := by
    rw [star_mul, hUsa, hVsa, mul_assoc, ← mul_assoc (V p.2), hVid, one_mul, hUid]
  have hprod' (p : I × J) : (V p.2 * U p.1) * star (V p.2 * U p.1) = 1 := by
    rw [star_mul, hUsa, hVsa, mul_assoc, ← mul_assoc (U p.1), hUid, one_mul, hVid]
  have hJ := unitaryTwirl_outcome_dist_le Ψ (fun _ : Unit => (1 : ℝ)) (by simp)
    (fun _ (p : I × J) => μ p.1 * ν p.2) (fun _ p => mul_nonneg (hμ0 p.1) (hν0 p.2))
    (fun _ => hprob) (fun _ p => V p.2 * U p.1) (fun _ p => hprod p) (fun _ p => hprod' p)
    (fun _ a => M.op a)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, star_mul, hUsa, hVsa] at hJ
  have hC := two_sided_commutation_avg Ψ (fun _ : Unit => (1 : ℝ)) (by simp)
    (fun _ => μ) (fun _ => ν) (fun _ => hμ0) (fun _ => hν0)
    (fun _ => hμ1) (fun _ => hν1) (fun _ => M) (fun _ => U) (fun _ => V) (fun _ => W)
    (fun _ i => by rw [hUsa, hUid]) (fun _ => hW)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hmirror, mul_zero,
    Finset.sum_const_zero, add_zero] at hC
  simp_rw [unitaryTwirl_comp]
  refine hJ.trans ?_
  simpa only [Fintype.sum_prod_type, mul_assoc, Finset.mul_sum] using hC

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.EPR -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Exactly consistent Pauli readouts with arbitrary ancillary states

In a bipartite model (Phase 4 of `planning/mipco-track.md`) the ancillary state is a model `Ξ`,
and the EPR state on the sampled register is adjoined to it: the register model
`Ξ.reg (Fin n → F)` (`BipartiteModel.reg`), whose state has the norm of `Ξ`'s
(`BipartiteModel.norm_reg_ψ`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl
open scoped Kronecker

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Exact consistency survives adjoining any bipartite ancillary state. -/
theorem mirror_expand (ψ : V × W → ℂ) (P : Matrix V V ℂ) (Q : Matrix W W ℂ)
    (h : stateVec ψ P = stateVecB ψ Q) :
    (Ξ.expand ψ).π ((Ξ.expand ψ).πA (smulKron 1 P)) (Ξ.expand ψ).ψ =
      (Ξ.expand ψ).π ((Ξ.expand ψ).πB (smulKron 1 Q)) (Ξ.expand ψ).ψ := by
  have hbase := congrArg WithLp.ofLp h
  change (P ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ ψ = ((1 : Matrix V V ℂ) ⊗ₖ Q) *ᵥ ψ at hbase
  have h1 : (Ξ.expand ψ).πA (smulKron 1 P) =
      (Ξ.expand ψ).πA (smulKron 1 P) * (Ξ.expand ψ).πB (smulKron (1 : ℬ) (1 : Matrix W W ℂ)) := by
    rw [smulKron_one_one, map_one, mul_one]
  have h2 : (Ξ.expand ψ).πB (smulKron 1 Q) =
      (Ξ.expand ψ).πA (smulKron (1 : 𝒜) (1 : Matrix V V ℂ)) * (Ξ.expand ψ).πB (smulKron 1 Q) := by
    rw [smulKron_one_one, map_one, one_mul]
  rw [h1, h2, BipartiteModel.expand_π_smulKron_ψ, BipartiteModel.expand_π_smulKron_ψ, hbase]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {n : ℕ}

/-- A coarse-grained eigenbasis measurement of a symmetric family is symmetric. -/
theorem synOf_transpose {w : (Fin n → F) → Matrix (Fin n → F) (Fin n → F) ℂ}
    (hw : ∀ a, (w a)ᵀ = w a) {C : Type*} [DecidableEq C] (φ : (Fin n → F) → C) (o : C) :
    (synOf w φ o)ᵀ = synOf w φ o := by
  rw [synOf, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [proj_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_smul, hw a]

/-- The same `X` Pauli on the two EPR halves is an exact mirror, with arbitrary ancillas. -/
theorem reg_wX_mirror (v : Fin n → F) :
    (Ξ.reg (Fin n → F)).xSqNorm (smulKron 1 (wX v)) (smulKron 1 (wX v)) = 0 := by
  have h := Ξ.reg_mirror (wX v)
  rw [wX_transpose] at h
  rw [BipartiteModel.xSqNorm, BipartiteModel.xNorm, StateModel.snorm, Op.snorm, map_sub,
    _root_.sub_apply, h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- A coarse-grained `Z` readout has the same exact mirror. -/
theorem reg_readout_mirror (L : (Fin n → F) →ₗ[F] (Fin n → F)) (y : Fin n → F) :
    (Ξ.reg (Fin n → F)).π ((Ξ.reg (Fin n → F)).πA (smulKron 1 (synOf wZ L y)))
        (Ξ.reg (Fin n → F)).ψ =
      (Ξ.reg (Fin n → F)).π ((Ξ.reg (Fin n → F)).πB (smulKron 1 (synOf wZ L y)))
        (Ξ.reg (Fin n → F)).ψ := by
  have h := Ξ.reg_mirror (synOf wZ L y)
  rwa [synOf_transpose wZ_transpose] at h

end MIPRE.Introspection

end

end


