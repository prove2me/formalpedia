-- Prove2me | Definitions.hex_0c.hex_f9.Def_IspL2_Blocks
-- name    : IspL2_Blocks
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T19:34:24.75902+00:00
-- url     : https://prove2.me/theorems/0cf943bc-06d2-5b1d-b6fc-136bea26767c
-- title:
--   Blocks, slots, and the constant $L(t)$ for the $\\ell^2$ invariant-subspace construction
-- statement:
--   Infrastructure for the $\ell^2$ invariant-subspace counterexample (blocks and slots, paper \S2).
--
--   A **block** is a pair $(K,t)$: $K$ a finite-dimensional complex Hilbert space, $t : K \to K$ a bounded
--   operator that is nilpotent with a cyclic vector $e$ (so $e, te, \ldots, t^{d-1}e$ is a basis of $K$,
--   $\dim K = d$, and $t^d = 0$). Write $\mathrm{Alg}_2(t) = t^2 \mathbb{C}[t]$ for the ideal of operators
--   given by polynomials in $t$ divisible by $t^2$, and
--
--   $$I_1(t) = \{A \in t^2\mathbb{C}[t] : \|A\| \le 1\}.$$
--
--   Each $A \in I_1(t)$ can be written $A = p_A(t)\, t^2$ with $p_A = \sum_{i<d-2} c_i z^i$, and
--   $\sum (i+1)\,|c_i|$ is a norm on the finite-dimensional space $t^2\mathbb{C}[t]$; the bundle defines the
--   weights $l_1(p) = \sum_i |c_i|$ and $ell(p) = \sum_i i\,|c_i|$ (so $\sum (i+1)|c_i| = l_1 + ell$), the
--   predicate $\mathrm{CoeffBound}(t, L)$ ($L \ge 1$ bounds $\sum(i+1)|c_i|$ on $I_1(t)$), and the constant
--   $L(t) = \mathrm{Lconst}\ t \ge 1$ chosen so that $\mathrm{CoeffBound}(t, L(t))$ holds. Since
--   $\|X^k - Y^k\| \le k\|X - Y\|$ for contractions $X, Y$, one has for $\sum (i+1)|c_i| \le L$:
--
--   $$\|p(X)\| \le L, \qquad \|p(X) - p(Y)\| \le L\,\|X-Y\|, \qquad \|p(X)X^2 - p(Y)Y^2\| \le 2L\,\|X-Y\|, \tag{1}$$
--
--   proved here as `norm_aeval_le_of_coeff`, `norm_aeval_sub_le_of_coeff`, `norm_aeval_X2_sub_le_of_coeff`,
--   together with the intertwining estimate $\|p(A)W - W p(B)\| \le \ell(p)\,\|AW - WB\|$
--   (`norm_aeval_intertwine`) used in the limit step. The section also proves the basic block facts
--   ($t^d = 0$, $\dim K = d$, the "reach" fact $\mathbb{C}[t]\xi = \operatorname{ran} t^j$ for
--   $\xi \notin \operatorname{ran} t^k$, $j < k \le (Q-1)/2$, in the form `IsBlock.reach`).
--
--   The **slots** notation on $K^D$ (with $D = d+1$ slots, `Pw d K` the Hilbert sum of $d+1$ copies of $K$):
--   $v = (v_0, \ldots, v_{D-1})$, `prj j` the slot projections, `lift d A = A \otimes 1` ($A$ in every slot),
--   $V^- v = \sqrt{2}\, v_0$ (`Vminus`), $V^+ v = \sqrt{2}\, v_{D-1}$ (`Vplus`), the embedding
--   `Vmap b = (b_0 + b_{D-1})/\sqrt{2}`, and
--
--   $$\mathrm{sepOp}(A_+, A_-) = A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+, \tag{2}$$
--
--   with their basic norm/inner-product lemmas ($\|A \otimes 1\| \le \|A\|$, $\frac12(\|V^-v\|^2 + \|V^+v\|^2) \le \|v\|^2$,
--   $\langle \zeta, \mathrm{sepOp}(A_+,A_-)\, v\rangle = \frac12(\langle V^+\zeta, A_+ V^+ v\rangle + \langle V^-\zeta, A_- V^- v\rangle)$).
--
--   **Formalization Note** the bundle is a verbatim port (namespace renamed) of `Minimal/Blocks.lean` and
--   `Minimal/Slots.lean` of the source repository, compiled against Mathlib revision `0df444a3`; it is
--   sorry-free and carries full proofs, including the finite-dimensional choice argument behind `Lconst`.
-- source:
--   Claude (Anthropic), A counterexample to the invariant subspace problem on l2, 2026, Minimal/Blocks.lean and Minimal/Slots.lean, https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Blocks  (paper, §2 "Blocks and slots")

Paper, §2 (condensed): "A block is a pair (K, t): K a Hilbert space of finite dimension d ≥ 1, t nilpotent with a
cyclic vector e (so e, te, …, t^{d−1}e is a basis); ran t^k has dimension d − k and equals
ker t^{d-k}, and ℂ[t]v = ran t^k for v ∈ ran t^k ∖ ran t^{k+1} (B). Let I₁(t) = {A ∈ t²ℂ[t] : ‖A‖ ≤ 1}. Each A ∈ I₁(t) is uniquely p_A(t)t²
with p_A = Σ_{i<d-2} c_i z^i, and Σ(i+1)|c_i| is a norm on the finite-dimensional space t²ℂ[t]; L = L(t) ≥ 1
is the larger of 1 and its maximum on I₁(t). Since ‖X^k − Y^k‖ ≤ k‖X − Y‖ for contractions X, Y,
  ‖p_A(X)‖ ≤ L,  ‖p_A(X) − p_A(Y)‖ ≤ L‖X − Y‖,  ‖p_A(X)X² − p_A(Y)Y²‖ ≤ 2L‖X − Y‖.   (1)"

Lean: `IsBlock t d`, `Alg2 t` (= t²ℂ[t]), `I1 t`, the weights `l1 p = Σ|c_i|`, `ell p = Σ i|c_i|`
(so Σ(i+1)|c_i| = l1 p + ell p), `CoeffBound t L` and the constant `Lconst t` (= L(t)), and the
three inequalities (1) as `norm_aeval_le_of_coeff`, `norm_aeval_sub_le_of_coeff`,
`norm_aeval_X2_sub_le_of_coeff`, together with the intertwining form
`norm_aeval_intertwine` (‖p(A)W − W p(B)‖ ≤ ell p · ‖AW − WB‖) that the limit step uses.
What the proof uses of (B) is `IsBlock.reach`.
Uniqueness of p_A is not used and not proved.

-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2

section Block

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Paper: "t nilpotent with a cyclic vector" on a space of dimension `d`.  Lean: `t` has a cyclic
vector `x0` whose annihilator ideal is generated by `X ^ d` (this forces `finrank K = d`,
`IsBlock.finrank_eq`, and `t ^ d = 0`, `IsBlock.pow_eq_zero`). -/
def IsBlock (t : K →L[ℂ] K) (d : ℕ) : Prop :=
  ∃ x0 : K, (∀ ξ : K, ∃ f : ℂ[X], aeval t f x0 = ξ) ∧
    ∀ f : ℂ[X], aeval t f x0 = 0 ↔ X ^ d ∣ f

/-- Paper: the ideal `I(t) = t²ℂ[t]` — the polynomials in `t` divisible by `t²`. -/
def Alg2 (t : K →L[ℂ] K) : Set (K →L[ℂ] K) :=
  {A | ∃ f : ℂ[X], A = aeval t (X ^ 2 * f)}

/-- Paper: `I₁(t) = {A ∈ t²ℂ[t] : ‖A‖ ≤ 1}`. -/
def I1 (t : K →L[ℂ] K) : Set (K →L[ℂ] K) := {A | A ∈ Alg2 t ∧ ‖A‖ ≤ 1}

/-- `Σ |c_i|`. -/
def l1 (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, ‖p.coeff j‖

/-- `Σ i |c_i|`.  So the paper's weight `Σ (i+1)|c_i|` is `l1 p + ell p`. -/
def ell (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, (j : ℝ) * ‖p.coeff j‖

/-- Paper, §2: Σ(i+1)|c_i| ≤ L on I₁(t), with L = L(t) ≥ 1. Here: every `A ∈ I₁(t)` is `p_A(t) t²`
with `Σ(i+1)|c_i| ≤ L`, and `1 ≤ L`. -/
def CoeffBound (t : K →L[ℂ] K) (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ A ∈ I1 t, ∃ p : ℂ[X], A = aeval t (X ^ 2 * p) ∧ l1 p + ell p ≤ L

theorem mem_I1 {t A : K →L[ℂ] K} : A ∈ I1 t ↔ A ∈ Alg2 t ∧ ‖A‖ ≤ 1 := Iff.rfl

theorem l1_nonneg (p : ℂ[X]) : 0 ≤ l1 p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem ell_nonneg (p : ℂ[X]) : 0 ≤ ell p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

end Block

/-! ## Weighted coefficient sums (technical) -/

/-- A weighted sum of the moduli of the coefficients. -/
private def wt (w : ℕ → ℝ) (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, w j * ‖p.coeff j‖

private theorem wt_eq_of_subset (w : ℕ → ℝ) (p : ℂ[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    wt w p = ∑ j ∈ s, w j * ‖p.coeff j‖ := by
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.1 hj, norm_zero, mul_zero]

private theorem wt_add_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (p q : ℂ[X]) :
    wt w (p + q) ≤ wt w p + wt w q := by
  rw [wt_eq_of_subset w (p + q) (s := p.support ∪ q.support) Polynomial.support_add,
    wt_eq_of_subset w p (s := p.support ∪ q.support) Finset.subset_union_left,
    wt_eq_of_subset w q (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add, Polynomial.coeff_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)

private theorem wt_smul (w : ℕ → ℝ) (a : ℂ) (p : ℂ[X]) : wt w (a • p) = ‖a‖ * wt w p := by
  rw [wt_eq_of_subset w (a • p) (Polynomial.support_smul a p), wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_smul, norm_smul]
  ring

private theorem wt_sum_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {ι : Type} (s : Finset ι)
    (a : ι → ℂ) (y : ι → ℂ[X]) :
    wt w (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * wt w (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (wt_add_le hw _ _).trans ?_
    rw [wt_smul]
    linarith

private theorem l1_eq_wt (p : ℂ[X]) : l1 p = wt (fun _ => 1) p := by
  simp [l1, wt]

private theorem ell_eq_wt (p : ℂ[X]) : ell p = wt (fun j => (j : ℝ)) p := rfl

private theorem l1_sum_le {ι : Type} (s : Finset ι) (a : ι → ℂ) (y : ι → ℂ[X]) :
    l1 (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * l1 (y i) := by
  simp only [l1_eq_wt]
  exact wt_sum_le (fun _ => zero_le_one) s a y

private theorem ell_sum_le {ι : Type} (s : Finset ι) (a : ι → ℂ) (y : ι → ℂ[X]) :
    ell (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * ell (y i) := by
  simp only [ell_eq_wt]
  exact wt_sum_le (fun _ => Nat.cast_nonneg _) s a y

/-- `ell (X² p) = Σ (i+2)|c_i| ≤ 2 Σ (i+1)|c_i|` — the bookkeeping behind the factor `2L` in the
third inequality of (1). -/
theorem ell_X2_mul_le (p : ℂ[X]) : ell (X ^ 2 * p) ≤ 2 * (l1 p + ell p) := by
  have hsupp : (X ^ 2 * p).support ⊆ p.support.map (addLeftEmbedding 2) := by
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hj
    split_ifs at hj with h
    · rw [Finset.mem_map]
      exact ⟨j - 2, Polynomial.mem_support_iff.2 hj, by simp [addLeftEmbedding]; omega⟩
    · exact absurd rfl hj
  rw [ell_eq_wt, wt_eq_of_subset _ _ hsupp, Finset.sum_map, l1, ell, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [addLeftEmbedding_apply, Polynomial.coeff_X_pow_mul', le_add_iff_nonneg_right, zero_le,
    ite_true, add_tsub_cancel_left]
  have := norm_nonneg (p.coeff j)
  push_cast
  nlinarith

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem zero_mem_Alg2 (T : E →L[ℂ] E) : (0 : E →L[ℂ] E) ∈ Alg2 T :=
  ⟨0, by simp⟩

theorem zero_mem_I1 (T : E →L[ℂ] E) : (0 : E →L[ℂ] E) ∈ I1 T :=
  ⟨zero_mem_Alg2 T, by simp⟩

theorem add_mem_Alg2 {T S S' : E →L[ℂ] E} (h : S ∈ Alg2 T) (h' : S' ∈ Alg2 T) :
    S + S' ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := h'
  exact ⟨f + g, by rw [mul_add, map_add]⟩

theorem smul_mem_Alg2 {T S : E →L[ℂ] E} (a : ℂ) (h : S ∈ Alg2 T) : a • S ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨a • f, by rw [mul_smul_comm, map_smul]⟩

theorem aeval_mul_mem_Alg2 {T S : E →L[ℂ] E} (p : ℂ[X]) (h : S ∈ Alg2 T) :
    aeval T p * S ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨p * f, by rw [← map_mul, mul_left_comm]⟩

theorem mul_mem_Alg2 {T S S' : E →L[ℂ] E} (h : S ∈ Alg2 T) (h' : S' ∈ Alg2 T) :
    S * S' ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact aeval_mul_mem_Alg2 _ h'

theorem sum_mem_Alg2 {T : E →L[ℂ] E} {ι : Type} (s : Finset ι) (S : ι → E →L[ℂ] E)
    (h : ∀ i ∈ s, S i ∈ Alg2 T) : ∑ i ∈ s, S i ∈ Alg2 T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_Alg2 T
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_Alg2 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `T ^ (k + 2) ∈ t²ℂ[t]`. -/
theorem pow_mem_Alg2 (T : E →L[ℂ] E) (k : ℕ) : T ^ (k + 2) ∈ Alg2 T :=
  ⟨X ^ k, by rw [← pow_add, add_comm, map_pow, aeval_X]⟩

private theorem aeval_eq_sum_supp (A : E →L[ℂ] E) (p : ℂ[X]) :
    aeval A p = ∑ j ∈ p.support, p.coeff j • A ^ j := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm

theorem norm_pow_le_one (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (j : ℕ) : ‖A ^ j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans ih)

/-- `‖p(A)‖ ≤ Σ|c_i|` for a contraction `A`. -/
theorem norm_aeval_le (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (p : ℂ[X]) : ‖aeval A p‖ ≤ l1 p := by
  rw [aeval_eq_sum_supp, l1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one A hA j)

/-- Paper: "‖X^k − Y^k‖ ≤ k‖X − Y‖ for contractions", in the intertwining form
`‖A^j W − W B^j‖ ≤ j ‖A W − W B‖`. -/
theorem norm_pow_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ j * ‖A ∘L W - W ∘L B‖ := by
  induction j with
  | zero =>
    have : (A ^ 0) ∘L W - W ∘L (B ^ 0) = 0 := by
      ext v
      simp
    rw [this]
    simp
  | succ j ih =>
    have e : (A ^ (j + 1)) ∘L W - W ∘L (B ^ (j + 1)) =
        A ∘L ((A ^ j) ∘L W - W ∘L (B ^ j)) + (A ∘L W - W ∘L B) ∘L (B ^ j) := by
      ext v
      simp [pow_succ']
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := ContinuousLinearMap.opNorm_comp_le A ((A ^ j) ∘L W - W ∘L (B ^ j))
    have h2 := ContinuousLinearMap.opNorm_comp_le (A ∘L W - W ∘L B) (B ^ j)
    have h3 := mul_le_of_le_one_left (norm_nonneg ((A ^ j) ∘L W - W ∘L (B ^ j))) hA
    have h4 := mul_le_of_le_one_right (norm_nonneg (A ∘L W - W ∘L B)) (norm_pow_le_one B hB j)
    push_cast
    linarith

/-- `‖p(A) W − W p(B)‖ ≤ (Σ i|c_i|) ‖A W − W B‖` for contractions `A`, `B`. -/
theorem norm_aeval_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p ∘L W - W ∘L aeval B p‖ ≤ ell p * ‖A ∘L W - W ∘L B‖ := by
  have e : aeval A p ∘L W - W ∘L aeval B p =
      ∑ j ∈ p.support, p.coeff j • ((A ^ j) ∘L W - W ∘L (B ^ j)) := by
    rw [aeval_eq_sum_supp, aeval_eq_sum_supp]
    ext v
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [e, ell, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  have := mul_le_mul_of_nonneg_left (norm_pow_intertwine A B W hA hB j) (norm_nonneg (p.coeff j))
  linarith

/-- `‖p(A) − p(B)‖ ≤ (Σ i|c_i|) ‖A − B‖` for contractions. -/
theorem norm_aeval_sub_le (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p - aeval B p‖ ≤ ell p * ‖A - B‖ := by
  simpa using norm_aeval_intertwine A B (ContinuousLinearMap.id ℂ E) hA hB p

/-! ### Inequality (1) of the paper, for `p` with `Σ(i+1)|c_i| ≤ L` and contractions `X`, `Y`. -/

/-- (1), first: `‖p(X)‖ ≤ L`. -/
theorem norm_aeval_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) : ‖aeval A p‖ ≤ L :=
  (norm_aeval_le A hA p).trans (by linarith [ell_nonneg p])

/-- (1), second: `‖p(X) − p(Y)‖ ≤ L ‖X − Y‖`. -/
theorem norm_aeval_sub_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A B : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖aeval A p - aeval B p‖ ≤ L * ‖A - B‖ :=
  (norm_aeval_sub_le A B hA hB p).trans
    (mul_le_mul_of_nonneg_right (by linarith [l1_nonneg p]) (norm_nonneg _))

/-- (1), third: `‖p(X)X² − p(Y)Y²‖ ≤ 2L ‖X − Y‖`. -/
theorem norm_aeval_X2_sub_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L)
    (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖aeval A (X ^ 2 * p) - aeval B (X ^ 2 * p)‖ ≤ 2 * L * ‖A - B‖ :=
  (norm_aeval_sub_le A B hA hB _).trans
    (mul_le_mul_of_nonneg_right ((ell_X2_mul_le p).trans (by linarith)) (norm_nonneg _))

/-! ### Existence of `L(t)` by finite dimensionality -/

private theorem exists_bound_submodule [FiniteDimensional ℂ F] (W : Submodule ℂ F)
    (g : W →ₗ[ℂ] ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : W, ‖g S‖ ≤ C * ‖(S : F)‖ :=
  ⟨‖LinearMap.toContinuousLinearMap g‖, ContinuousLinearMap.opNorm_nonneg _,
    fun S => (LinearMap.toContinuousLinearMap g).le_opNorm S⟩

/-- Equivalent form: a constant `L > 0` with `l1 y ≤ L‖S‖` and `ell y ≤ L‖S‖` for every
`S ∈ t²ℂ[t]` and a suitable representing `y`. -/
private theorem exists_coeffBound' [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    ∃ L : ℝ, 0 < L ∧ ∀ S ∈ Alg2 T, ∃ y : ℂ[X], S = aeval T (X ^ 2 * y) ∧
      l1 y ≤ L * ‖S‖ ∧ ell y ≤ L * ‖S‖ := by
  let φ : ℂ[X] →ₗ[ℂ] (E →L[ℂ] E) :=
    (aeval T).toLinearMap ∘ₗ LinearMap.mulLeft ℂ (X ^ 2 : ℂ[X])
  have hφ : ∀ y, φ y = aeval T (X ^ 2 * y) := fun _ => rfl
  let W := LinearMap.range φ
  let b := Module.finBasis ℂ W
  have hy : ∀ i, ∃ y, φ y = (b i : E →L[ℂ] E) := fun i => (b i).2
  choose y hy using hy
  have hC : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ S : W, ‖b.repr S i‖ ≤ C * ‖(S : E →L[ℂ] E)‖ := fun i =>
    exists_bound_submodule W (b.coord i)
  choose C hC0 hC using hC
  let N : Fin (finrank ℂ W) → ℝ := fun i => l1 (y i) + ell (y i)
  have hN0 : ∀ i, 0 ≤ N i := fun i => add_nonneg (l1_nonneg _) (ell_nonneg _)
  have hsum : 0 ≤ ∑ i, C i * N i := Finset.sum_nonneg fun i _ => mul_nonneg (hC0 i) (hN0 i)
  refine ⟨1 + ∑ i, C i * N i, by linarith, ?_⟩
  rintro S ⟨f, hf⟩
  have hS : S ∈ W := ⟨f, hf.symm⟩
  let a : Fin (finrank ℂ W) → ℂ := fun i => b.repr ⟨S, hS⟩ i
  have key : ∀ g : Fin (finrank ℂ W) → ℝ, (∀ i, 0 ≤ g i) → (∀ i, g i ≤ N i) →
      ∑ i, ‖a i‖ * g i ≤ (1 + ∑ i, C i * N i) * ‖S‖ := by
    intro g hg0 hg
    have h1 : ∑ i, ‖a i‖ * g i ≤ (∑ i, C i * N i) * ‖S‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : ‖a i‖ ≤ C i * ‖S‖ := hC i ⟨S, hS⟩
      have h3 := mul_le_mul h2 (hg i) (hg0 i) (mul_nonneg (hC0 i) (norm_nonneg _))
      linarith
    have := norm_nonneg S
    linarith
  refine ⟨∑ i, a i • y i, ?_, ?_, ?_⟩
  · rw [← hφ, map_sum]
    simp only [map_smul, hy]
    have := congrArg W.subtype (b.sum_repr ⟨S, hS⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  · refine (l1_sum_le _ _ _).trans (key _ (fun i => l1_nonneg _) fun i => ?_)
    have := ell_nonneg (y i)
    simp only [N]
    linarith
  · refine (ell_sum_le _ _ _).trans (key _ (fun i => ell_nonneg _) fun i => ?_)
    have := l1_nonneg (y i)
    simp only [N]
    linarith

/-- Paper, §2: Σ(i+1)|c_i| is bounded on I₁(t); `L(t) ≥ 1` is such a bound. -/
theorem exists_coeffBound [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : ∃ L : ℝ, CoeffBound t L := by
  obtain ⟨L, hL, h⟩ := exists_coeffBound' t
  refine ⟨1 + 2 * L, by linarith, fun A hA => ?_⟩
  obtain ⟨y, hy, h1, h2⟩ := h A hA.1
  refine ⟨y, hy, ?_⟩
  have := mul_le_of_le_one_right hL.le hA.2
  linarith

/-- The constant `L(t) ≥ 1` of the paper (a choice). -/
def Lconst [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : ℝ := Classical.choose (exists_coeffBound t)

theorem Lconst_spec [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : CoeffBound t (Lconst t) :=
  Classical.choose_spec (exists_coeffBound t)

theorem one_le_Lconst [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : 1 ≤ Lconst t := (Lconst_spec t).1

end

/-! ## One block: dimension, nilpotency, and "reach" inside a block -/

section OneBlock

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

private theorem block_aeval_mul (T : K →L[ℂ] K) (f g : ℂ[X]) (x : K) :
    aeval T (f * g) x = aeval T f (aeval T g x) := by
  rw [map_mul]; rfl

private theorem block_pow_mul (T : K →L[ℂ] K) (k : ℕ) (g : ℂ[X]) (x : K) :
    aeval T (X ^ k * g) x = (T ^ k) (aeval T g x) := by
  rw [block_aeval_mul, map_pow, aeval_X]

private theorem block_aeval_eq_sum {T : K →L[ℂ] K} {q : ℕ} (hT : T ^ q = 0) (f : ℂ[X]) (x : K) :
    aeval T f x = ∑ a : Fin q, f.coeff a • (T ^ (a : ℕ)) x := by
  have h1 : aeval T f = ∑ a ∈ Finset.range (f.natDegree + 1 + q), f.coeff a • T ^ a :=
    aeval_eq_sum_range' (by omega) T
  have h2 : ∑ a ∈ Finset.range q, f.coeff a • T ^ a
      = ∑ a ∈ Finset.range (f.natDegree + 1 + q), f.coeff a • T ^ a := by
    apply Finset.sum_subset
    · intro a ha
      simp only [Finset.mem_range] at ha ⊢
      omega
    · intro a _ ha
      simp only [Finset.mem_range, not_lt] at ha
      rw [pow_eq_zero_of_le ha hT, smul_zero]
  rw [h1, ← h2, Finset.sum_range (fun a => f.coeff a • T ^ a), _root_.sum_apply]
  rfl

/-- A block of size `d` satisfies `t ^ d = 0`. -/
theorem IsBlock.pow_eq_zero {T : K →L[ℂ] K} {q : ℕ} (h : IsBlock T q) : T ^ q = 0 := by
  obtain ⟨x0, hc, ha⟩ := h
  ext ξ
  obtain ⟨f, rfl⟩ := hc ξ
  rw [← block_pow_mul, (ha _).2 (dvd_mul_right _ _)]
  rfl

theorem span_pow_of_cyclic {T : K →L[ℂ] K} {q : ℕ} {x0 : K} (hT : T ^ q = 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X], aeval T f x0 = ξ) :
    Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨f, rfl⟩ := hcyc ξ
  rw [block_aeval_eq_sum hT]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Paper, §2: "e, te, …, t^{d−1}e is a basis" — in particular `dim K = d`. -/
theorem IsBlock.finrank_eq {T : K →L[ℂ] K} {q : ℕ} (h : IsBlock T q) : finrank ℂ K = q := by
  have hT := h.pow_eq_zero
  obtain ⟨x0, hc, ha⟩ := h
  have hspan := span_pow_of_cyclic hT hc
  have hli : LinearIndependent ℂ (fun a : Fin q => (T ^ (a : ℕ)) x0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoef : ∀ a : Fin q,
        (∑ b : Fin q, monomial (b : ℕ) (g b) : ℂ[X]).coeff a = g a := by
      intro a
      rw [finsetSum_coeff, Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        rw [coeff_monomial, if_neg (fun h => hb (Fin.ext h))]
      · simp
    have h0 : aeval T (∑ b : Fin q, monomial (b : ℕ) (g b) : ℂ[X]) x0 = 0 := by
      rw [block_aeval_eq_sum hT]
      simp only [hcoef]
      exact hg
    have hd := X_pow_dvd_iff.1 ((ha _).1 h0)
    intro a
    rw [← hcoef a]
    exact hd a a.2
  have := finrank_eq_card_basis (Basis.mk hli hspan.ge)
  simpa using this

theorem isBlock_of_cyclic [FiniteDimensional ℂ K] {T : K →L[ℂ] K} {q : ℕ} {x0 : K}
    (hfin : finrank ℂ K = q) (hT : T ^ q = 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X], aeval T f x0 = ξ) : IsBlock T q := by
  have hspan := span_pow_of_cyclic hT hcyc
  have hli : LinearIndependent ℂ (fun a : Fin q => (T ^ (a : ℕ)) x0) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp [hfin])
  refine ⟨x0, hcyc, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rw [block_aeval_eq_sum hT] at hf
    have := Fintype.linearIndependent_iff.1 hli (fun a => f.coeff a) hf
    exact X_pow_dvd_iff.2 fun a ha => this ⟨a, ha⟩
  · rintro ⟨g, rfl⟩
    rw [block_pow_mul, hT]
    rfl

/-- Paper, §2, fact (B) ("ℂ[t]v = ran t^k", with "ran t^k = ker t^{d−k}"), used in Lemma 3.2(b),
in the form the proof consumes: if `ξ ∉ ran T^k`, `T^k v = 0` and `2k + 1 ≤ Q`, then
`T²ℂ[T] ξ ∋ v` (because `ℂ[T]ξ = ran T^j` with `j < k`, so `T²ℂ[T]ξ = ran T^{j+2} ⊇ ran T^{Q−k}
= ker T^k`). -/
theorem IsBlock.reach {T : K →L[ℂ] K} {Q : ℕ} (h : IsBlock T Q) (k : ℕ) (hk : 2 * k + 1 ≤ Q)
    (ξ v : K) (hξ : ∀ w : K, (T ^ k) w ≠ ξ) (hv : (T ^ k) v = 0) :
    ∃ S ∈ Alg2 T, S ξ = v := by
  obtain ⟨x0, hc, ha⟩ := h
  obtain ⟨f, rfl⟩ := hc ξ
  obtain ⟨p, rfl⟩ := hc v
  have hf : f ≠ 0 := by
    rintro rfl
    exact hξ 0 (by simp)
  obtain ⟨l, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf (irreducible_X (R := ℂ))
  have hl : l < k := by
    by_contra hlk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlk)
    apply hξ (aeval T (X ^ m * g) x0)
    rw [← block_pow_mul, pow_add, mul_assoc]
  rw [← block_pow_mul, ha] at hv
  obtain ⟨m, rfl⟩ : ∃ m, Q = k + (l + 2 + m) := ⟨Q - k - (l + 2), by omega⟩
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)] at hv
  obtain ⟨p', rfl⟩ := hv
  have hcop : IsCoprime ((X : ℂ[X]) ^ (k + (l + 2 + m))) g :=
    ((irreducible_X (R := ℂ)).coprime_iff_not_dvd.2 hg).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨aeval T (X ^ 2 * (X ^ m * p' * b)), ⟨_, rfl⟩, ?_⟩
  rw [← block_aeval_mul, ← sub_eq_zero, ← _root_.sub_apply, ← map_sub, ha]
  refine ⟨-(a * (X ^ (l + 2 + m) * p')), ?_⟩
  linear_combination (X ^ (l + 2 + m) * p') * hab

end OneBlock

/-!
# Notation on `K^D`  (paper, §2, last paragraph)

Paper, §2 (condensed): "On K^D write v = (v_0, …, v_{D−1}), [b]_j for b in slot j, V⁻v = √2 v_0, V⁺v = √2 v_{D−1},
and E₋, E₊ for the projections onto the first and last slot."

Lean: `Pw d K` is the Hilbert sum of `D = d + 1` copies of `K` (`PiLp 2`), slots indexed by
`Fin (d + 1)`, slot `0` first and `Fin.last d` last.  `prj j` is `v ↦ v_j`, `sing j` is `b ↦ [b]_j`,
`coord A` is the block-diagonal operator `(A_j)_j`, `lift d A = A ⊗ 1`, `shift` is `[b]_j ↦ [b]_{j+1}`,
`Vminus = √2 • prj 0`, `Vplus = √2 • prj (Fin.last d)`, `Eminus`/`Eplus` the slot projections as
operators on `Pw d K`, `Vmap b = ([b]_0 + [b]_{D−1})/√2` (the embedding `K ⊂ K^D` of the
Construction), and `sepOp d Ap Am = Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap` (the operator `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` of
Lemma 3.2(c); mind the argument order: plus first).
-/

open Polynomial Module
open scoped InnerProductSpace

/-- The Hilbert sum of `d + 1` copies of `K`: the paper's `K^D` with `D = d + 1`. -/
abbrev Pw (d : ℕ) (K : Type) : Type := PiLp 2 (fun _ : Fin (d + 1) => K)

section Next

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- `v ↦ v_j`. -/
def prj (t : Fin (d + 1)) : Pw d K →L[ℂ] K := PiLp.proj 2 (fun _ : Fin (d + 1) => K) t

/-- An operator into `Pw d K` from its coordinates. -/
def mkPi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Fin (d + 1) → E →L[ℂ] K) :
    E →L[ℂ] Pw d K :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (d + 1) => K)).symm :
      (Fin (d + 1) → K) →L[ℂ] Pw d K) ∘L ContinuousLinearMap.pi B

/-- `b ↦ [b]_j`: `b` in slot `j`. -/
def sing (t : Fin (d + 1)) : K →L[ℂ] Pw d K :=
  mkPi (fun s => if s = t then ContinuousLinearMap.id ℂ K else 0)

/-- The block-diagonal operator `(coord A v)_j = A_j v_j`. -/
def coord (A : Fin (d + 1) → K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => A t ∘L prj t)

/-- `A ⊗ 1`: `A` in every slot. -/
def lift (d : ℕ) (A : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun _ => A)

/-- The slot shift `(shift v)_0 = 0`, `(shift v)_{j+1} = v_j` (so `[b]_j ↦ [b]_{j+1}`,
`[b]_{D-1} ↦ 0`). -/
def shift (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => Fin.cases 0 (fun s : Fin d => prj s.castSucc) t)

/-- The scalar `1/√2` as a complex number. -/
def isq2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The scalar `√2` as a complex number. -/
def sq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- Paper: `V⁻ v = √2 v_0`. -/
def Vminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj 0

/-- Paper: `V⁺ v = √2 v_{D−1}`. -/
def Vplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj (Fin.last d)

/-- Paper: `E₋`, the projection onto the first slot. -/
def Eminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = 0 then 1 else 0)

/-- Paper: `E₊`, the projection onto the last slot. -/
def Eplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then 1 else 0)

/-- The Construction's embedding `b ↦ ([b]_0 + [b]_{D−1})/√2`. -/
def Vmap (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : K →L[ℂ] Pw d K :=
  isq2 • (sing 0 + sing (Fin.last d))

/-- `Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap`: `Ap` in the last slot, `Am` in slot `0`, zero elsewhere. -/
def sepOp (d : ℕ) (Ap Am : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then Ap else if t = 0 then Am else 0)

@[simp] theorem prj_apply (t : Fin (d + 1)) (ξ : Pw d K) : prj t ξ = ξ t := rfl

@[simp] theorem mkPi_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Fin (d + 1) → E →L[ℂ] K) (x : E) (t : Fin (d + 1)) : mkPi B x t = B t x := rfl

theorem sing_apply (t s : Fin (d + 1)) (v : K) : sing t v s = if s = t then v else 0 := by
  unfold sing
  rw [mkPi_apply]
  split_ifs <;> rfl

@[simp] theorem sing_apply_self (t : Fin (d + 1)) (v : K) : sing t v t = v := by
  simp [sing_apply]

theorem sing_apply_ne {t s : Fin (d + 1)} (h : s ≠ t) (v : K) : sing t v s = 0 := by
  simp [sing_apply, h]

@[simp] theorem coord_apply (A : Fin (d + 1) → K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    coord A ξ t = A t (ξ t) := rfl

@[simp] theorem lift_apply (A : K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    lift d A ξ t = A (ξ t) := rfl

@[simp] theorem shift_apply_zero (ξ : Pw d K) : shift d K ξ 0 = 0 := rfl

@[simp] theorem shift_apply_succ (ξ : Pw d K) (s : Fin d) :
    shift d K ξ s.succ = ξ s.castSucc := rfl

theorem Vmap_apply (v : K) (t : Fin (d + 1)) :
    Vmap d K v t = isq2 • (sing 0 v t + sing (Fin.last d) v t) := rfl

@[simp] theorem Vminus_apply (ξ : Pw d K) : Vminus d K ξ = sq2 • ξ 0 := rfl

@[simp] theorem Vplus_apply (ξ : Pw d K) : Vplus d K ξ = sq2 • ξ (Fin.last d) := rfl

theorem coord_mul (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A * coord B = coord (fun t => A t * B t) := rfl

theorem coord_add (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A + coord B = coord (fun t => A t + B t) := rfl

theorem coord_sub (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A - coord B = coord (fun t => A t - B t) := rfl

theorem coord_smul (a : ℂ) (A : Fin (d + 1) → K →L[ℂ] K) :
    a • coord A = coord (fun t => a • A t) := rfl

theorem coord_congr {A B : Fin (d + 1) → K →L[ℂ] K} (h : ∀ t, A t = B t) : coord A = coord B := by
  rw [show A = B from funext h]

theorem lift_mul (A B : K →L[ℂ] K) : lift d (A * B) = lift d A * lift d B := rfl

theorem lift_one : lift d (1 : K →L[ℂ] K) = 1 := rfl

theorem lift_zero : lift d (0 : K →L[ℂ] K) = 0 := rfl

theorem lift_sub (A B : K →L[ℂ] K) : lift d (A - B) = lift d A - lift d B := rfl

theorem lift_pow (A : K →L[ℂ] K) (n : ℕ) : lift d A ^ n = lift d (A ^ n) := by
  induction n with
  | zero => simp [lift_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, lift_mul]

theorem aeval_lift (A : K →L[ℂ] K) (p : ℂ[X]) : aeval (lift d A) p = lift d (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    rfl
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, lift_pow, ← Algebra.smul_def, ← Algebra.smul_def]
    rfl

/-! ### Norms and inner products on `Pw d K` -/

theorem zero_ne_last (hd : 1 ≤ d) : (0 : Fin (d + 1)) ≠ Fin.last d := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

omit [InnerProductSpace ℂ K] in
theorem norm_sq_Pw (ξ : Pw d K) : ‖ξ‖ ^ 2 = ∑ t, ‖ξ t‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin (d + 1) => K) ξ

-- The following proof tracks that of `le_of_sq_le_sq` in Mathlib,
-- Mathlib/Algebra/Order/Ring/Abs.lean:
--   Copyright (c) 2016 Jeremy Avigad. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro
theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

theorem norm_isq2_sq : ‖isq2‖ ^ 2 = 1 / 2 := by
  unfold isq2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem norm_sq2 : ‖sq2‖ = Real.sqrt 2 := by
  unfold sq2
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_sq2_sq : ‖sq2‖ ^ 2 = 2 := by
  rw [norm_sq2, Real.sq_sqrt (by norm_num)]

theorem sq2_mul_isq2 : sq2 * isq2 = 1 := by
  unfold sq2 isq2
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
  simp

theorem finrank_Pw [FiniteDimensional ℂ K] : finrank ℂ (Pw d K) = finrank ℂ K * (d + 1) := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin (d + 1) → K)).finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

omit [InnerProductSpace ℂ K] in
theorem norm_apply_le (ξ : Pw d K) (t : Fin (d + 1)) : ‖ξ t‖ ≤ ‖ξ‖ :=
  PiLp.norm_apply_le ξ t

theorem norm_coord_le (A : Fin (d + 1) → K →L[ℂ] K) (C : ℝ) (hA : ∀ t, ‖A t‖ ≤ C) :
    ‖coord A‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [mul_pow, norm_sq_Pw, norm_sq_Pw, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [coord_apply, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _))

theorem norm_lift_le (A : K →L[ℂ] K) : ‖lift d A‖ ≤ ‖A‖ :=
  norm_coord_le _ _ fun _ => le_rfl

theorem norm_shift_le : ‖shift d K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [one_mul, norm_sq_Pw, norm_sq_Pw, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [shift_apply_zero, shift_apply_succ, norm_zero]
  have := sq_nonneg ‖ξ (Fin.last d)‖
  linarith

theorem norm_prj_le (t : Fin (d + 1)) : ‖(prj t : Pw d K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact norm_apply_le ξ t

theorem inner_sing (ζ : Pw d K) (t : Fin (d + 1)) (v : K) :
    ⟪ζ, sing t v⟫_ℂ = ⟪ζ t, v⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem norm_sing (t : Fin (d + 1)) (v : K) : ‖(sing t v : Pw d K)‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, norm_zero]
    simp
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem Vmap_apply_zero (hd : 1 ≤ d) (v : K) : Vmap d K v 0 = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd), add_zero]

theorem Vmap_apply_last (hd : 1 ≤ d) (v : K) : Vmap d K v (Fin.last d) = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd).symm, zero_add]

theorem Vmap_apply_ne {t : Fin (d + 1)} (h0 : t ≠ 0) (hl : t ≠ Fin.last d) (v : K) :
    Vmap d K v t = 0 := by
  rw [Vmap_apply, sing_apply_ne h0, sing_apply_ne hl]
  simp

/-- The embedding `b ↦ ([b]_0 + [b]_{D−1})/√2` is an isometry (`D ≥ 2`). -/
theorem norm_Vmap (hd : 1 ≤ d) (v : K) : ‖Vmap d K v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_add_of_mem 0 (Fin.last d) (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd)]
  · rw [Vmap_apply_zero hd, Vmap_apply_last hd, norm_smul, mul_pow, norm_isq2_sq]
    ring
  · intro c _ hc
    rw [Vmap_apply_ne hc.1 hc.2]
    simp

/-- Paper (3), first part: `V⁻ b = b` for `b` in the image of the embedding. -/
theorem Vminus_Vmap (hd : 1 ≤ d) (v : K) : Vminus d K (Vmap d K v) = v := by
  rw [Vminus_apply, Vmap_apply_zero hd, smul_smul, sq2_mul_isq2, one_smul]

/-- Paper (3), first part: `V⁺ b = b` for `b` in the image of the embedding. -/
theorem Vplus_Vmap (hd : 1 ≤ d) (v : K) : Vplus d K (Vmap d K v) = v := by
  rw [Vplus_apply, Vmap_apply_last hd, smul_smul, sq2_mul_isq2, one_smul]

theorem lift_Vmap (A : K →L[ℂ] K) (v : K) : lift d A (Vmap d K v) = Vmap d K (A v) := by
  refine PiLp.ext fun t => ?_
  rw [lift_apply, Vmap_apply, Vmap_apply]
  simp only [sing_apply, map_smul, map_add]
  split_ifs <;> simp

omit [InnerProductSpace ℂ K] in
theorem pyth_last_zero (hd : 1 ≤ d) (ξ : Pw d K) :
    ‖ξ (Fin.last d)‖ ^ 2 + ‖ξ 0‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [norm_sq_Pw, ← Finset.sum_pair (f := fun t => ‖ξ t‖ ^ 2) (zero_ne_last hd).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- Paper (3), second part: `½ (‖V⁻ v‖² + ‖V⁺ v‖²) ≤ ‖v‖²`. -/
theorem pyth_V (hd : 1 ≤ d) (ξ : Pw d K) :
    (‖Vminus d K ξ‖ ^ 2 + ‖Vplus d K ξ‖ ^ 2) / 2 ≤ ‖ξ‖ ^ 2 := by
  rw [Vminus_apply, Vplus_apply, norm_smul, norm_smul, mul_pow, mul_pow, norm_sq2_sq]
  have := pyth_last_zero hd ξ
  linarith

theorem norm_sepOp_le (Sp Sm : K →L[ℂ] K) (M : ℝ) (hp : ‖Sp‖ ≤ M) (hm : ‖Sm‖ ≤ M) :
    ‖sepOp d Sp Sm‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  refine norm_coord_le _ _ fun t => ?_
  split_ifs
  · exact hp
  · exact hm
  · rwa [norm_zero]

theorem inner_sepOp (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      ⟪ζ (Fin.last d), Sp (ξ (Fin.last d))⟫_ℂ + ⟪ζ 0, Sm (ξ 0)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_add_of_mem (Fin.last d) 0 (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd).symm]
  · unfold sepOp
    rw [coord_apply, coord_apply]
    simp only [ite_true, zero_ne_last hd, ite_false]
  · intro c _ hc
    unfold sepOp
    rw [coord_apply]
    simp [hc.1, hc.2]

/-- `⟪w, (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊) v⟫ = ½ ⟪V⁺ w, A₊ V⁺ v⟫ + ½ ⟪V⁻ w, A₋ V⁻ v⟫`: the operator
`A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` is `½ ((V⁻)* A₋ V⁻ + (V⁺)* A₊ V⁺)`, stated through inner products. -/
theorem inner_sepOp_V (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      (⟪Vplus d K ζ, Sp (Vplus d K ξ)⟫_ℂ + ⟪Vminus d K ζ, Sm (Vminus d K ξ)⟫_ℂ) / 2 := by
  rw [inner_sepOp hd]
  simp only [Vplus_apply, Vminus_apply, map_smul, inner_smul_left, inner_smul_right]
  have hc : (starRingEnd ℂ) sq2 = sq2 := by unfold sq2; exact Complex.conj_ofReal _
  have hs : sq2 * sq2 = 2 := by
    unfold sq2; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hc, ← mul_assoc, ← mul_assoc, hs]
  ring

theorem sepOp_add (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap + Bp) (Am + Bm) = sepOp d Ap Am + sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_add]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_sub (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap - Bp) (Am - Bm) = sepOp d Ap Am - sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_sub]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_smul (a : ℂ) (Ap Am : K →L[ℂ] K) :
    sepOp d (a • Ap) (a • Am) = a • sepOp d Ap Am := by
  unfold sepOp
  rw [coord_smul]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

end Next

end IspL2


