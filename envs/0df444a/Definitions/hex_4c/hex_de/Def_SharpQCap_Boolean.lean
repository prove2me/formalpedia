-- Prove2me | Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean
-- name    : SharpQCap_Boolean
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:13.886603+00:00
-- url     : https://prove2.me/theorems/4cde4ae9-54f2-5b53-ad4e-b0216c3e8013
-- title:
--   $\mathrm{NOR}_n$, multilinear polynomials, Theorem S2's property of $C_{\mathrm{app}}$, the Hadamard transform, $U$, $s(x,y)$ and operator norms
-- statement:
--   On $\{0,1\}^n$ (`Fin n → Bool`):
--   1. $\mathrm{NOR}_n(0)=1$, $\mathrm{NOR}_n(x)=0$ for $x\ne0$; monomials $m_T(x)=\prod_{i\in T}x_i$; $p$ is a real multilinear polynomial of degree at most $k$ if $p=\sum_Tc_Tm_T$ with $c_T=0$ whenever $|T|>k$.
--   2. **Theorem S2's property** of a constant $C$ (de Wolf [21]): $C\ge1$ and for every $n$ and $\varepsilon\in[2^{-n},1/3]$ there is a real multilinear polynomial $p$ of degree at most $C(\sqrt n+\sqrt{n\ln(1/\varepsilon)})$ with $|p(x)-\mathrm{NOR}_n(x)|\le\varepsilon$ for all $x$.
--   3. The Hamming weight $|e|$, $e\cdot x$, the normalized Hadamard transform $\hat q(e)=2^{-n}\sum_xq(x)(-1)^{e\cdot x}$, the agreement count $s(x,y)=|\{j:x_j=y_j\}|$ (Eq. (S2)), and $U=2^{-n}\mathbf 1\mathbf 1^T$.
--   4. $\|\cdot\|_\infty$: the operator norm of a real or complex square matrix on Euclidean space.
--
--   **Formalization Note.** Theorem S2 is quoted from the literature and is not a result of this mission; only its property is defined, so that Lemma S3 can assume it.
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Supplemental Material, Appendices S1–S3, Eq. (S2), Theorem S2, pp. 11–13

import Mathlib

/-!
# Boolean analysis on `{0,1}ⁿ`: `NORₙ`, multilinear polynomials, the Hadamard transform, the
# matrix `U`, the agreement count `s(x, y)` and the operator norm

Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Supplemental Material,
Appendices S1–S3, pp. 11–14:

* (S2) "`s(x, y) := |{j : x_j = y_j}|`."
* S2: "Let `1 ∈ ℝ^{2ⁿ}` be the all-ones vector and `U := 2^{−n} 1 1ᵀ`, so that `U_{xy} = 2^{−n}`";
  `‖·‖_∞` is the operator norm.
* S3: "the Boolean function `NORₙ`, defined by `NORₙ(0) = 1` and `NORₙ(x) = 0` for `x ≠ 0`."
* Theorem S2 (de Wolf [21], quoted): "There is a universal constant `C_app ≥ 1` such that for
  every `ε ∈ [2^{−n}, 1/3]` there is a real multilinear polynomial `p` on `{0,1}ⁿ` of degree at most
  `C_app(√n + √(n ln(1/ε)))` with `|p(x) − NORₙ(x)| ≤ ε` for all `x ∈ {0,1}ⁿ`."
* "Write `q̂(e) := 2^{−n} ∑_x q(x)(−1)^{e·x}` for the normalized Hadamard transform"; "a monomial
  `m_T(x) = ∏_{i∈T} xᵢ`".

`{0,1}ⁿ` is `Fin n → Bool` (`true` = 1). A real multilinear polynomial of degree at most `k` is a
function on the cube that is a real combination of monomials `m_T` with `|T| ≤ k`. `ln` is
`Real.log`.
-/

open Matrix

namespace SharpQCap

/-- `NORₙ(x) = 1` if `x = 0`, else `0`. -/
def NOR (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if x = fun _ => false then 1 else 0

/-- The monomial `m_T(x) = ∏_{i∈T} xᵢ` on `{0,1}ⁿ`. -/
def monomial {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ T, if x i then 1 else 0

/-- `p` is a real multilinear polynomial of degree at most `k` on `{0,1}ⁿ`:
`p = ∑_T c_T m_T` with `c_T = 0` whenever `|T| > k`. -/
def IsMultilinearDegLE {n : ℕ} (p : (Fin n → Bool) → ℝ) (k : ℝ) : Prop :=
  ∃ c : Finset (Fin n) → ℝ, (∀ T, c T ≠ 0 → (T.card : ℝ) ≤ k) ∧
    ∀ x, p x = ∑ T, c T * monomial T x

/-- **The property of `C_app` in Theorem S2** (de Wolf [21]): `C ≥ 1` and for every `n` and every
`ε ∈ [2^{−n}, 1/3]` there is a real multilinear polynomial of degree at most
`C(√n + √(n ln(1/ε)))` that approximates `NORₙ` within `ε` everywhere on `{0,1}ⁿ`. -/
def IsNORApproxConst (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n : ℕ, ∀ ε : ℝ, (2 : ℝ) ^ (-(n : ℝ)) ≤ ε → ε ≤ 1 / 3 →
    ∃ p : (Fin n → Bool) → ℝ,
      IsMultilinearDegLE p (C * (Real.sqrt n + Real.sqrt (n * Real.log (1 / ε)))) ∧
        ∀ x, |p x - NOR n x| ≤ ε

/-- The Hamming weight `|e|` of `e ∈ {0,1}ⁿ`. -/
def weight {n : ℕ} (e : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => e i = true).card

/-- `e · x = ∑ᵢ eᵢ xᵢ` (only its parity matters). -/
def dotBool {n : ℕ} (e x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => e i = true ∧ x i = true).card

/-- The normalized Hadamard transform `q̂(e) = 2^{−n} ∑_x q(x) (−1)^{e·x}`. -/
noncomputable def hadamard {n : ℕ} (q : (Fin n → Bool) → ℝ) (e : Fin n → Bool) : ℝ :=
  (2 : ℝ) ^ (-(n : ℝ)) * ∑ x, q x * (-1) ^ dotBool e x

/-- The agreement count `s(x, y) = |{j : x_j = y_j}|` (Eq. (S2)). -/
def agree {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j => x j = y j).card

/-- `U = 2^{−n} 1 1ᵀ`, `U_{xy} = 2^{−n}`. -/
noncomputable def Umat (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun _ _ => (2 : ℝ) ^ (-(n : ℝ))

/-- The operator norm `‖W‖_∞` of a real square matrix acting on Euclidean space `ℝ^ι`. -/
noncomputable def opNormR {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W‖

/-- The operator norm `‖X‖_∞` of a complex square matrix acting on `ℂ^ι`. -/
noncomputable def opNormC {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖

end SharpQCap


