-- Prove2me | Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
-- name    : UniformKIV_Spectral
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:01:53.198602+00:00
-- url     : https://prove2.me/theorems/8ea1ca00-e0f3-53ee-a407-6df9e7a8c4db
-- title:
--   Spectral tools: eigenvalues, local width, trace, fractional powers
-- statement:
--   For a bounded operator $A$ on a real Hilbert space $E$:
--
--   1. **Outer product** $x\otimes y^* : v\mapsto \langle y,v\rangle x$.
--   2. **Eigenvalues** $\nu_s(A)$, $s\ge1$, by the Courant–Fischer min-max formula: the infimum over subspaces $V$ of dimension at most $s-1$ of the supremum of $\langle x,Ax\rangle$ over unit $x\perp V$. For a positive compact operator these are its eigenvalues in decreasing order with multiplicity.
--   3. **Local width** (Definition 3): $\sigma(A,m)^2=\sum_{s>m}\nu_s(A)$ (a real `tsum`), $\sigma(A,m)$ its square root; the trace of a positive trace-class operator is $\sigma(A,0)^2$.
--   4. **Fractional power** $A^\gamma x=\sum_i t_i^\gamma\langle b_i,x\rangle b_i$ when $A$ has a Hilbert eigenbasis $(b_i)$ with eigenvalues $t_i\ge0$ (true for the positive compact covariance operators of the paper), and $0$ otherwise.
--   5. **Inverse-power bound** $\|A^{-\gamma}B\|_{op}\le r$, written without an inverse: $|\langle Bh,g\rangle|\le r\|h\|\,\|A^\gamma g\|$ for all $h,g$.
--   6. $C_\nu=(1-\nu)^{1-\nu}\nu^\nu$ (Appendix C).
--
--   **Formalization Note** Mathlib has no continuous functional calculus for operators on real Hilbert spaces, so fractional powers use an eigenbasis; Assumption 2 is stated in the inverse-free form of item 5.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Definition 3 and Appendix C, pp. 10, 37–44

import Mathlib

open scoped InnerProductSpace

namespace UniformKIV

/-!
# Operator substrate on real Hilbert spaces: outer products, eigenvalues, local width, trace,
fractional powers

Lob, Singh and Vijaykumar, *Uniform inference for kernel instrumental variable regression*,
arXiv:2511.21603v3: notation of Section 2 (p. 4, PDF 4), outer products `⊗` (p. 6, PDF 6),
Definition 3 (local width, p. 10, PDF 10), the trace `tr`, the effective dimensions (pp. 12, 18,
PDF 12, 18) and the fractional powers `T^α`, `S_z^{-(1/2+β)}` of Assumptions 1–2 (p. 11, PDF 11),
and the spectral constant `C_ν` of Appendix C (p. 37, PDF 37).

**Formalization Note.**
* Hilbert spaces are real inner product spaces; operators are continuous linear maps `E →L[ℝ] F`.
* `outer x y` is the paper's `x ⊗ y*`, the operator `v ↦ ⟪y, v⟫ x`.
* `eigenvalue A s` (`s ≥ 1`) is the paper's `ν_s(A)`, the `s`-th largest eigenvalue counted with
  multiplicity, written basis-free by the Courant–Fischer min–max formula
  `ν_s(A) = inf_{dim V ≤ s-1} sup_{x ⊥ V, ‖x‖ = 1} ⟪x, A x⟫`. For a compact positive self-adjoint
  operator this is the decreasing eigenvalue sequence, with `0` once the positive eigenvalues are
  exhausted (and `0` past the dimension of a finite-dimensional space: an empty real supremum is
  `0`). The outer infimum is over a nonempty set (`V = ⊥`) bounded below by `0` for positive `A`;
  the inner supremum is bounded by `‖A‖`.
* `localWidthSq A m = Σ_{s > m} ν_s(A)` is Definition 3's `σ²(A, m)` (`m : ℕ`; the paper uses
  `m = 0` too, `σ²(Σ, 0) = tr Σ`, p. 49), `localWidth A m = σ(A, m)` its square root, and
  `posTrace A = σ²(A, 0)` the trace of a positive operator. The series is a real `tsum`; every
  operator to which it is applied in this mission is positive and trace class (a covariance of a
  bounded random element, or `B C B*` for such a `C`), so the series converges.
* `rpowApply A γ x` is `A^γ x` for a positive compact self-adjoint `A`, defined through a Hilbert
  basis of eigenvectors of `A` (indexed by the set of its vectors): `A^γ x = Σ_v t_v^γ ⟪v, x⟫ v`
  with `t_v = ⟪v, A v⟫ ≥ 0` (real `rpow`: `0^0 = 1`, so `A^0 = I`). Mathlib has no continuous
  functional calculus for operators on *real* Hilbert spaces, so the spectral resolution is used
  directly; it does not depend on the eigenbasis chosen. If `A` has no eigenbasis (not the case
  for the compact operators of the paper) the value is `0`.
* `IsInvPowBound A γ B r` encodes `‖A^{-γ} B‖_op ≤ r` without an unbounded inverse:
  `|⟪B h, g⟫| ≤ r ‖h‖ ‖A^γ g‖` for all `h, g`, which says exactly that `ran B ⊆ ran A^γ` and the
  composite `A^{-γ}B` (into `closure (ran A^γ)`) has operator norm at most `r`.
* `specConst ν = (1-ν)^{1-ν} ν^ν` is the constant `C_ν` of Appendix C (p. 37), with `C_0 = C_1 = 1`.
-/

section Outer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The outer product `x ⊗ y*` (p. 6): the rank-one operator `v ↦ ⟪y, v⟫ x` from `E` to `F`. -/
noncomputable def outer (x : F) (y : E) : E →L[ℝ] F :=
  (innerSL ℝ y).smulRight x

end Outer

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ν_s(A)`, the `s`-th largest eigenvalue (counted with multiplicity) of a compact positive
self-adjoint operator `A`, `s ≥ 1` (p. 4), by the Courant–Fischer min–max formula. -/
noncomputable def eigenvalue (A : E →L[ℝ] E) (s : ℕ) : ℝ :=
  ⨅ V : {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ s},
    ⨆ x : {x : E // x ∈ V.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ

/-- Definition 3 (p. 10): the squared local width `σ²(A, m) = Σ_{s > m} ν_s(A)`. -/
noncomputable def localWidthSq (A : E →L[ℝ] E) (m : ℕ) : ℝ :=
  ∑' s : ℕ, if m < s then eigenvalue A s else 0

/-- The local width `σ(A, m) = (σ²(A, m))^{1/2}` (Definition 3, p. 10). -/
noncomputable def localWidth (A : E →L[ℝ] E) (m : ℕ) : ℝ :=
  Real.sqrt (localWidthSq A m)

/-- The trace `tr A = Σ_s ν_s(A) = σ²(A, 0)` of a positive trace-class operator (p. 49). -/
noncomputable def posTrace (A : E →L[ℝ] E) : ℝ :=
  localWidthSq A 0

/-- `A^γ x` for a positive compact self-adjoint `A`, through a Hilbert basis of eigenvectors of `A`
(indexed by a set of vectors of `E`): `A^γ x = Σ_v ⟪v, A v⟫^γ ⟪v, x⟫ v`. -/
noncomputable def rpowApply (A : E →L[ℝ] E) (γ : ℝ) (x : E) : E :=
  haveI := Classical.propDecidable
  if h : ∃ (s : Set E) (b : HilbertBasis s ℝ E), ∀ i : s, A (b i) = ⟪b i, A (b i)⟫_ℝ • b i then
    ∑' i : h.choose, ((⟪h.choose_spec.choose i, A (h.choose_spec.choose i)⟫_ℝ) ^ γ *
      ⟪h.choose_spec.choose i, x⟫_ℝ) • h.choose_spec.choose i
  else 0

end Spectral

section InvPow

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `‖A^{-γ} B‖_op ≤ r` for a positive compact self-adjoint `A` on `F` and `B : E → F`
(Assumption 2, p. 11): `|⟪B h, g⟫| ≤ r ‖h‖ ‖A^γ g‖` for all `h ∈ E`, `g ∈ F`. -/
def IsInvPowBound (A : F →L[ℝ] F) (γ : ℝ) (B : E →L[ℝ] F) (r : ℝ) : Prop :=
  ∀ (h : E) (g : F), |⟪B h, g⟫_ℝ| ≤ r * ‖h‖ * ‖rpowApply A γ g‖

end InvPow

/-- The spectral constant `C_ν = (1-ν)^{1-ν} ν^ν` of Appendix C (p. 37), `ν ∈ [0,1]`. -/
noncomputable def specConst (ν : ℝ) : ℝ :=
  (1 - ν) ^ (1 - ν) * ν ^ ν

end UniformKIV


