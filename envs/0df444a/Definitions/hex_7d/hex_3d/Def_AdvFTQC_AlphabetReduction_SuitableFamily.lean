-- Prove2me | Definitions.hex_7d.hex_3d.Def_AdvFTQC_AlphabetReduction_SuitableFamily
-- name    : AdvFTQC_AlphabetReduction_SuitableFamily
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:01:58.791825+00:00
-- url     : https://prove2.me/theorems/7d3d2915-6d4d-50b8-91f9-5d2494c7dc62
-- title:
--   The parameters $d_i,\bar\lambda_{\rm run},\eta_{\min},\lambda_{\min},\lambda_{\max}$ of Theorem 6.1 and code families suitable for fault tolerance (Definition 6.5)
-- statement:
--   **Parameters** (Theorem 6.1, Equations (43)-(44), p. 65). For $u,n\in\mathbb N$ and an exponent $\eta$:
--   * $d_i=d_i(n)=(n/8)^i$;
--   * $\mu(u,n,d)=(un\,(n/d)^u)^\eta$ (the filling constant of Proposition 3.3), here with the real argument $d=d_1=n/8$;
--   * $\bar\lambda_{\rm run}(u,n)=\dfrac{d_{u-2}}{2^{12+4u}\,u^2n^9\,\mu(u,n,d_1)}$;
--   * $\eta_{\min}(u,n)=2^{8+2u}\,u^2n^5\,\mu(u,n,d_1)$, $\lambda_{\min}(u,n,\lambda_{\rm run})=\eta_{\min}\lambda_{\rm run}$, $\lambda_{\max}(u,n)=d_{u-2}/4$.
--
--   **Families** (Definition 6.5, p. 66). For $i\in[u]$ let $\mathcal C^i$ be a family of pairs $(C^i,\mathrm{Enc}_{C^i})$, each an $[[n,k]]_q$ CSS non-subsystem code with a CSS encoding map $\mathbb F_q^k\to C^i_Z/C^{i\perp}_X$. For $I\subseteq[u]$, $\mathcal C^I$ is the set of pairs $(C,\mathrm{Enc}_C)$ with $C=\bigotimes_{i\in I}C^i$ for some $(C^i,\mathrm{Enc}_{C^i})\in\mathcal C^i$ and $\mathrm{Enc}_C$ a product encoding map (Definition 3.11). For $d=(d_1,\dots,d_u)$, $\mathcal C^*=\bigsqcup_I\mathcal C^I$ is **suitable for fault-tolerance** with parameters $(q,u,n,k,d)$ if:
--   1. for every $i$ and every $C^i\in\mathcal C^i$, the classical codes $C^i_X,C^i_Z$ have distance $\ge d_1$;
--   2. for every $I\subseteq[u]$ and every $C\in\mathcal C^I$, $C$ has distance $\ge d_{|I|}$;
--   3. for every $i$, some $(C^i,\mathrm{Enc}_{C^i})\in\mathcal C^i$ has $(C^{i\perp},\mathrm{Enc}^\perp_{C^i})\in\mathcal C^i$ (Definition 5.9, Lemma 5.10);
--   4. for every $i$, some $(C^i_j,\mathrm{Enc}_{C^i_j})\in\mathcal C^i$, $j\in[3]$, satisfy $\mathrm{Enc}_{C^i_1}(x_1)*\mathrm{Enc}_{C^i_2}(x_2)\subseteq\mathrm{Enc}_{C^i_3}(x_1*x_2)$ for all $x_1,x_2\in\mathbb F_q^k$.
--
--   **Formalization Note** $d$ is a real sequence $\mathbb N\to\mathbb R$: the paper writes $d\in\mathbb N^u$ but uses $d_i=(n/8)^i$, which need not be an integer. Item 2 is required for nonempty $I$, since $d_0$ is not among the parameters (for $I=\emptyset$ the product is the one-qudit code with distance $1=(n/8)^0$). Distances are compared in $[0,\infty]$ (`ENNReal.ofReal d ≤ dist`). Membership $D\in\mathcal C^I$ is `InFam 𝒞 σ D`, for codes indexed by any finite type $\iota$ with directions $\sigma:\iota\to[u]$ ($\iota=I$ for $I\subseteq[u]$, $\iota=[u]$ for $\mathcal C^{[u]}$); the gauge register of a member is any finite type. Equations (43)-(44) are used only for $u\ge4$, so $u-2$ is not truncated.
--
--   Mission VI copy: this definition item repeats `AdvFTQC.LargeAlphabet.SuitableFamily` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Theorem 6.1 (Equations (43)-(44)), p. 65; Definition 6.5, p. 66

import Mathlib
import Definitions.hex_08.hex_dd.Def_AdvFTQC_AlphabetReduction_DualEncoding
import Definitions.hex_90.hex_d1.Def_AdvFTQC_AlphabetReduction_LogicalOps
import Definitions.hex_96.hex_ad.Def_AdvFTQC_AlphabetReduction_Filling

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.AlphabetReduction

/-!
# The parameters of Theorem 6.1 and families suitable for fault tolerance

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_SuitableFamily`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Theorem 6.1 (Equations (43)-(44), p. 65) and Definition 6.5 (p. 66).

**Formalization Note.**
* `d_i = (n/8)^i` is real (`dPar n i`). The filling constant `µ(u, n, d_1)` of Proposition 3.3 is
  taken with the real argument `d_1 = n/8` (`fillingConstR`, the formula of `fillingConst` with a
  real `d`). `λ̄_run`, `η_min`, `λ_min`, `λ_max` are Equations (43)-(44) verbatim; they are used for
  `u ≥ 4`, so `u − 2` is never truncated.
* A family `C^i` of `[[n, k]]_q` CSS non-subsystem codes with CSS encoding maps
  `Enc : F_q^k → C^i_Z / C^{i⊥}_X` is a set of encoded codes on the qudits `Fin n` with logical
  register `Fin k` and empty gauge register; the families for `i ∈ [u]` are `𝒞 : Fin u → Set _`.
* `C^I` (Definition 6.5) is the set of subsystem products `⊗_{i ∈ I} C^i` with a product encoding
  map (Definition 3.11) of members of the `C^i`. `InFam 𝒞 σ D` says that `D` belongs to it, for codes
  indexed by any finite type `ι` with directions `σ : ι → [u]` (`ι = I`, `σ` the inclusion, for
  `I ⊆ [u]`; `ι = [u]`, `σ = id`, for `C^{[u]}`). The gauge register of a member is any finite type.
* Definition 6.5 writes `d = (d_1, …, d_u) ∈ ℕ^u` but uses it with `d_i = (n/8)^i`, which is not an
  integer in general: `d` is a real sequence here. Item 2 is stated for nonempty `I` (`d_0` is not
  among the parameters).
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Parameters

/-- `d_i = d_i(n) = (n/8)^i` (Theorem 6.1, p. 65). -/
noncomputable def dPar (n i : ℕ) : ℝ := ((n : ℝ) / 8) ^ i

/-- The filling constant `µ(u, n, d) = (un · (n/d)^u)^η` of Proposition 3.3 (p. 20) for a real
lower bound `d` on the distances. -/
noncomputable def fillingConstR (η : ℝ) (u n : ℕ) (d : ℝ) : ℝ :=
  ((u : ℝ) * n * ((n : ℝ) / d) ^ u) ^ η

/-- `µ(u, n, d_1)` (Theorem 6.1). -/
noncomputable def muPar (η : ℝ) (u n : ℕ) : ℝ := fillingConstR η u n (dPar n 1)

/-- Equation (43): `λ̄_run(u, n) = d_{u−2} / (2^{12+4u} · u² n⁹ · µ(u, n, d_1))`. -/
noncomputable def lamBarRun (η : ℝ) (u n : ℕ) : ℝ :=
  dPar n (u - 2) / (2 ^ (12 + 4 * u) * (u : ℝ) ^ 2 * (n : ℝ) ^ 9 * muPar η u n)

/-- Equation (44): `η_min(u, n) = 2^{8+2u} · u² n⁵ · µ(u, n, d_1)`. -/
noncomputable def etaMin (η : ℝ) (u n : ℕ) : ℝ :=
  2 ^ (8 + 2 * u) * (u : ℝ) ^ 2 * (n : ℝ) ^ 5 * muPar η u n

/-- Equation (44): `λ_min(u, n, λ_run) = η_min · λ_run`. -/
noncomputable def lamMin (η : ℝ) (u n : ℕ) (lamRun : ℝ) : ℝ := etaMin η u n * lamRun

/-- Equation (44): `λ_max(u, n) = d_{u−2} / 4`. -/
noncomputable def lamMax (u n : ℕ) : ℝ := dPar n (u - 2) / 4

end Parameters

section Family

variable {u n k : ℕ}

/-- `D ∈ C^I` (Definition 6.5, p. 66): `D` is a subsystem product `⊗_{i ∈ ι} C^{σ(i)}` of members
`C^{σ(i)} ∈ 𝒞 (σ i)` with a product encoding map (Definition 3.11). -/
def InFam (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty)) {ι : Type} [Fintype ι]
    [DecidableEq ι] (σ : ι → Fin u) {K' : Type} [Fintype K'] [DecidableEq K']
    (D : EncodedCode F (ι → Fin n) (ι → Fin k) K') : Prop :=
  ∃ Ci : ι → EncodedCode F (Fin n) (Fin k) Empty, (∀ i, Ci i ∈ 𝒞 (σ i)) ∧ IsProductEncoding Ci D

/-- **Suitable for fault tolerance** (Definition 6.5, p. 66). The family `C^* = ⊔_{I ⊆ [u]} C^I`
generated by the families `C^i = 𝒞 i` of `[[n, k]]_q` CSS non-subsystem codes with CSS encoding
maps `F_q^k → C^i_Z / C^{i⊥}_X` is suitable for fault tolerance with parameters
`(q, u, n, k, d = (d_1, …, d_u))` if
1. for every `i` and `C^i ∈ C^i`, the classical codes `C^i_X, C^i_Z` have distance `≥ d_1`;
2. for every (nonempty) `I ⊆ [u]` and every `C ∈ C^I`, the CSS subsystem code `C` has distance
   `≥ d_{|I|}`;
3. for every `i`, some `(C^i, Enc) ∈ C^i` has its dual `(C^{i⊥}, Enc^⊥) ∈ C^i` (Definition 5.9);
4. for every `i`, some `(C^i_j, Enc_j) ∈ C^i`, `j ∈ [3]`, satisfy
   `Enc_1(x_1) ∗ Enc_2(x_2) ⊆ Enc_3(x_1 ∗ x_2)` for all `x_1, x_2 ∈ F_q^k`. -/
structure IsSuitableFT (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty)) (d : ℕ → ℝ) :
    Prop where
  /-- The members of each `C^i` are CSS non-subsystem codes with CSS encoding maps. -/
  members : ∀ i, ∀ C ∈ 𝒞 i, C.toCSSCode.IsNonSubsystem ∧ C.IsCSSEncoding
  /-- Item 1. -/
  classicalDist : ∀ i, ∀ C ∈ 𝒞 i,
    ENNReal.ofReal (d 1) ≤ ((codeDistance C.CX : ℕ∞) : ℝ≥0∞) ∧
      ENNReal.ofReal (d 1) ≤ ((codeDistance C.CZ : ℕ∞) : ℝ≥0∞)
  /-- Item 2. -/
  productDist : ∀ I : Finset (Fin u), I.Nonempty → ∀ (K' : Type) [Fintype K'] [DecidableEq K']
    (D : EncodedCode F (↥I → Fin n) (↥I → Fin k) K'), InFam 𝒞 Subtype.val D →
      ENNReal.ofReal (d I.card) ≤ ((D.dist : ℕ∞) : ℝ≥0∞)
  /-- Item 3. -/
  dualMember : ∀ i, ∃ C ∈ 𝒞 i, ∃ C' ∈ 𝒞 i, IsDualEncoding C C'
  /-- Item 4. -/
  multiplicative : ∀ i, ∃ C₁ ∈ 𝒞 i, ∃ C₂ ∈ 𝒞 i, ∃ C₃ ∈ 𝒞 i, IsMultiplicativeTriple C₁ C₂ C₃

end Family

end AdvFTQC.AlphabetReduction


