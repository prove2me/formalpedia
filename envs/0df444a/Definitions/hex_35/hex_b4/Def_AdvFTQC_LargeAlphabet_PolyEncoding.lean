-- Prove2me | Definitions.hex_35.hex_b4.Def_AdvFTQC_LargeAlphabet_PolyEncoding
-- name    : AdvFTQC_LargeAlphabet_PolyEncoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:00:40.832512+00:00
-- url     : https://prove2.me/theorems/35b4b66f-a37f-50f6-8e35-f31b8d5f6512
-- title:
--   Encoding maps $\mathrm{Enc}_{C,\bar\beta^I}$ of polynomial evaluation subsystem product codes (Definition 6.8)
-- statement:
--   **Definition 6.8** (p. 67). For $I\subseteq[u]$ let $C=\bigotimes_{i\in I}C^i=C^I(q,u,(\ell_i,A_i,E_i,\beta_i)_{i\in[u]})$ be a polynomial evaluation subsystem product code (Definition 4.1): $C^i_Z=\beta_i*\mathrm{ev}_{E_i}(\mathbb F_q[X]^{[0,\ell_i)})$ and $C^{i\perp}_X=\beta_i*\mathrm{ev}_{E_i}(\mathbb F_q[X]^{[0,\ell_i)}_{A_i})$. Let $A_I=\prod_{i\in I}A_i$, $E_I=\prod_{i\in I}E_i$. For every $\bar\beta_i\in(\mathbb F_q^*)^{A_i\cup E_i}$ with $\bar\beta_i|_{E_i}=\beta_i$, and $\bar\beta^I=\bigotimes_{i\in I}\bar\beta_i$, the associated CSS encoding map $\mathrm{Enc}_{C,\bar\beta^I}:\mathbb F_q^{A_I}\oplus\mathbb F_q^{K'_C}\to(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$ is given by
--   $$\mathrm{Enc}_{C,\bar\beta^I}(x,0^{K'_C})=\Big\{\bar\beta^I|_{E_I}*\mathrm{ev}_{E_I}(f) : f\in\mathbb F_q[(X_i)_{i\in I}]^{\prod_{i\in I}[0,\ell_i)},\ \bar\beta^I|_{A_I}*\mathrm{ev}_{A_I}(f)=x\Big\},$$
--   and $\mathrm{Enc}_{C,\bar\beta^I}(0,g)$ is arbitrary (footnote 19).
--
--   **Formalization Note** `IsPolyEvalEncoding ℓ A E β̄ D` says: the parameters satisfy Definition 4.1 ($A_i\cap E_i=\emptyset$, $\ell_i$ positive, $|A_i|\le\ell_i\le|E_i|$); $\bar\beta_i$ is nonzero on $A_i\cup E_i$; the code of $D$ is the subsystem product of the factor codes built from $\beta_i=\bar\beta_i|_{E_i}$; $D$'s encoding map is a CSS encoding map; and for every $x$ the coset $\mathrm{Enc}(x,0)$ equals the displayed set. Directions $i\in I$ form a finite type, $A_i,E_i$ are finsets of $\mathbb F_q$ and $A_I,E_I$ are dependent function types. $\mathbb F_q[X]^{[0,\ell)}$ is `Polynomial.degreeLT`; the multivariate box space is spanned by the monomials with every $e_i<\ell_i$.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 6.8, p. 67; Definition 4.1, pp. 33-34; Definition 3.5, p. 20

import Mathlib
import Definitions.hex_ab.hex_6d.Def_AdvFTQC_LargeAlphabet_Codes

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-!
# Encoding maps of polynomial evaluation subsystem product codes

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, Definition 6.8 (p. 67), with Definition 3.5 (p. 20) and Definition 4.1
(pp. 33-34).

**Formalization Note.**
* The directions `i ∈ I` form a finite type `ι`; the sets `A_i, E_i ⊆ F_q` are finsets, and the
  product sets `A_I = ∏_i A_i`, `E_I = ∏_i E_i` are the dependent function types
  `∀ i, A i`, `∀ i, E i`.
* `β̄_i ∈ (F_q^*)^{A_i ∪ E_i}` is a function `F_q → F_q`, nonzero on `A_i ∪ E_i` (its values elsewhere
  are not used); the code of Definition 4.1 uses `β_i = β̄_i|_{E_i}`. `β̄^I = ⊗_i β̄_i` is
  `x ↦ ∏_i β̄_i(x_i)`.
* `F_q[X]^{[0, ℓ)}` is `Polynomial.degreeLT F ℓ`; `F_q[(X_i)_{i ∈ I}]^{∏_i [0, ℓ_i)}` is the span of the
  monomials with every exponent `e_i < ℓ_i`. The factor code of Definition 4.1 is
  `C^i = (C^i_X, C^i_Z)` with `C^i_Z = β_i ∗ ev_{E_i}(F_q[X]^{[0, ℓ_i)})` and
  `(C^i_X)^⊥ = β_i ∗ ev_{E_i}(F_q[X]^{[0, ℓ_i)}_{A_i})`.
* The encoding map is stored by a lift (see `EncodedCode`); Definition 6.8 prescribes the coset
  `Enc(x, 0)` for every `x ∈ F_q^{A_I}` as the set of `β̄^I|_{E_I} ∗ ev_{E_I}(f)` over the
  polynomials `f` with `β̄^I|_{A_I} ∗ ev_{A_I}(f) = x`, and leaves `Enc(0, g)` arbitrary
  (footnote 19).
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The weighted evaluation `p ↦ β ∗ ev_E(p) = (β(x) p(x))_{x ∈ E}` of univariate polynomials. -/
noncomputable def evalW (E : Finset F) (β : F → F) : Polynomial F →ₗ[F] (↥E → F) :=
  LinearMap.pi fun x : ↥E => β x • Polynomial.leval (x : F)

/-- The weighted evaluation `f ↦ β ∗ ev_P(f) = (∏_i β_i(x_i) · f(x))_{x ∈ ∏_i P_i}` of polynomials in
the variables `(X_i)_{i ∈ ι}` on a product set `∏_i P_i`. -/
noncomputable def evalWMv {ι : Type} [Fintype ι] (P : ι → Finset F) (β : ι → F → F) :
    MvPolynomial ι F →ₗ[F] ((∀ i, ↥(P i)) → F) :=
  LinearMap.pi fun x => (∏ i, β i (x i)) • (MvPolynomial.aeval fun i => (x i : F)).toLinearMap

/-- `F_q[(X_i)_{i ∈ ι}]^{∏_i [0, ℓ_i)}`: the span of the monomials `X^e` with `e_i < ℓ_i` for all
`i` (Definition 3.5). -/
noncomputable def polyBox {ι : Type} (ℓ : ι → ℕ) : Submodule F (MvPolynomial ι F) :=
  MvPolynomial.restrictSupport F {e : ι →₀ ℕ | ∀ i, e i < ℓ i}

/-- The factor code `C^i = (C^i_X, C^i_Z)` of Definition 4.1 with weights `β`:
`C^i_Z = β ∗ ev_E(F_q[X]^{[0, ℓ)})` and `C^i_X = (β ∗ ev_E(F_q[X]^{[0, ℓ)}_A))^⊥`. -/
noncomputable def polyFactorCode (ℓ : ℕ) (A E : Finset F) (β : F → F) : CSSCode F ↥E :=
  ⟨dual ((Polynomial.degreeLT F ℓ ⊓ ⨅ a ∈ A, LinearMap.ker (Polynomial.leval a)).map (evalW E β)),
    (Polynomial.degreeLT F ℓ).map (evalW E β)⟩

/-- **The encoding map `Enc_{C, β̄^I}`** (Definition 6.8, p. 67). For the polynomial evaluation
subsystem product code `C = ⊗_{i ∈ ι} C^i = C^I(q, u, (ℓ_i, A_i, E_i, β̄_i|_{E_i}))` (Definition 4.1,
with its conditions `A_i ∩ E_i = ∅`, `ℓ_i` positive and `|A_i| ≤ ℓ_i ≤ |E_i|`)
and weights `β̄_i ∈ (F_q^*)^{A_i ∪ E_i}`, the encoded code `D` (logical qudits `A_I`) is `C` with the
CSS encoding map `Enc_{C, β̄^I} : F_q^{A_I} ⊕ F_q^{K'_C} → (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥)` given by
`Enc(x, 0) = {β̄^I|_{E_I} ∗ ev_{E_I}(f) : f ∈ F_q[(X_i)_i]^{∏_i [0, ℓ_i)}, β̄^I|_{A_I} ∗ ev_{A_I}(f) = x}`
(`Enc(0, g)` arbitrary, footnote 19). -/
def IsPolyEvalEncoding {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : ι → ℕ) (A E : ι → Finset F)
    (βbar : ι → F → F) {K' : Type} [Fintype K'] [DecidableEq K']
    (D : EncodedCode F (∀ i, ↥(E i)) (∀ i, ↥(A i)) K') : Prop :=
  (∀ i, Disjoint (A i) (E i) ∧ 0 < ℓ i ∧ (A i).card ≤ ℓ i ∧ ℓ i ≤ (E i).card) ∧
  (∀ i, ∀ x ∈ A i ∪ E i, βbar i x ≠ 0) ∧
  D.toCSSCode = subsystemProduct (fun i => polyFactorCode (ℓ i) (A i) (E i) (βbar i)) ∧
  D.IsCSSEncoding ∧
  ∀ x : (∀ i, ↥(A i)) → F,
    {v | v - D.enc (Sum.elim x 0) ∈ D.stab} =
      {v | ∃ f ∈ polyBox ℓ, evalWMv A βbar f = x ∧ v = evalWMv E βbar f}

end AdvFTQC.LargeAlphabet


