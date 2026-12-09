-- Prove2me | Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode
-- name    : AdvFTQC_Codes_PolyEvalProductCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:03.462433+00:00
-- url     : https://prove2.me/theorems/2b5dfbf4-01ae-520b-9ea6-86fcdce71466
-- title:
--   Polynomial evaluation subsystem product codes $C(q,u,(\ell_i,A_i,E_i,\beta_i)_{i\in[u]})$ and $C^I$ (Definition 4.1)
-- statement:
--   Definition 4.1 of arXiv:2608.16857v2 (pp. 33–34).
--
--   The data are indexed by a finite set $\iota$ (the paper's $[u]$). For each $i$ they consist of an integer $\ell_i$, finite sets $A_i,E_i\subseteq F$, and a vector $\beta_i\in F^{E_i}$. The data are **well defined** when, for every $i$, $\ell_i$ is positive, $A_i\cap E_i=\emptyset$, $|A_i|\le\ell_i\le|E_i|$, and $\beta_i\in(F^*)^{E_i}$.
--
--   For such data, $C^i=(C^i_X,C^i_Z)$ is the CSS code of length $n_i=|E_i|$ given by
--   $$C^{i\perp}_X=\beta_i*\mathrm{ev}_{E_i}\big(F[X]^{[0,\ell_i)}_{A_i}\big),\qquad C^i_Z=\beta_i*\mathrm{ev}_{E_i}\big(F[X]^{[0,\ell_i)}\big),$$
--   so that $C^i_X$ is the dual of the first code. The **polynomial evaluation subsystem product code** is $C=C(q,u,(\ell_i,A_i,E_i,\beta_i)_i)=\bigotimes_iC^i$, with coordinate set $E=\prod_iE_i$. For $I\subseteq\iota$, $C^I=C(q,|I|,(\ell_i,A_i,E_i,\beta_i)_{i\in I})$ is the code of the data restricted to $I$.
--
--   The module also introduces the following notation. $A=A_1\times\dots\times A_u\subseteq F^\iota$. The point of $F^\iota$ with coordinates $x\in\prod_iE_i$ is written $x$ again. The weight vector $\beta=\bigotimes_i\beta_i$ on $E$ is given by $\beta(x)=\prod_i\beta_i(x_i)$.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 4.1, pp. 33–34

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_f9.hex_4b.Def_AdvFTQC_Codes_PolyEvaluation
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode

namespace AdvFTQC.Codes

/-!
Definition 4.1 (arXiv:2608.16857v2, pp. 33–34): polynomial evaluation subsystem product codes
`C(q, u, (ℓᵢ, Aᵢ, Eᵢ, βᵢ)_{i ∈ [u]})` and their restrictions `C^I`.

The index type `ι` plays the role of `[u]`. Factor `i` has coordinate set `Eᵢ ⊆ F` (a `Finset`,
`F` being finite), so the product code has coordinate set `E = ∏ᵢ Eᵢ`, encoded as the type of
dependent functions `∀ i, Eᵢ`. A weight vector `βᵢ ∈ F^{Eᵢ}` is a function `Eᵢ → F`; the
condition `βᵢ ∈ (F^*)^{Eᵢ}` is part of `WellDefined`.
-/

variable {F : Type*} [Field F]

/-- The data `(ℓᵢ, Aᵢ, Eᵢ, βᵢ)_{i ∈ ι}` of Definition 4.1. -/
structure PolyEvalData (F : Type*) [Field F] (ι : Type*) where
  /-- the degree bounds `ℓᵢ` -/
  ℓ : ι → ℕ
  /-- the sets `Aᵢ ⊆ F` -/
  A : ι → Finset F
  /-- the evaluation sets `Eᵢ ⊆ F` -/
  E : ι → Finset F
  /-- the weight vectors `βᵢ ∈ F^{Eᵢ}` -/
  β : ∀ i, E i → F

namespace PolyEvalData

variable {ι : Type*} (D : PolyEvalData F ι)

/-- The hypotheses of Definition 4.1 on the data: each `ℓᵢ` is a positive integer,
`Aᵢ ∩ Eᵢ = ∅`, `|Aᵢ| ≤ ℓᵢ ≤ |Eᵢ|`, and `βᵢ ∈ (F^*)^{Eᵢ}`. -/
def WellDefined : Prop :=
  ∀ i, 0 < D.ℓ i ∧ Disjoint (D.A i) (D.E i) ∧ (D.A i).card ≤ D.ℓ i ∧ D.ℓ i ≤ (D.E i).card ∧
    ∀ x, D.β i x ≠ 0

/-- Definition 4.1: `Cⁱ_Z = βᵢ ∗ ev_{Eᵢ}(F[X]^{[0, ℓᵢ)})`. -/
noncomputable def factorZ (i : ι) : Submodule F (D.E i → F) :=
  weightCode (D.β i) ((polySpace1 F (Set.Ico (0 : ℝ) (D.ℓ i))).map (evalOn1 F (D.E i)))

/-- Definition 4.1: `(Cⁱ_X)^⊥ = βᵢ ∗ ev_{Eᵢ}(F[X]^{[0, ℓᵢ)}_{Aᵢ})`. -/
noncomputable def factorXDual (i : ι) : Submodule F (D.E i → F) :=
  weightCode (D.β i)
    ((polySpace1Vanishing F (Set.Ico (0 : ℝ) (D.ℓ i)) (D.A i : Set F)).map (evalOn1 F (D.E i)))

/-- Definition 4.1: the factor code `Cⁱ = (Cⁱ_X, Cⁱ_Z)`, with `Cⁱ_X` the dual of
`βᵢ ∗ ev_{Eᵢ}(F[X]^{[0, ℓᵢ)}_{Aᵢ})` (the paper specifies `Cⁱ_X` through its dual). -/
noncomputable def factor (i : ι) : CSSCode F (D.E i) where
  CX := dual (D.factorXDual i)
  CZ := D.factorZ i

/-- Definition 4.1: the polynomial evaluation subsystem product code
`C = C(q, u, (ℓᵢ, Aᵢ, Eᵢ, βᵢ)ᵢ) = ⊗ᵢ Cⁱ`, with coordinate set `E = ∏ᵢ Eᵢ`. -/
noncomputable def code [Fintype ι] : CSSCode F (∀ i, D.E i) :=
  CSSCode.subsystemProduct D.factor

/-- Definition 4.1: the data `(ℓᵢ, Aᵢ, Eᵢ, βᵢ)_{i ∈ I}` restricted to `I ⊆ ι`, so that
`C^I(q, u, (ℓᵢ, Aᵢ, Eᵢ, βᵢ)_{i ∈ [u]}) = C(q, |I|, (ℓᵢ, Aᵢ, Eᵢ, βᵢ)_{i ∈ I})` is
`(D.restrict I).code`. -/
def restrict (I : Finset ι) : PolyEvalData F I where
  ℓ i := D.ℓ i
  A i := D.A i
  E i := D.E i
  β i := D.β i

/-- `E = E₁ × ⋯ × E_u ⊆ F^u`: the point of `F^ι` with coordinates `x`. -/
def point (x : ∀ i, D.E i) : ι → F := fun i => (x i : F)

/-- `A = A₁ × ⋯ × A_u ⊆ F^u`. -/
def setA : Set (ι → F) := Set.univ.pi fun i => (D.A i : Set F)

/-- `β = ⊗ᵢ βᵢ`, the weight vector on `E` given by `β(x) = ∏ᵢ βᵢ(xᵢ)`. -/
def tensorWeight [Fintype ι] : (∀ i, D.E i) → F := fun x => ∏ i, D.β i (x i)

end PolyEvalData

end AdvFTQC.Codes


