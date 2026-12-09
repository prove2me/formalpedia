-- Prove2me | Definitions.hex_90.hex_d1.Def_AdvFTQC_AlphabetReduction_LogicalOps
-- name    : AdvFTQC_AlphabetReduction_LogicalOps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:01:19.053163+00:00
-- url     : https://prove2.me/theorems/90d18db1-fc4f-5b52-bf7b-4f0ed34d7515
-- title:
--   Logical operations of Sections 5.3-5.7: the relabelling channel $I_{K^{[u]}}$, transversal $CX^a$, $CCX^a$, logical Paulis, gate sets and the multiplicativity condition (36)
-- statement:
--   * `basisMapOp f` is the matrix $|x\rangle\mapsto|f(x)\rangle$ of a map of computational basis labels.
--   * `relabelSup e` is the identity channel under a relabelling $e:X\simeq Y$ of qudits: $\rho\mapsto\rho'$ with $\rho'_{y,y'}=\rho_{y\circ e,\,y'\circ e}$.
--   * `splitCopies k ī` is the identification (Lemma 5.7, p. 50) of $K^{[u]}=\prod_{i\in[u]}[k_i]$ with $k_{\bar i}$ copies of $K^{[u]\setminus\{\bar i\}}$, $x\mapsto(x_{\bar i},x|_{[u]\setminus\{\bar i\}})$.
--   * `logicalPauli α a` is the unitary channel of the Pauli $X^a$ ($\alpha=X$) or $Z^a$ ($\alpha=Z$) on the logical qudits, $a\in\mathbb F_q^K$ (Lemma 5.13).
--   * `transversalCX a` and `transversalCCX a` are the unitary channels of $(CX^a)^{\otimes k}$ on $[k]\sqcup[k]$ and of $(CCX^a)^{\otimes k}$ on $[k]^{\sqcup3}$, acting qudit-wise across the copies: control in copy 1 and target in copy 2; controls in copies 1, 2 and target in copy 3 (Lemmas 5.14, 5.16).
--   * The gate sets $\{CX_*,\mathrm{Init}_*\}$ (Lemma 5.7), $\{H\}$ (Lemma 5.11: $H$ only, not $H^\dagger$), $\{\alpha_*\}$ (Lemma 5.13: every $X^b$, resp. every $Z^b$), $\{CX^a\}$ and $\{CCX^a\}$ for a fixed $a$ (Lemmas 5.14, 5.16).
--   * **Equation (36)**: encoded codes $(C^1,\mathrm{Enc}_1)$, $(C^2,\mathrm{Enc}_2)$, $(C^3,\mathrm{Enc}_3)$ on the same qudits with the same logical register satisfy $\mathrm{Enc}_1(x_1,0)*\mathrm{Enc}_2(x_2,0)\subseteq\mathrm{Enc}_3(x_1*x_2,0)$ for all $x_1,x_2$. Here $*$ is the componentwise product, and the cosets are multiplied elementwise: $X*Y=\{x*y:x\in X,y\in Y\}$. With empty gauge registers this is Equation (37).
--
--   **Formalization Note** $\alpha\in\{X,Z\}$ is a `Bool` (`true` is $X$). The disjoint unions $[k]^{\sqcup m}$ are sigma types `Σ _ : Fin m, K`. Equation (36) is stated on every element $\mathrm{enc}_1(x_1,0)+s_1$, $\mathrm{enc}_2(x_2,0)+s_2$ of the two cosets ($s_i\in C^i_Z\cap C^{i\perp}_X$): their product lies in the coset $\mathrm{enc}_3(x_1*x_2,0)+(C^3_Z\cap C^{3\perp}_X)$.
--
--   This definition item repeats `AdvFTQC.CodeSwitching.LogicalOps` of mission IV (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
--
--   Mission VI copy: this definition item repeats `AdvFTQC.LargeAlphabet.LogicalOps` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.7, p. 50; Lemmas 5.11, 5.13, 5.14, 5.16 and Equation (36), pp. 56-59; Equation (37), p. 60

import Mathlib
import Definitions.hex_52.hex_7d.Def_AdvFTQC_AlphabetReduction_GateSet

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Logical operations, gate sets and multiplicative triples of Sections 5.3-5.7

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_LogicalOps`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

This module repeats `AdvFTQC.CodeSwitching` (`Definitions.Def_AdvFTQC_CodeSwitching_LogicalOps`, mission IV)
declaration for declaration, under the same short names: mission IV is a draft and drafts cannot
import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Lemma 5.7 (the identification of `K^{[u]}` with `k_ī` copies of
`K^{[u]∖{ī}}`, p. 50), Lemmas 5.11, 5.13, 5.14, 5.16 (the logical unitaries `H^{⊗k}`, `α^a`,
`(CX^a)^{⊗k}`, `(CCX^a)^{⊗k}` and the gate sets `{H}`, `{α*}`, `{CXᵃ}`, `{CCXᵃ}`, `{CX*, Init*}`,
pp. 56-59), Equation (36) (p. 59) and the componentwise product `x ∗ y` (Section 3.1).

**Formalization Note.**
* `basisMapOp f` is the matrix `|x⟩ ↦ |f(x)⟩`; for a bijection `f` it is a permutation matrix,
  i.e. the unitary of a classical reversible gate (`CX^a`, `CCX^a` act this way, Definition 3.13).
* `relabelSup e` is the identity channel under a relabelling `e : X ≃ Y` of qudits:
  `ρ ↦ ρ'` with `ρ'_{y,y'} = ρ_{y∘e, y'∘e}`. Lemma 5.7's `Ō = I_{K^{[u]}}` from `K^{[u]}` to `k_ī`
  copies of `K^{[u]∖{ī}}` is `relabelSup (splitCopies k ī)`, where `splitCopies` sends
  `x ∈ K^{[u]} = ∏_i [k_i]` to the pair (copy `x_ī ∈ [k_ī]`, remaining coordinates
  `x_{-ī} ∈ K^{[u]∖{ī}}`), the identification "by definition" of p. 50.
* The disjoint union `[k] ⊔ [k]` (resp. `⊔ 3`) of logical registers is `Σ _ : Fin 2, K` (resp.
  `Fin 3`); `(CX^a)^{⊗k}` acts with qudit `(0, j)` as control and `(1, j)` as target for every
  `j ∈ K`, and `(CCX^a)^{⊗k}` with controls `(0, j)`, `(1, j)` and target `(2, j)`.
* `α ∈ {X, Z}` is a `Bool`, `true` meaning `X` (as in mission III); the logical Pauli `X^a` is
  `pauli a 0` and `Z^a` is `pauli 0 a` (Definition 3.16).
* `x ∗ y` on `F^V` is the pointwise product `x * y` of functions. Equation (36) compares cosets:
  `Enc_1(x_1, 0) ∗ Enc_2(x_2, 0) = {a ∗ b : a ∈ Enc_1(x_1, 0), b ∈ Enc_2(x_2, 0)} ⊆ Enc_3(x_1 ∗ x_2, 0)`
  is stated on every element `enc₁(x₁, 0) + s₁`, `enc₂(x₂, 0) + s₂` of the two cosets.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Ops

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The matrix `|x⟩ ↦ |f(x)⟩` of a map `f : F^X → F^Y` of computational basis labels. -/
def basisMapOp (f : (X → F) → (Y → F)) : Matrix (Y → F) (X → F) ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

/-- The identity channel under the relabelling `e : X ≃ Y` of qudits: `ρ ↦ ρ'` with
`ρ'_{y,y'} = ρ_{y∘e, y'∘e}` (the basis state `|x⟩` becomes `|x ∘ e⁻¹⟩`). -/
def relabelSup (e : X ≃ Y) : AdvFTQC.Gadgets.SupOp F X Y where
  toFun ρ := ρ.submatrix (fun y => y ∘ e) (fun y => y ∘ e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Ops

/-- The identification (p. 50) of `K^{[u]} = ∏_{i ∈ [u]} [k_i]` with `k_ī` copies of
`K^{[u]∖{ī}} = ∏_{i ≠ ī} [k_i]`: `x ↦ (x_ī, x|_{[u]∖{ī}})`. -/
def splitCopies {u : ℕ} (k : Fin u → ℕ) (ib : Fin u) :
    (∀ i, Fin (k i)) ≃ (Σ _ : Fin (k ib), ∀ i : {i // i ≠ ib}, Fin (k i)) :=
  (Equiv.piSplitAt ib (fun i => Fin (k i))).trans (Equiv.sigmaEquivProd _ _).symm

section Transversal

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The logical Pauli `α^a` on the logical qudits `K` (Lemma 5.13): `X^a` (`α = true`) or `Z^a`
(`α = false`) for `a ∈ F^K`, as the unitary channel `ρ ↦ α^a ρ (α^a)†`. -/
noncomputable def logicalPauli (α : Bool) (a : K → F) : AdvFTQC.Gadgets.SupOp F K K :=
  if α then AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.pauli a 0) (AdvFTQC.Gadgets.pauli a 0)ᴴ else AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.pauli 0 a) (AdvFTQC.Gadgets.pauli 0 a)ᴴ

/-- The basis map of `(CX^a)^{⊗k}` on `[k] ⊔ [k]`: `x_{(1, j)} ↦ a x_{(0, j)} + x_{(1, j)}`. -/
def cxMap (a : F) (x : (Σ _ : Fin 2, K) → F) : (Σ _ : Fin 2, K) → F :=
  fun p => if p.1 = 1 then a * x ⟨0, p.2⟩ + x p else x p

/-- The basis map of `(CCX^a)^{⊗k}` on `[k] ⊔ [k] ⊔ [k]`:
`x_{(2, j)} ↦ a x_{(0, j)} x_{(1, j)} + x_{(2, j)}`. -/
def ccxMap (a : F) (x : (Σ _ : Fin 3, K) → F) : (Σ _ : Fin 3, K) → F :=
  fun p => if p.1 = 2 then a * x ⟨0, p.2⟩ * x ⟨1, p.2⟩ + x p else x p

/-- The channel `ρ ↦ U ρ U†` of the unitary `U = (CX^a)^{⊗k}` on `[k] ⊔ [k]` (Lemma 5.14). -/
noncomputable def transversalCX (a : F) : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin 2, K) (Σ _ : Fin 2, K) :=
  AdvFTQC.Gadgets.sandwich (basisMapOp (cxMap a)) (basisMapOp (cxMap a))ᴴ

/-- The channel `ρ ↦ U ρ U†` of the unitary `U = (CCX^a)^{⊗k}` on `[k] ⊔ [k] ⊔ [k]`
(Lemma 5.16). -/
noncomputable def transversalCCX (a : F) : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin 3, K) (Σ _ : Fin 3, K) :=
  AdvFTQC.Gadgets.sandwich (basisMapOp (ccxMap a)) (basisMapOp (ccxMap a))ᴴ

end Transversal

section GateSets

variable {N M : Type}

/-- The gate set `{CX*, Init*}` (Lemma 5.7, Item 1): `CX^a` for every `a ∈ F_q`, `Init_X`,
`Init_Z`. -/
def IsCXInit : Gate F N M → Prop
  | Gate.cx _ _ => True
  | Gate.init _ _ => True
  | _ => False

/-- The gate set `{H}` (Lemma 5.11): the Hadamard gate `H` only (not `H†`). -/
def IsHadamardGate : Gate F N M → Prop
  | Gate.had false _ => True
  | _ => False

/-- The gate set `{α*}` (Lemma 5.13): every Pauli gate `X^b` (`α = true`) or every `Z^b`
(`α = false`), `b ∈ F_q`. -/
def IsPauliGateOf (α : Bool) : Gate F N M → Prop
  | Gate.pauliX _ _ => α = true
  | Gate.pauliZ _ _ => α = false
  | _ => False

/-- The gate set `{CX^a}` for a fixed `a ∈ F_q` (Lemma 5.14). -/
def IsCXGateOf (a : F) (g : Gate F N M) : Prop := ∃ e, g = Gate.cx a e

/-- The gate set `{CCX^a}` for a fixed `a ∈ F_q` (Lemma 5.16). -/
def IsCCXGateOf (a : F) (g : Gate F N M) : Prop := ∃ e, g = Gate.ccx a e

end GateSets

section Multiplicative

variable {V K K'₁ K'₂ K'₃ : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype K'₁] [DecidableEq K'₁] [Fintype K'₂] [DecidableEq K'₂] [Fintype K'₃] [DecidableEq K'₃]

/-- **Equation (36)** (p. 59): for every `x₁, x₂ ∈ F^K`,
`Enc_1(x₁, 0) ∗ Enc_2(x₂, 0) ⊆ Enc_3(x₁ ∗ x₂, 0)`, where the cosets are multiplied elementwise
(`X ∗ Y = {x ∗ y : x ∈ X, y ∈ Y}`, `∗` the componentwise product). With empty gauge registers this
is Equation (37) (p. 60). -/
def IsMultiplicativeTriple (D₁ : EncodedCode F V K K'₁) (D₂ : EncodedCode F V K K'₂)
    (D₃ : EncodedCode F V K K'₃) : Prop :=
  ∀ (x₁ x₂ : K → F), ∀ s₁ ∈ D₁.stab, ∀ s₂ ∈ D₂.stab,
    (D₁.enc (Sum.elim x₁ 0) + s₁) * (D₂.enc (Sum.elim x₂ 0) + s₂) -
      D₃.enc (Sum.elim (x₁ * x₂) 0) ∈ D₃.stab

end Multiplicative

end AdvFTQC.AlphabetReduction


