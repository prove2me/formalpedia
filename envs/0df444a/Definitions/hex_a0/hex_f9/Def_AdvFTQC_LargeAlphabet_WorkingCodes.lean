-- Prove2me | Definitions.hex_a0.hex_f9.Def_AdvFTQC_LargeAlphabet_WorkingCodes
-- name    : AdvFTQC_LargeAlphabet_WorkingCodes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:27.737658+00:00
-- url     : https://prove2.me/theorems/a0f90968-04fa-5dd7-a585-41d3fd285191
-- title:
--   The working codes $\mathcal B_I$, $\mathcal B_{I;i}$, $\mathcal B'$, $\mathcal D'(q,u,n,k,\lambda_{\rm run})$ (Definition 6.15) and the logical operations of Lemma 6.16
-- statement:
--   **Definition 6.15** (p. 72). For $I\subseteq[u]$,
--   $$\mathcal B_I(q,u,n,k)=\Big\{\bigsqcup_{j\in[\bar b]\times[k]^{[u]\setminus I}}(C_j,\mathrm{Enc}_{C_j}) : (C_j,\mathrm{Enc}_{C_j})\in\mathcal C^I(q,u,n,k)\ \forall j\Big\};$$
--   each code in $\mathcal B_I$ has physical qudits $N_C=[\bar b]\times[k]^{[u]\setminus I}\times[n]^I$ and logical qudits $[\bar b]\times[k]^u$ (the logical qudit $\kappa\in[k]^I$ of block $j=(b,\kappa')$ is $(b,(\kappa',\kappa))$). For $i\in[u]\setminus I$, $\mathcal B_{I;i}\subseteq\mathcal B_I$ consists of the codes for which, for every $j'\in[\bar b]\times[k]^{[u]\setminus(I\cup\{i\})}$, the $k$ codes $(C_j,\mathrm{Enc}_{C_j})$, $j=(j',j'')$, $j''\in[k]^{\{i\}}$, are equal. Then $\mathcal B'=\bigsqcup_{|I|\ge u-1}\mathcal B_I\sqcup\bigsqcup_{|I|=u-2,\,i\notin I}\mathcal B_{I;i}$ and
--   $$\mathcal D'(q,u,n,k,\lambda_{\rm run})=\big\{(C,\mathrm{Enc},\{|0^{K'_C}\rangle\langle0^{K'_C}|\},2^{N_C}|_{\ge\lambda}) : (C,\mathrm{Enc})\in\mathcal B',\ \lambda\in[\lambda_{\min},\lambda_{\max}]\big\}.$$
--
--   Also defined: the logical operations of Lemma 6.16 on $[\bar b]\times[k]^u$ (per block $\mathrm{Init}_X$/$\mathrm{Init}_Z$/identity; per block $H$/$H^\dagger$/identity; transversal $CX^a$ from a control block to a target block; transversal $CCX^a$ from two control blocks to a target block), and the shared conclusion of Lemma 6.16's choices: a circuit $\mathcal Q$ using gate set $\mathcal G$, space and time at most the given bounds, such that for every $\lambda_{\rm out}$ in a range $(\mathcal Q,2^{N'}|^{\sqcup T}_{\ge\lambda_{\rm run}},D_{\rm in},D_{\rm out}(\lambda_{\rm out}))$ is a mending fault-tolerant gadget for $\bar{\mathcal O}$.
--
--   **Formalization Note** A code of $\mathcal B_I$ is given by its blocks $j\mapsto(C_j,\mathrm{Enc}_{C_j})$; a block is an encoded code on $[n]^I$ with logical qudits $[k]^I$ and gauge register $\mathbb F_q^{g}$ ($g$ depends on the block). Two blocks are equal (`PCode.Same`) when $g$ agrees, the codes agree and the encoding maps agree as coset-valued maps. Every member of $\mathcal D'$ is `dPrime I Cj λ` with `InBPrime 𝒞 I Cj` and $\lambda\in[\lambda_{\min},\lambda_{\max}]$.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 6.15, p. 72; Lemma 6.16, pp. 72-74

import Mathlib
import Definitions.hex_bf.hex_00.Def_AdvFTQC_LargeAlphabet_SuitableFamily
import Definitions.hex_16.hex_52.Def_AdvFTQC_LargeAlphabet_FamilyD
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation
import Definitions.hex_8e.hex_ef.Def_AdvFTQC_ErrorCorrection_LogicalOps
import Definitions.hex_48.hex_bd.Def_AdvFTQC_LargeAlphabet_FaultTolerance

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-!
# The working codes `B_I`, `B_{I;i}`, `B'`, `D'` and the logical operations of Lemma 6.16

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 6.15 (p. 72) and Lemma 6.16 (pp. 72-74).

**Formalization Note.**
* For `I ⊆ [u]`, the blocks of a code in `B_I` are indexed by `j ∈ [b̄] × [k]^{[u]∖I}`
  (`JIdx u k I`); block `j` is a code `(C_j, Enc_{C_j}) ∈ C^I` on the qudits `[n]^I` with logical
  qudits `[k]^I`. Its logical qudit `κ ∈ [k]^I` is the logical qudit `(j_1, (j_2, κ)) ∈ [b̄] × [k]^u`
  (`jToL`), so every code of `B_I` has logical qudits `[b̄] × [k]^u = Lg u k`. Its physical qudits
  `N_C = [b̄] × [k]^{[u]∖I} × [n]^I` are `Σ j, [n]^I`.
* A member of `C^I` has gauge register `F_q^{k'}` with `k'` depending on the code; a block is a
  `PCode` (an encoded code with gauge register `Fin g`). Two blocks are **equal** codes with equal
  encoding maps (`PCode.Same`) when the gauge registers have the same size and the codes and
  encoding maps agree (encoding maps compared as coset-valued maps, Definition 3.10).
* A code of `D'(q, u, n, k, λ_run)` is `dPrime I Cj λ`, `(C, Enc) = ⊔_j (C_j, Enc_{C_j}) ∈ B'`
  (`InBPrime`), gauge operators `{|0^{K'_C}⟩⟨0^{K'_C}|}` and bad sets `2^{N_C}|_{≥λ}`,
  `λ ∈ [λ_min, λ_max]`; every member of `D'` has this form.
* `IsMendingStep` packages the conclusion shared by the choices in Item 2 of Lemma 6.16: a circuit
  `Q` using gate set `G`, space `≤ space` and time `≤ time` such that for every
  `λ_out ∈ [λ_lo, λ_hi]`, `(Q, 2^{N'}|^{⊔T}_{≥λ_run}, D_in, D_out(λ_out))` is a mending fault-tolerant
  gadget for `Ō`.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {u n k : ℕ}

/-- The block index set `[b̄] × [k]^{[u]∖I}` of the codes in `B_I` (Definition 6.15). -/
abbrev JIdx (u k : ℕ) (I : Finset (Fin u)) : Type := Fin (bbar u) × ({i // i ∉ I} → Fin k)

/-- The position `κ ∈ [k]^u` with coordinates `κo` outside `I` and `κi` on `I`. -/
def mergeIdx (I : Finset (Fin u)) (κo : {i // i ∉ I} → Fin k) (κi : ↥I → Fin k) : Fin u → Fin k :=
  fun i => if h : i ∈ I then κi ⟨i, h⟩ else κo ⟨i, h⟩

/-- The logical qudit `κ ∈ [k]^I` of block `j` is the logical qudit `(j_1, (j_2, κ)) ∈ [b̄] × [k]^u`. -/
def jToL (I : Finset (Fin u)) : (Σ _ : JIdx u k I, ↥I → Fin k) → Lg u k :=
  fun p => (p.1.1, mergeIdx I p.1.2 p.2)

/-- The block `j ∈ [b̄] × [k]^{[u]∖I}` containing a logical qudit `(b, κ)`. -/
def blockOf (I : Finset (Fin u)) (x : Lg u k) : JIdx u k I := (x.1, fun i => x.2 i.1)

/-- The position `κ|_I ∈ [k]^I` of a logical qudit `(b, κ)` inside its block. -/
def posOf (I : Finset (Fin u)) (x : Lg u k) : ↥I → Fin k := fun i => x.2 i.1

/-- For `I₁ ⊆ I₂`-type inclusions of complements (`[u]∖I₂ ⊆ [u]∖I₁`), the block index
`j ∈ [b̄] × [k]^{[u]∖I₁}` restricted to `[b̄] × [k]^{[u]∖I₂}`. -/
def restrictIdx {I₁ I₂ : Finset (Fin u)} (h : ∀ i, i ∉ I₂ → i ∉ I₁) (j : JIdx u k I₁) :
    JIdx u k I₂ :=
  (j.1, fun i => j.2 ⟨i.1, h i.1 i.2⟩)

variable (F) in
/-- An encoded CSS subsystem code on `[n]^ι` with logical qudits `[k]^ι` and gauge register
`F_q^g` (a block of a code in `B_I`, `ι = I`). -/
structure PCode (ι : Type) (n k : ℕ) where
  /-- The number `g = k'` of gauge qudits. -/
  g : ℕ
  /-- The code and its encoding map. -/
  code : EncodedCode F (ι → Fin n) (ι → Fin k) (Fin g)

/-- Two blocks are the same code with the same encoding map: `(C_1, Enc_1) = (C_2, Enc_2)`. -/
def PCode.Same {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : PCode F ι n k) : Prop :=
  ∃ h : P.g = Q.g, P.code.CX = Q.code.CX ∧ P.code.CZ = Q.code.CZ ∧
    ∀ x, P.code.enc x - Q.code.enc (x ∘ Sum.map id (Fin.cast h.symm)) ∈ P.code.stab

/-- The code `(C, Enc) = ⊔_{j ∈ [b̄] × [k]^{[u]∖I}} (C_j, Enc_{C_j})` of `B_I` with logical qudits
`[b̄] × [k]^u`, together with gauge operators `{|0^{K'_C}⟩⟨0^{K'_C}|}` and bad sets `2^{N_C}|_{≥λ}`
(Definition 6.15, p. 72): the decorated codes of `D'(q, u, n, k, λ_run)`. -/
noncomputable def dPrime (I : Finset (Fin u)) (Cj : JIdx u k I → PCode F ↥I n k) (lam : ℝ) :
    DecoratedCode F (Σ _ : JIdx u k I, ↥I → Fin n) (Lg u k) (Σ j, Fin (Cj j).g) :=
  ⟨relabelEnc (unionEnc fun j => (Cj j).code) (jToL I), {initState fun _ => false},
    atLeast (allSubsets _) lam⟩

/-- `⊔_j (C_j, Enc_{C_j}) ∈ B_{I;i}` (Definition 6.15, p. 72), given that it lies in `B_I`:
`i ∉ I` and for every `j' ∈ [b̄] × [k]^{[u]∖(I ∪ {i})}` the `k` codes `(C_j, Enc_{C_j})`,
`j = (j', j'')`, `j'' ∈ [k]^{{i}}`, are equal. -/
def IsBSlice (I : Finset (Fin u)) (i : Fin u) (Cj : JIdx u k I → PCode F ↥I n k) : Prop :=
  i ∉ I ∧ ∀ j₁ j₂ : JIdx u k I, j₁.1 = j₂.1 →
    (∀ i' : {i' // i' ∉ I}, i'.1 ≠ i → j₁.2 i' = j₂.2 i') → (Cj j₁).Same (Cj j₂)

/-- `⊔_j (C_j, Enc_{C_j}) ∈ B'(q, u, n, k)` (Definition 6.15, p. 72):
`B' = ⊔_{|I| ≥ u−1} B_I ⊔ ⊔_{|I| = u−2, i ∉ I} B_{I;i}`, where `B_I` asks every block to be in
`C^I`. -/
def InBPrime (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty)) (I : Finset (Fin u))
    (Cj : JIdx u k I → PCode F ↥I n k) : Prop :=
  (∀ j, InFam 𝒞 Subtype.val (Cj j).code) ∧
    (u - 1 ≤ I.card ∨ (I.card + 2 = u ∧ ∃ i, IsBSlice I i Cj))

section Steps

variable {Vin Vout K'in K'out : Type} [Fintype Vin] [DecidableEq Vin] [Fintype Vout]
  [DecidableEq Vout] [Fintype K'in] [DecidableEq K'in] [Fintype K'out] [DecidableEq K'out]

/-- The conclusion of Lemma 6.16 for one choice in its Item 2: there is a quantum circuit `Q`
using gate set `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}`, space `|N'| ≤ space` and time
`T ≤ time` such that for every `λ_out ∈ [λ_lo, λ_hi]`,
`(Q, 2^{N'}|^{⊔T}_{≥λ_run}, D_in, D_out(λ_out))` is a mending fault-tolerant gadget for `Ō`. -/
def IsMendingStep (lamRun lamLo lamHi : ℝ) (space time : ℕ)
    (Din : DecoratedCode F Vin (Lg u k) K'in) (Dout : ℝ → DecoratedCode F Vout (Lg u k) K'out)
    (Ob : Set (SupOp F (Lg u k) (Lg u k))) : Prop :=
  ∃ (N' : Type) (_ : Fintype N') (_ : DecidableEq N') (M : Type) (T : ℕ)
    (Q : Circuit F N' Vin Vout M T),
    Q.UsesGateSet IsGateG ∧ Fintype.card N' ≤ space ∧ T ≤ time ∧
    ∀ lamOut : ℝ, lamLo ≤ lamOut → lamOut ≤ lamHi →
      IsMending Q (badPow (atLeast (allSubsets N') lamRun) T) Din (Dout lamOut) Ob

end Steps

section LogicalOps

/-- Item 2a of Lemma 6.16: per block, `Init_X` (`some true`), `Init_Z` (`some false`) or the
identity (`none`) on every logical qudit of the block. -/
noncomputable def initOrIdle (I : Finset (Fin u)) (α : JIdx u k I → Option Bool) :
    SupOp F (Lg u k) (Lg u k) :=
  prodSup fun x => match α (blockOf I x) with
    | none => LinearMap.id
    | some true => initX Unit
    | some false => initZ Unit

/-- Item 2d of Lemma 6.16: per block, `H^{⊗}` (`some false`), `(H†)^{⊗}` (`some true`) or the
identity (`none`) on the logical qudits of the block. -/
noncomputable def hadOrIdle (I : Finset (Fin u)) (dch : JIdx u k I → Option Bool) :
    SupOp F (Lg u k) (Lg u k) :=
  prodSup fun x => match dch (blockOf I x) with
    | none => LinearMap.id
    | some false => sandwich (hadamard : Op F Unit) (hadamard : Op F Unit)ᴴ
    | some true => sandwich (hadamard : Op F Unit)ᴴ (hadamard : Op F Unit)

/-- Item 2f of Lemma 6.16: the basis map of the transversal `CX^{a}` from the control block `j₁`
to the target block `j` (`ctrl j = some (j₁, a)`), qudit by qudit at equal positions `κ ∈ [k]^I`. -/
def cxBlocks (I : Finset (Fin u)) (ctrl : JIdx u k I → Option (JIdx u k I × F))
    (x : Lg u k → F) : Lg u k → F :=
  fun y => match ctrl (blockOf I y) with
    | none => x y
    | some (j₁, a) => x y + a * x (j₁.1, mergeIdx I j₁.2 (posOf I y))

/-- Item 2g of Lemma 6.16: the basis map of the transversal `CCX^{a}` with control blocks `j₁, j₂`
and target block `j` (`ctrl3 j = some (j₁, j₂, a)`). -/
def ccxBlocks (I : Finset (Fin u)) (ctrl3 : JIdx u k I → Option (JIdx u k I × JIdx u k I × F))
    (x : Lg u k → F) : Lg u k → F :=
  fun y => match ctrl3 (blockOf I y) with
    | none => x y
    | some (j₁, j₂, a) =>
        x y + a * x (j₁.1, mergeIdx I j₁.2 (posOf I y)) * x (j₂.1, mergeIdx I j₂.2 (posOf I y))

end LogicalOps

end AdvFTQC.LargeAlphabet


