-- Prove2me | Definitions.hex_46.hex_60.Def_QMAQCMASpecForr_Compressed
-- name    : QMAQCMASpecForr_Compressed
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:49.033306+00:00
-- url     : https://prove2.me/theorems/46600197-e683-528c-8cda-9c65b7fe5e72
-- title:
--   The purification isometries $\mathcal V_1$, $\mathcal V_2$ and the $\mathsf{Strong}$-averaged output of a $U$-query algorithm
-- statement:
--   - $\mathcal V_1=\sum_S|\mathrm{tt}_S\rangle\langle\mathrm{tt}_S|\otimes\bigotimes_y\big((\sqrt{1-q}|0\rangle+\sqrt q|1\rangle)\langle\bot|+(\sqrt q|0\rangle-\sqrt{1-q}|1\rangle)\langle\top|\big)$, $q=\tfrac12e^{-\kappa\gamma^{(S)}_y}$ (86), on $US$.
--   - $\mathcal V_2=\sum_{y,b}\sum_U(-1)^{b\cdot U(y)}|b,y\rangle\langle b,y|\otimes|\mathrm{tt}_U\rangle\langle\mathrm{tt}_U|$ (87), with $|\mathrm{tt}_U\rangle$ in the same basis ($|0\rangle=|\bot\rangle$, $|1\rangle=|\top\rangle$).
--   - The run of a $U$-only query algorithm with each oracle gate replaced by an operator on $A\otimes U\otimes S$ from $|0\rangle_A|\mathrm{init}\rangle_{US}$, and its reduced state $\mathrm{Tr}_{US}$ on $A$; `strongAvgOutput` is $\mathbb E_{(S,U)\sim\mathsf{Strong}}[\mathcal A^{f_U}(|0\rangle\langle0|)]$ for a rule $U\mapsto f_U$ giving the queried oracle.
--
--   **Formalization Note** The qubit $U_y$ has one computational basis: the $|0\rangle,|1\rangle$ of (86)-(87) are $|\bot\rangle,|\top\rangle$ (`false`, `true`), so $\mathcal V_1^\dagger\mathcal V_2\mathcal V_1$ is a product of matrices on one space.
-- source:
--   arXiv:2511.09551v2, eqs. (86)-(88), p. 52

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

/-!
The purification of `Strong` used in Lemma 11.2 and Corollary 11.3 of Bostanci, Haferkamp, Nirkhe,
Zhandry, *Separating QMA from QCMA with a classical oracle* (arXiv:2511.09551v2, pp. 52–53): the
unitary `𝒱₁` on `US` (eq. (86)), the controlled phase `𝒱₂` on `AU` (eq. (87)), the run of a
`U`-only query algorithm against an oracle acting on `A ⊗ U ⊗ S`, the reduced state on `A`, and
the `Strong`-averaged final state of the algorithm.
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix Classical

/-- The single-qubit block of `𝒱₁` at `y` for the multiset `S` (eq. (86)), with
`q = ½e^{−κγ^{(S)}_y}`: `|⊥⟩ ↦ √(1−q)|0⟩ + √q|1⟩`, `|⊤⟩ ↦ √q|0⟩ − √(1−q)|1⟩`
(entry `(out, in)`; `false = |0⟩ = |⊥⟩`, `true = |1⟩ = |⊤⟩`). -/
noncomputable def v1Block {n ℓ : ℕ} (s : Fin ℓ → Cube n) (y : Cube n) (out inp : Bool) : ℂ :=
  let q : ℝ := (1 / 2) * Real.exp (-kappa * gammaS s y)
  match inp, out with
  | false, false => (Real.sqrt (1 - q) : ℂ)
  | false, true => (Real.sqrt q : ℂ)
  | true, false => (Real.sqrt q : ℂ)
  | true, true => -(Real.sqrt (1 - q) : ℂ)

/-- `𝒱₁ = ∑_S |tt_S⟩⟨tt_S|_S ⊗ ⊗_y (…)` (eq. (86)) on `U ⊗ S`. -/
noncomputable def V1 {n ℓ : ℕ} : Matrix (UT n × Fock n ℓ) (UT n × Fock n ℓ) ℂ :=
  ∑ s : Fin ℓ → Cube n, (msumWeight s : ℂ) •
    Matrix.kroneckerMap (· * ·) (fun u u' : UT n => ∏ y, v1Block s y (u y) (u' y))
      (vecMulVec (ttVec s) (star (ttVec s)))

/-- `𝒱₂ = ∑_{y,b} ∑_U (−1)^{b·U(y)} |b, y⟩⟨b, y|_A ⊗ |tt_U⟩⟨tt_U|_U` (eq. (87)) on `A ⊗ U ⊗ S`
(identity on the workspace and on `S`). -/
noncomputable def V2 {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] :
    Matrix (Full n ℓ W) (Full n ℓ W) ℂ :=
  Matrix.diagonal fun p => if p.1.1 && p.2.1 p.1.2.1 then -1 else 1

/-- `𝒱₁` acting on `A ⊗ U ⊗ S` (identity on `A`). -/
noncomputable def V1full {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] :
    Matrix (Full n ℓ W) (Full n ℓ W) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Reg n W) (Reg n W) ℂ) (V1 (n := n) (ℓ := ℓ))

/-- The run of a query algorithm `A` (all of whose oracle gates query `U`) in which every oracle
gate is replaced by the operator `O` on `A ⊗ U ⊗ S`: `(V_T ⊗ id) O ⋯ O (V₀ ⊗ id) ψ₀`. The state
before the gate with index `k`. -/
noncomputable def extBefore {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] (A : QAlg n W)
    (O : Matrix (Full n ℓ W) (Full n ℓ W) ℂ) (ψ₀ : Full n ℓ W → ℂ) : ℕ → (Full n ℓ W → ℂ)
  | 0 => liftA (A.V 0) *ᵥ ψ₀
  | k + 1 =>
    if h : k < A.T then liftA (A.V ⟨k + 1, by omega⟩) *ᵥ (O *ᵥ extBefore A O ψ₀ k)
    else extBefore A O ψ₀ k

/-- The reduced density matrix `Tr_{US}[|ψ⟩⟨ψ|]` on `A`. -/
noncomputable def rhoA {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] (ψ : Full n ℓ W → ℂ) :
    Matrix (Reg n W) (Reg n W) ℂ :=
  fun a a' => ∑ e : UT n × Fock n ℓ, ψ (a, e) * star (ψ (a', e))

/-- `Tr_{US}[𝒜^{O}(|0, init⟩⟨0, init|)]`: the reduced final state on `A` of the run of `A` with
oracle `O` from `|0⟩_A |init⟩_{US}`. -/
noncomputable def purifiedOutput {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
    (A : QAlg n W) (O : Matrix (Full n ℓ W) (Full n ℓ W) ℂ) : Matrix (Reg n W) (Reg n W) ℂ :=
  rhoA (extBefore A O initFull A.T)

/-- `𝔼_{(S,U) ∼ Strong}[𝒜^{f_U}(|0⟩⟨0|)]` for a rule `f` assigning to each `U` the oracle that
`𝒜` queries: the `Strong_{1/10}`-average of the final density matrices. -/
noncomputable def strongAvgOutput {n : ℕ} (ℓ : ℕ) {W : Type} [Fintype W] [DecidableEq W]
    [Inhabited W] (A : QAlg n W) (f : Finset (Cube n) → Cube n → Bool) :
    Matrix (Reg n W) (Reg n W) ℂ :=
  ∑ s : Fin ℓ → Cube n, ∑ U : Finset (Cube n), (strongWeight kappa s U : ℂ) •
    vecMulVec (finalState A (fun _ => false) (f U) initZero)
      (star (finalState A (fun _ => false) (f U) initZero))

end QMAQCMASpecForr


