-- Prove2me | Definitions.hex_a1.hex_6d.Def_QCTradeoff_Blind
-- name    : QCTradeoff_Blind
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:22:33.168516+00:00
-- url     : https://prove2.me/theorems/a16d875e-5c49-5f15-b854-63a534a45e26
-- title:
--   Irreducible decompositions, bipartite extensions, and blind compression with auxiliary classical storage
-- statement:
--   Two vectors are orthogonal when $\langle u|v\rangle=0$. A family of states $\{\phi_i\}_{i\in S}$ is **reducible** if $S$ splits into two nonempty disjoint parts whose states are mutually orthogonal, and **irreducible** otherwise (p. 32). A map $\mathrm{blk}:\iota\to\Lambda$ is a **decomposition into orthogonal, irreducible subensembles** $E=\bigcup_la_lE_l$ (Eq. (118)) if states in different blocks are orthogonal and every block $\{i:\mathrm{blk}(i)=l\}$ is irreducible. The block weight is $a_l=\sum_{\mathrm{blk}(i)=l}p_i$ and $S(E_l)$ is the entropy of $\sum_{\mathrm{blk}(i)=l}(p_i/a_l)|\phi_i\rangle\langle\phi_i|$.
--
--   For density matrices $\omega_i$ on a finite register $C$, the bipartite extension is $F^{BC}=\{\phi_i^B\otimes\omega_i^C,p_i\}$ and $\chi(F^{BC})$ its Holevo quantity (Proposition 7.2). A state on $B\otimes C$ is **classical on $C$** if it is block diagonal in the basis $|j\rangle$ of $C$; $\mathrm{Tr}_C$ is the partial trace over $C$ and $\mathrm{Tr}[(1\otimes|j\rangle\langle j|)\rho]$ the probability of the classical outcome $j$ (Eq. (113)).
--
--   **Blind compression of $E$ to $Q$ qubits per signal plus auxiliary classical storage** (Theorem 7.3): for all $\epsilon,\delta>0$ there is $N$ such that for every $n>N$ there are registers of dimensions $d_B$ and $d_C$ (unrestricted), a CPTP encoder $\Lambda:(\mathbb C^H)^{\otimes n}\to B\otimes C$ whose output on every signal $\phi_I$ is classical on $C$, and a CPTP decoder $D$ with $\sum_Ip_I\langle\phi_I|D(\Lambda(\phi_I))|\phi_I\rangle\ge1-\epsilon$ and $\frac1n\log d_B\le Q+\delta$.
--
--   **Formalization Note** The paper takes the notion of blind compression with auxiliary classical storage from [4]: Definition 2.1's CPTP encoder, with the output of Eq. (9) (classical $C$), and no bound on the classical register. Classicality is required on the signal states, which is the form of Eq. (9). Composing $\Lambda$ with the dephasing of $C$ makes it hold for every input, so this is no restriction.
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Section 7, pp. 31-33, Eqs. (113)-(119); Definition 2.1, pp. 6-7

import Mathlib
import Definitions.hex_01.hex_96.Def_QCTradeoff_Ensemble
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

set_option autoImplicit false

open Matrix
open scoped Kronecker

/-!
Reducible and irreducible ensembles, decompositions into orthogonal irreducible subensembles,
bipartite extensions and blind compression with auxiliary classical storage (Hayden, Jozsa,
Winter, *Trading quantum for classical resources in quantum data compression*,
arXiv:quant-ph/0204038v1, Section 7, pp. 32-33, Eq. (118); Definition 2.1, pp. 6-7).
-/

namespace QCTradeoff

/-- Two vectors are orthogonal: `⟨u|v⟩ = 0`. -/
def Orth {H : Type} [Fintype H] (u v : H → ℂ) : Prop :=
  dotProduct (star u) v = 0

/-- The states `{ψ i : i ∈ S}` form an **irreducible** family (p. 32): they cannot be split into two
nonempty sets with orthogonal supports, i.e. there is no partition `S = A ∪ B` into nonempty
disjoint parts with `ψ a ⊥ ψ b` for all `a ∈ A`, `b ∈ B`. -/
def IsIrreducibleOn {ι H : Type} [Fintype H] (ψ : ι → H → ℂ) (S : Set ι) : Prop :=
  ¬ ∃ A B : Set ι, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
    ∀ a ∈ A, ∀ b ∈ B, Orth (ψ a) (ψ b)

/-- `blk : ι → Λ` is a **decomposition into orthogonal, irreducible subensembles** `E = ⋃_l a_l E_l`
(Eq. (118)): states in different blocks are orthogonal and every block `{i : blk i = l}` is
irreducible. -/
def IsOrthIrredDecomp {ι H Λ : Type} [Fintype H] (ψ : ι → H → ℂ) (blk : ι → Λ) : Prop :=
  (∀ i j, blk i ≠ blk j → Orth (ψ i) (ψ j)) ∧ ∀ l, IsIrreducibleOn ψ {i | blk i = l}

/-- The block weight `a_l = ∑_{i : blk i = l} p_i`. -/
noncomputable def blockWeight {ι Λ : Type} [Fintype ι] [DecidableEq Λ] (p : ι → ℝ) (blk : ι → Λ)
    (l : Λ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => blk i = l), p i

/-- The entropy `S(E_l)` of the subensemble `E_l = {|ϕ_i⟩, p_i / a_l}_{blk i = l}`. -/
noncomputable def blockEntropy {ι H Λ : Type} [Fintype ι] [Fintype H] [DecidableEq H]
    [DecidableEq Λ] (E : Ensemble ι H) (blk : ι → Λ) (l : Λ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy
    (∑ i ∈ Finset.univ.filter (fun i => blk i = l),
      ((E.p i / blockWeight E.p blk l : ℝ) : ℂ) • proj (E.ψ i))

/-- The Holevo quantity `χ(F^{BC})` of the bipartite extension
`F^{BC} = {ϕ_i^B ⊗ ω_i^C, p_i}` of the ensemble (Proposition 7.2). -/
noncomputable def extHolevo {ι H C : Type} [Fintype ι] [Fintype H] [DecidableEq H] [Fintype C]
    [DecidableEq C] (E : Ensemble ι H) (ω : ι → Matrix C C ℂ) : ℝ :=
  holevo (fun i => proj (E.ψ i) ⊗ₖ ω i) E.p

/-- A state on `B ⊗ C` is classical on `C`: block diagonal in the basis `{|j⟩}` of `C`. -/
def IsClassicalOn {B C : Type} (ρ : Matrix (B × C) (B × C) ℂ) : Prop :=
  ∀ x y, x.2 ≠ y.2 → ρ x y = 0

/-- The partial trace `Tr_C ρ` over the classical register of a state on `B ⊗ C`. -/
noncomputable def traceC {B C : Type} [Fintype C] (ρ : Matrix (B × C) (B × C) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ j, ρ (b, j) (b', j)

/-- The probability `Tr[(1 ⊗ |j⟩⟨j|) ρ]` of the classical outcome `j` in a state `ρ` on `B ⊗ C`. -/
noncomputable def cProb {B C : Type} [Fintype B] (ρ : Matrix (B × C) (B × C) ℂ) (j : C) : ℝ :=
  (∑ b, ρ (b, j) (b, j)).re

/-- **Blind compression to `Q` qubits per signal plus auxiliary classical storage** (Theorem 7.3;
Definition 2.1 with a CPTP encoder and Eq. (9)): for all `ε, δ > 0` there is `N` such that for every
`n > N` there are registers `B` (dimension `d_B`) and `C` (dimension `d_C`, unrestricted), a CPTP
encoder `Λ : (ℂ^H)^{⊗n} → B ⊗ C` whose output on every signal `ϕ_I` is classical on `C`, and a CPTP
decoder `D` with `∑_I p_I ⟨ϕ_I| D(Λ(ϕ_I)) |ϕ_I⟩ ≥ 1 − ε` and `(1/n) log₂ d_B ≤ Q + δ`. -/
def BlindCanCompress {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (Q : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n > N, ∃ (dB dC : ℕ)
    (Λ : WildeQIT.QChannel (Fin n → H) (Fin dB × Fin dC))
    (D : WildeQIT.QChannel (Fin dB × Fin dC) (Fin n → H)),
    (∀ I : Fin n → ι, IsClassicalOn (Λ.apply (proj (blockVec E.ψ I)))) ∧
    1 - ε ≤ ∑ I, blockProb E.p I * fid (blockVec E.ψ I) (D.apply (Λ.apply (proj (blockVec E.ψ I)))) ∧
    Real.logb 2 dB / n ≤ Q + δ

end QCTradeoff


