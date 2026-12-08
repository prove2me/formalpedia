-- Prove2me | Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode
-- name    : ChainMapHierarchy_CSSCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:20.111724+00:00
-- url     : https://prove2.me/theorems/499625d0-88ac-5cb2-9333-26802d1a1847
-- title:
--   The CSS code of a based complex, joint code spaces, logical bases, logical basis states and logical tensors
-- statement:
--   For a based complex $C$ over $\mathbb F_2$: qubits $B(C_0)$, stabilizer generators $Z_{\partial_1p}$ ($p\in B(C_1)$) and $X_{d_0v}$ ($v\in B(C_{-1})$) (Eq. (16)), and the **code space** = their joint $+1$ eigenspace (Theorem III.2). For a family of codes, the **joint code space** on the disjoint union of their qubits is the joint $+1$ eigenspace of all their generators.
--
--   A **logical basis** consists of $0$-cycle representatives $\mathrm{zrep}_\alpha$ of a basis $\{L_\alpha\}$ of $H_0(C)$ and $0$-cocycle representatives $\mathrm{xrep}_\alpha$ of the dual basis $\{L^\alpha\}$ of $H^0(C)$ ($L^\alpha(L_\beta)=\delta_{\alpha\beta}$). The **logical basis state** $|\bar s\rangle$, $s\in\mathbb F_2^k$, is the (unnormalized) uniform superposition of the configurations in $\sum_\alpha s_\alpha\mathrm{xrep}_\alpha+\operatorname{im}d_0$, i.e. $X_{\sum s_\alpha\mathrm{xrep}_\alpha}\sum_{a\in\operatorname{im}d_0}X_a|0\cdots0\rangle$ (cf. Eq. (245)); joint states are tensor products.
--
--   The **logical tensor** $\varphi_*^{L_1\cdots L_\ell}$ of a chain $\varphi$ of $[C[\ell]]$ (Eq. (79)) is its all-degree-zero tensor contracted with $\mathrm{xrep}$ on every leg; the phase of $\prod(C^{\ell-1}\bar Z_{L_\ell,\dots,L_1})^{T^{L_1\cdots L_\ell}}$ on $|\bar s_1,\dots,\bar s_\ell\rangle$ is $(-1)^{\sum T^{L_1\cdots L_\ell}s_{1,L_1}\cdots s_{\ell,L_\ell}}$.
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.2, Corollary III.3, Eqs. (16)-(17), (79), (245), pp. 11, 25, 50

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex
import Definitions.hex_33.hex_7c.Def_ChainMapHierarchy_Qubits

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# The CSS code of a based complex, joint code spaces, logical bases and logical states

arXiv:2609.02999v1, Theorem III.2 and Corollary III.3 (p. 11), Eqs. (14), (16)-(17), (21), (79)
(pp. 11-12, 25), Eq. (245) (p. 50).

* The qubits of `C` are `B(C_0)`; a `0`-chain `b` gives `Z_b` and a `0`-cochain `a` gives `X_a`
  (Eq. (14)). The stabilizer generators are `Z_{∂_1 p}` (`p ∈ B(C_1)`) and `X_{d_0 v}`
  (`v ∈ B(C_{-1})`) (Eq. (16)); the code space is their joint `+1` eigenspace.
* Several codes `C_(i1), …, C_(iℓ)` act on the disjoint union of their qubits; the joint code space
  is the joint `+1` eigenspace of all their generators (the tensor product of the code spaces).
* A logical basis of `C` is a basis `{L_α}` of `H_0(C)` (cycle representatives `zrep α`) together
  with the dual basis `{L^α}` of `H^0(C)` (cocycle representatives `xrep α`, `L^α(L_β) = δ_{αβ}`).
  The logical computational basis state `|s̄⟩` (`s ∈ 𝔽₂^k`) is the uniform superposition of the
  computational basis states `|Σ_α s_α xrep α + d_0 v⟩` over the `0`-coboundaries `d_0 v`
  (unnormalized): `|s̄⟩ = X_{Σ s_α xrep α} Σ_{a ∈ im d_0} X_a |0…0⟩` (cf. Eq. (245)).
-/

namespace BasedComplex

variable (C : F2Complex)

/-- The restriction of a vector on all basis elements to the qubits `B(C_0)`. -/
def toQ (v : C.ι → ZMod 2) : C.Qubit → ZMod 2 := fun q => v q.1

/-- The `0`-chain (or `0`-cochain) of a qubit configuration (zero off degree `0`). -/
def ofQ (u : C.Qubit → ZMod 2) : C.ι → ZMod 2 :=
  fun x => if h : C.deg x = 0 then u ⟨x, h⟩ else 0

/-- The basis vector of a basis element. -/
def basisVec (x : C.ι) : C.ι → ZMod 2 := Pi.single x 1

/-- The `Z`-type stabilizer generators `Z_{∂_1 p}`, `p ∈ B(C_1)` (Eq. (16)), as vectors on the
qubits. -/
def zChecks : Set (C.Qubit → ZMod 2) :=
  {u | ∃ p, C.deg p = 1 ∧ u = C.toQ (C.bdMap (C.basisVec p))}

/-- The `X`-type stabilizer generators `X_{d_0 v}`, `v ∈ B(C_{-1})` (Eq. (16)), as vectors on the
qubits. -/
def xChecks : Set (C.Qubit → ZMod 2) :=
  {u | ∃ v, C.deg v = -1 ∧ u = C.toQ (C.cobdMap (C.basisVec v))}

/-- The code space of the CSS code of `C` (Theorem III.2): the joint `+1` eigenspace of the
generators of Eq. (16) on `(ℂ²)^{⊗ B(C_0)}`. -/
def codeSpace : Submodule ℂ (State C.Qubit) := codeSpaceOf C.zChecks C.xChecks

end BasedComplex

open BasedComplex

/-- The qubits of a family of codes `C_(i1), …, C_(iℓ)`: the disjoint union of their `B(C_0)`. -/
abbrev JQ {m : ℕ} (C : Fin m → F2Complex) : Type := Σ j, (C j).Qubit

/-- A vector on the qubits of code `j`, extended by zero to all the qubits of the family. -/
def embedJ {m : ℕ} (C : Fin m → F2Complex) (j : Fin m) (u : (C j).Qubit → ZMod 2) :
    JQ C → ZMod 2 :=
  fun p => (Pi.single (M := fun i => (C i).Qubit → ZMod 2) j u) p.1 p.2

/-- The joint code space of a family of codes: the joint `+1` eigenspace of the stabilizer
generators of every code of the family. -/
def jointCodeSpace {m : ℕ} (C : Fin m → F2Complex) : Submodule ℂ (State (JQ C)) :=
  codeSpaceOf (⋃ j, embedJ C j '' (C j).zChecks) (⋃ j, embedJ C j '' (C j).xChecks)

/-- The joint code space of two codes `C`, `D` on `B(C_0) ⊔ B(D_0)`. -/
def pairCodeSpace (C D : F2Complex) : Submodule ℂ (State (C.Qubit ⊕ D.Qubit)) :=
  codeSpaceOf ((fun u => Sum.elim u 0) '' C.zChecks ∪ (fun u => Sum.elim 0 u) '' D.zChecks)
    ((fun u => Sum.elim u 0) '' C.xChecks ∪ (fun u => Sum.elim 0 u) '' D.xChecks)

/-- A logical basis of the CSS code of `C`: cycle representatives `zrep` of a basis `{L_α}` of
`H_0(C)` and cocycle representatives `xrep` of the dual basis `{L^α}` of `H^0(C)`
(`L^α(L_β) = δ_{αβ}`, p. 13 and p. 25). -/
structure LogicalBasis (C : F2Complex) where
  /-- the number of logical qubits -/
  k : ℕ
  /-- `0`-cycle representatives of a basis of `H_0(C)` (logical `Z̄`) -/
  zrep : Fin k → C.ι → ZMod 2
  /-- `0`-cocycle representatives of the dual basis of `H^0(C)` (logical `X̄`) -/
  xrep : Fin k → C.ι → ZMod 2
  zrep_mem : ∀ α, zrep α ∈ C.cycles 0
  xrep_mem : ∀ α, xrep α ∈ C.cocycles 0
  z_span : C.boundaries 0 ⊔ Submodule.span (ZMod 2) (Set.range zrep) = C.cycles 0
  x_span : C.coboundaries 0 ⊔ Submodule.span (ZMod 2) (Set.range xrep) = C.cocycles 0
  z_indep : ∀ c : Fin k → ZMod 2, (∑ α, c α • zrep α) ∈ C.boundaries 0 → c = 0
  x_indep : ∀ c : Fin k → ZMod 2, (∑ α, c α • xrep α) ∈ C.coboundaries 0 → c = 0
  dual : ∀ α β, C.pair (xrep α) (zrep β) = if α = β then 1 else 0

/-- The logical computational basis state `|s̄⟩` of a code with logical basis `LB` (unnormalized):
amplitude `1` on the configurations `y` with `y - Σ_α s_α xrep α ∈ im d_0`, `0` elsewhere. -/
def logState {C : F2Complex} (LB : LogicalBasis C) (s : Fin LB.k → ZMod 2) : State C.Qubit :=
  fun y => if C.ofQ y - ∑ α, s α • LB.xrep α ∈ C.coboundaries 0 then 1 else 0

/-- The joint logical basis state `|s̄_1, …, s̄_ℓ⟩` of a family of codes (the tensor product of the
logical basis states of the codes). -/
def jointLogState {m : ℕ} {C : Fin m → F2Complex} (LB : ∀ j, LogicalBasis (C j))
    (s : ∀ j, Fin (LB j).k → ZMod 2) : State (JQ C) :=
  fun y => ∏ j, logState (LB j) (s j) fun q => y ⟨j, q⟩

/-- The joint logical basis state of two codes. -/
def pairLogState {C D : F2Complex} (LC : LogicalBasis C) (LD : LogicalBasis D)
    (sC : Fin LC.k → ZMod 2) (sD : Fin LD.k → ZMod 2) : State (C.Qubit ⊕ D.Qubit) :=
  tensorState (logState LC sC) (logState LD sD)

/-- A qubit configuration of the family, read on all basis elements of code `j` (zero off
degree `0`). -/
def cfgExt {m : ℕ} {C : Fin m → F2Complex} (y : Cfg (JQ C)) (j : Fin m) : (C j).ι → ZMod 2 :=
  fun e => if h : (C j).deg e = 0 then y ⟨j, ⟨e, h⟩⟩ else 0

/-- The logical tensor `φ_*^{L_1 ⋯ L_ℓ}` of a chain `f` of `[C[ℓ]]` (Eq. (79) and p. 25): the
all-degree-zero component of `f` contracted with the dual-basis cocycle representatives
`xrep_j α_j` on every leg. For a `0`-cycle this is the all-degree-zero component of the induced
map on (co)homology in the chosen logical bases. -/
def logTensor (n : ℕ) (C : Fin (n + 1) → F2Complex) (LB : ∀ j, LogicalBasis (C j))
    (f : (iterHom n C).ι → ZMod 2) (α : ∀ j, Fin (LB j).k) : ZMod 2 :=
  ∑ x, physTensor n C f x * ∏ j, (LB j).xrep (α j) (tupleOf n C x j)

/-- The phase exponent `Σ_{L_1, …, L_ℓ} T^{L_1⋯L_ℓ} s_{1,L_1} ⋯ s_{ℓ,L_ℓ}` of the logical gate
`∏ (C^{ℓ-1}Z̄_{L_ℓ,…,L_1})^{T^{L_1⋯L_ℓ}}` on the logical basis state `|s̄_1, …, s̄_ℓ⟩`. -/
def multilinPhase {m : ℕ} {k : Fin m → ℕ} (T : (∀ j, Fin (k j)) → ZMod 2)
    (s : ∀ j, Fin (k j) → ZMod 2) : ZMod 2 :=
  ∑ α : (∀ j, Fin (k j)), T α * ∏ j, s j (α j)

end ChainMapHierarchy


