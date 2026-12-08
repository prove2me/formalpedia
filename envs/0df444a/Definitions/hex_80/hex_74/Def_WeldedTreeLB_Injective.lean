-- Prove2me | Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective
-- name    : WeldedTreeLB_Injective
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:19.895917+00:00
-- url     : https://prove2.me/theorems/8074cebb-07a8-50de-aebf-91d2e4a6e7d8
-- title:
--   Compressed injective oracle ciO, its sanitized version ciO̅ (Definition 2.5), ciO^db, R_bad, ‖·‖_{≤t}, and the three experiments
-- statement:
--   Section 2.2, for $N<M$, with $[N]=\{x\in[M]:x<N\}$.
--
--   - $O_f$ for an injection $f:[N]\hookrightarrow[M]$ (18): forward on $x\in[N]$, inverse on $x\in\mathrm{Im}(f)$, identity otherwise.
--   - $P_0$ (19) and $P_1$ (20) lookups; $C_0=C$, $C_1=FCF$; $A=\sum_{x\in[N]}|x\rangle\langle x|$, $\Pi_0$ (21), $\overline\Pi_0=C_0\Pi_0C_0^\dagger$ (22), $\overline C_0^\dagger=\Pi_0C_0^\dagger$, $\overline C_0=C_0\Pi_0$ (23).
--   - $\mathrm{ciO}=\sum_b|b\rangle\langle b|\otimes C_bP_bC_b^\dagger$ (24), $\overline{\mathrm{ciO}}=|0\rangle\langle0|\otimes(\overline C_0P_0\overline C_0^\dagger A+A^\perp)+|1\rangle\langle1|\otimes P_1$ (25), $\mathrm{ciO}^{db}=|0\rangle\langle0|\otimes C_0P_0C_0^\dagger+|1\rangle\langle1|\otimes P_1$ (27), $R_{\mathrm{bad}}=|0\rangle\langle0|\otimes A(1-\overline\Pi_0)$ (28), $\|T\|_{\le t}=\|T\Pi^{db}_{\le t}\|$.
--   - The experiments: $\rho^{(f)}_A$ (average over uniform injections), and the joint states after $q$ queries to $\mathrm{ciO}$, $\overline{\mathrm{ciO}}$ from $|\emptyset\rangle$.
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Section 2.2, eqs. (18)-(28), pp. 7-9; Definition 2.5, p. 8

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm

/-!
# Compressed expanding (injective) oracles

Section 2.2 of arXiv:2609.26712v1 (pp. 7–10): the oracle `O_f` of an expanding injection
`f : [N] ↪ [M]`, the compressed injective oracle `ciO` and its sanitized version `ciO̅`
(Definition 2.5), the auxiliary oracle `ciO^db`, the projector `R_bad`, and the three experiments
of Corollary 2.8.
-/

namespace WeldedTreeLB

open scoped ComplexConjugate

variable {N M k : ℕ}

/-- `[N]`, identified with the fixed subset `{x ∈ [M] : x < N}` of `[M]` (p. 8). -/
abbrev InjDom (N M : ℕ) := {x : Fin M // x.val < N}

open Classical in
/-- The ordinary injection oracle `O_f` (eq. (18), p. 8) on the query registers `(b, x, z)`,
`x ∈ [M]`: `|0, x, z⟩ ↦ |0, x, z ⊕ f(x)⟩` for `x ∈ [N]`, `|1, x, z⟩ ↦ |1, x, z ⊕ f⁻¹(x)⟩` for
`x ∈ Im(f)`, and the identity otherwise. -/
noncomputable def injOracle (enc : Fin M ↪ Bits k) (f : InjDom N M ↪ Fin M) :
    Op (CPReg M k × Unit) :=
  basisMap fun a =>
    ((a.1.1, a.1.2.1,
      if a.1.1 then
        (if h : ∃ u, f u = a.1.2.1 then bxor a.1.2.2 (enc (Classical.choose h).1) else a.1.2.2)
      else
        (if h : a.1.2.1.val < N then bxor a.1.2.2 (enc (f ⟨a.1.2.1, h⟩)) else a.1.2.2)), a.2)

/-- The forward lookup `P₀|x, z⟩|I⟩ = |x, z ⊕ I(x)⟩|I⟩` for `x ∈ [N] ∩ Dom(I)`, identity
otherwise (eq. (19), p. 8). -/
noncomputable def lookup0 (N : ℕ) (enc : Fin M ↪ Bits k) : Op (CPReg M k × PPerm M) :=
  basisMap fun a =>
    ((a.1.1, a.1.2.1,
      match a.2 a.1.2.1 with
      | some y => if a.1.2.1.val < N then bxor a.1.2.2 (enc y) else a.1.2.2
      | none => a.1.2.2), a.2)

/-- The inverse lookup `P₁|x, z⟩|I⟩ = |x, z ⊕ I⁻¹(x)⟩|I⟩` for `x ∈ Im(I)` with `I⁻¹(x) ∈ [N]`,
identity otherwise (eq. (20), p. 8). -/
noncomputable def lookup1 (N : ℕ) (enc : Fin M ↪ Bits k) : Op (CPReg M k × PPerm M) :=
  basisMap fun a =>
    ((a.1.1, a.1.2.1,
      match a.2.symm a.1.2.1 with
      | some y => if y.val < N then bxor a.1.2.2 (enc y) else a.1.2.2
      | none => a.1.2.2), a.2)

/-- `C₀ = C`, compression controlled on `x` (p. 8). -/
noncomputable def cC0 : Op (CPReg M k × PPerm M) := cC

/-- `C₁ = F C F` (p. 8). -/
noncomputable def cC1 : Op (CPReg M k × PPerm M) := cF * cC * cF

open Classical in
/-- `A = ∑_{x ∈ [N]} |x⟩⟨x|` on the query point (eq. (21), p. 8). -/
noncomputable def projA (N : ℕ) : Op (CPReg M k × PPerm M) :=
  diagProj fun a : CPReg M k × PPerm M => a.1.2.1.val < N

open Classical in
/-- `Π₀ = ∑_x |x⟩⟨x| ⊗ ∑_{x ∈ Dom(I)} |I⟩⟨I|` (eq. (21), p. 8). -/
noncomputable def projPi0 : Op (CPReg M k × PPerm M) :=
  diagProj fun a : CPReg M k × PPerm M => a.2 a.1.2.1 ≠ none

/-- `Π̄₀ = C₀ Π₀ C₀†` (eq. (22), p. 8). -/
noncomputable def projPi0bar : Op (CPReg M k × PPerm M) :=
  cC0 * projPi0 * dag cC0

/-- The sanitized forward decompression `C̄₀† := Π₀ C₀†` (eq. (23), p. 8). -/
noncomputable def cC0barDag : Op (CPReg M k × PPerm M) :=
  projPi0 * dag cC0

/-- The sanitized forward compression `C̄₀ := C₀ Π₀` (eq. (23), p. 8). -/
noncomputable def cC0bar : Op (CPReg M k × PPerm M) :=
  cC0 * projPi0

/-- The compressed injective oracle `ciO = ∑_b |b⟩⟨b| ⊗ C_b P_b C_b†` (eq. (24), p. 8). -/
noncomputable def ciO (N : ℕ) (enc : Fin M ↪ Bits k) : Op (CPReg M k × PPerm M) :=
  selDir fun b =>
    if b then cC1 * lookup1 N enc * dag cC1 else cC0 * lookup0 N enc * dag cC0

/-- The sanitized compressed injective oracle
`ciO̅ = |0⟩⟨0| ⊗ (C̄₀ P₀ C̄₀† A + A^⊥) + |1⟩⟨1| ⊗ P₁` (eq. (25), p. 8). -/
noncomputable def ciObar (N : ℕ) (enc : Fin M ↪ Bits k) : Op (CPReg M k × PPerm M) :=
  selDir fun b =>
    if b then lookup1 N enc
    else cC0bar * lookup0 N enc * cC0barDag * projA N + (1 - projA N)

/-- The auxiliary oracle `ciO^db = |0⟩⟨0| ⊗ C₀ P₀ C₀† + |1⟩⟨1| ⊗ P₁` (eq. (27), p. 8). -/
noncomputable def ciOdb (N : ℕ) (enc : Fin M ↪ Bits k) : Op (CPReg M k × PPerm M) :=
  selDir fun b => if b then lookup1 N enc else cC0 * lookup0 N enc * dag cC0

/-- `R_bad = |0⟩⟨0| ⊗ A(1 − Π̄₀)` (eq. (28), p. 9). -/
noncomputable def Rbad (N : ℕ) : Op (CPReg M k × PPerm M) :=
  selDir fun b => if b then 0 else projA N * (1 - projPi0bar)

open Classical in
/-- `Π^db_{≤t}`: the projector onto databases of size at most `t` (p. 9). -/
noncomputable def sizeLe {R : Type} [Fintype R] [DecidableEq R] {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (t : ℕ) : Op (R × PEquiv α β) :=
  diagProj fun a : R × PEquiv α β => dbSize a.2 ≤ t

/-- `‖T‖_{≤t} := ‖T Π^db_{≤t}‖` (p. 9). -/
noncomputable def normLe {R : Type} [Fintype R] [DecidableEq R] {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (T : Op (R × PEquiv α β)) (t : ℕ) : ℝ :=
  ‖T * sizeLe t‖

/-! ### The three experiments of Corollary 2.8 -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- `ρ_A^{(f)}`: the final reduced state after `q` queries to `O_f`, for a uniformly random
injection `f : [N] ↪ [M]`. -/
noncomputable def injRho (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (q : ℕ) : Matrix (CPReg M k × W) (CPReg M k × W) ℂ :=
  ((Fintype.card (InjDom N M ↪ Fin M) : ℂ))⁻¹ •
    ∑ f : InjDom N M ↪ Fin M, reduced (run U (injOracle enc f) (tens init (ket ())) q)

/-- The joint state after `q` queries to `ciO` from the empty database. -/
noncomputable def ciOState (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (q : ℕ) : Hil ((CPReg M k × W) × PPerm M) :=
  run U (ciO N enc) (tens init (ket ⊥)) q

/-- The (subnormalized) joint state after `q` queries to `ciO̅` from the empty database. -/
noncomputable def ciObarState (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (q : ℕ) : Hil ((CPReg M k × W) × PPerm M) :=
  run U (ciObar N enc) (tens init (ket ⊥)) q

end WeldedTreeLB


