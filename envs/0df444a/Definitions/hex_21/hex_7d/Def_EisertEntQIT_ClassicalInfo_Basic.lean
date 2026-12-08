-- Prove2me | Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic
-- name    : EisertEntQIT_ClassicalInfo_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:47.747281+00:00
-- url     : https://prove2.me/theorems/217dd066-4415-5223-bfd7-3b9c68670f42
-- title:
--   Pure states ($\rho^2=\rho$)
-- statement:
--   A **pure state** (p. 8, PDF 18: "A state ρ is a pure state if ρ² = ρ, otherwise it is said to be a mixed state") is a state $\sigma$ — a positive semidefinite matrix of trace one (published `WildeQIT.IsDensityOperator`) — with $\sigma^2=\sigma$.
--
--   **Formalization Note** The other objects this chapter uses (partial traces, $|\psi\rangle\langle\psi|$, unit vectors, $\sigma^{\otimes n}$, product operators, separable states, $E_R$) come from the shared modules `EisertEntQIT.ModifiedREE.Basic`, `EisertEntQIT.ModifiedREE.Measures` and `EisertEntQIT.Negativity.Basic`.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §1.1, p. 8

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic
import Definitions.hex_f9.hex_2a.Def_EisertEntQIT_ModifiedREE_Distillable
import Definitions.hex_51.hex_f4.Def_EisertEntQIT_ModifiedREE_Measures
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic

/-!
# Bipartite states, partial trace, pure states, `n` copies, separable states and the relative
# entropy of entanglement (Eisert, *Entanglement in Quantum Information Theory*, Ch. 1–2)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1.

A bipartite operator on `H_A ⊗ H_B` is a complex matrix indexed by `a × b`, Alice's index first.
States are the published `WildeQIT.IsDensityOperator` (positive semidefinite, trace one; p. 8,
PDF 18). `S(σ‖ρ)` is the published `WildeQIT.QMemory.qRelEntropy` (base 2, `+∞` when
`supp σ ⊄ supp ρ`; Eq. (7.7), p. III, PDF 135).
-/

namespace EisertEntQIT.ClassicalInfo

open Matrix WildeQIT WildeQIT.QMemory

/-- A **pure state**: a state `σ` with `σ² = σ` (a rank-one projection `|ψ⟩⟨ψ|`). -/
def IsPureState {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) : Prop :=
  IsDensityOperator σ ∧ σ * σ = σ

end EisertEntQIT.ClassicalInfo


