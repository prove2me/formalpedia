-- Prove2me | Definitions.hex_ef.hex_47.Def_IspL2_Statement
-- name    : IspL2_Statement
-- status  : Definition
-- author  : @LG
-- created : 2026-12-02T21:14:07.477895+00:00
-- url     : https://prove2.me/theorems/ef474b62-b30a-58b0-a943-17646481ad22
-- title:
--   Invariant-subspace statements on l2 (OnL2, ISP, HilbertSpaceForm)
-- statement:
--   Definitions of $\ell^2(\mathbb N,\mathbb C)$ (`L2`), the claimed counterexample statement `OnL2` (a bounded operator whose only closed invariant subspaces are $\{0\}$ and $\ell^2$), the invariant subspace problem `ISP` as usually posed, and its existential Hilbert-space form `HilbertSpaceForm`. Transcribed from the source Statement.lean (Mathlib only).
-- source:
--   Claude (Anthropic), A counterexample to the invariant subspace problem on l2, 2026, https://github.com/anthropics/formal-math/blob/main/isp-hilbert-spaces/Statement.lean

import Mathlib

namespace IspL2

/-- The Hilbert space of square-summable complex sequences. -/
abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

/-- Theorem 1.1: on l2(N,C) there is a bounded operator whose only closed invariant subspaces are bot and top. -/
def OnL2 : Prop := ∃ T : L2 →L[ℂ] L2, ∀ M : Submodule ℂ L2,
    IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- The invariant subspace problem as usually posed. -/
def ISP : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

/-- Existential form over an arbitrary separable infinite-dimensional complex Hilbert space. -/
def HilbertSpaceForm : Prop :=
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H, ∀ M : Submodule ℂ H,
        IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

end IspL2


