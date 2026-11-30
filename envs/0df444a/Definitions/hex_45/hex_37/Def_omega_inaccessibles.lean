-- Prove2me | Definitions.hex_45.hex_37.Def_omega_inaccessibles
-- name    : omega_inaccessibles
-- status  : Definition
-- author  : @LG
-- created : 2026-11-29T02:07:42.969353+00:00
-- url     : https://prove2.me/theorems/4537174c-442d-563c-a0b1-c0545c505faa
-- title:
--   Carneiro's hypothesis: ω many inaccessible cardinals
-- statement:
--   **Carneiro's hypothesis: $\omega$ many inaccessible cardinals.** Verbatim transcription of the `OmegaInaccessibles` definition from `ConLecheBridge/Carneiro.lean` — itself copied verbatim from Mario Carneiro's lean4lean-model (`Lean4LeanModel/Consistency.lean`, <https://github.com/digama0/lean4lean-model>):
--
--   > There are $\omega$ inaccessible cardinals: a strictly increasing $\mathbb{N}$-indexed sequence of them, one to interpret each Lean universe `Sort 0, Sort 1, ...`.
--
--   Formalized: `ConLecheBridge.OmegaInaccessibles : Prop := ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible` — using Mathlib's `Cardinal.IsInaccessible` (unchanged between the Mathlib versions of the two repositories, as the source notes) and `StrictMono`.
--
--   This is the hypothesis from which Carneiro derives the consistency of Lean's type theory: his consistency theorem reads `theorem consistency (_ : OmegaInaccessibles.{u}) {env : VEnv} (_ : env.WF) (U : Nat) : ¬ ∃ e, env.HasType U [] e Term.false`. In the mission, this definition is the *hypothesis side* of the goal theorem: the bridge consumes an `OmegaInaccessibles` witness and produces a model of ConLeche's `SetTheory` on Mathlib's `ZFSet.{u}`, with universe chain $V_{\kappa\,n}$ for the sequence $\kappa$.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L51-L64

import Mathlib

/-!
# Carneiro's hypothesis: ω many inaccessible cardinals

Verbatim transcription of the `OmegaInaccessibles` definition from
`ConLecheBridge/Carneiro.lean` (leanprover/con-leche, commit
`4d3983423b57b7aa127118e1677517e5b40b959e`), itself copied verbatim from
Mario Carneiro's lean4lean-model (`Lean4LeanModel/Consistency.lean`,
<https://github.com/digama0/lean4lean-model>).

> There are ω inaccessible cardinals: a strictly increasing ℕ-indexed
> sequence of them, one to interpret each Lean universe
> `Sort 0, Sort 1, ...`.

Under this hypothesis Carneiro's consistency theorem holds: the type theory
of Lean is consistent.  This is the hypothesis the mission's goal theorem
converts into a model of ConLeche's `SetTheory`.
-/

namespace ConLecheBridge

universe u

/-- **Carneiro's hypothesis**, transcribed verbatim from
`Lean4LeanModel/Consistency.lean` (lean4lean-model): there are ω
inaccessible cardinals — a strictly increasing ℕ-indexed sequence of them,
one to interpret each Lean universe. -/
def OmegaInaccessibles : Prop :=
  ∃ κ : ℕ → Cardinal.{u}, StrictMono κ ∧ ∀ n, (κ n).IsInaccessible

end ConLecheBridge


