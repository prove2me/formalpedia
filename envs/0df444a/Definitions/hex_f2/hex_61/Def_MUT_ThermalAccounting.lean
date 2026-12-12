-- Prove2me | Definitions.hex_f2.hex_61.Def_MUT_ThermalAccounting
-- name    : MUT_ThermalAccounting
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:33:08.430707+00:00
-- url     : https://prove2.me/theorems/f261c910-a19a-57b7-9afc-645fb1e02806
-- title:
--   Task loss, erased entropy, and a whole-memory heat ledger
-- statement:
--   Finite Shannon entropy in bits, deterministic pushforward probabilities, expected task loss, and a ledger for the complete logical memory. A ledger starts with an injective encoding of the input and ends with only an injective encoding of the chosen retained output; its stage inequalities are explicit thermodynamic premises.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized conditional specification dated 2026-12-02; the restrictions and additional assumptions are stated explicitly. Source problem B22.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def MUT_entropyBits {X : Type} [Fintype X] (p : X → ℝ) : ℝ :=
  -(∑ x, p x * Real.log (p x)) / Real.log 2
def MUT_pushLaw {X Y : Type} [Fintype X] [DecidableEq Y]
    (p : X → ℝ) (f : X → Y) (y : Y) : ℝ :=
  ∑ x, if f x = y then p x else 0
def MUT_erasedBits {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (f : X → Y) : ℝ :=
  MUT_entropyBits p - MUT_entropyBits (MUT_pushLaw p f)
def MUT_taskLoss {X Y : Type} [Fintype X]
    (p : X → ℝ) (loss : X → Y → ℝ) (f : X → Y) : ℝ :=
  ∑ x, p x * loss x (f x)
def MUT_thermalLedger {X Y M : Type} [Fintype X] [Fintype M]
    [DecidableEq M] (p : X → ℝ) (f : X → Y) (c : ℝ)
    (L : ℕ) (state : ℕ → X → M) (heat : ℕ → ℝ) : Prop :=
  Function.Injective (state 0) ∧
  (∃ out : Y → M, Function.Injective out ∧ ∀ x, state L x = out (f x)) ∧
  ∀ t < L, c * (MUT_entropyBits (MUT_pushLaw p (state t)) -
    MUT_entropyBits (MUT_pushLaw p (state (t + 1)))) ≤ heat t
end MindUploadingTheory


