-- Prove2me | Definitions.hex_1d.hex_cd.Def_MUT_AssociativeMemory
-- name    : MUT_AssociativeMemory
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:06:08.474959+00:00
-- url     : https://prove2.me/theorems/1dcda72a-2172-5b9d-9f72-43c2e3398415
-- title:
--   Asynchronous binary neural dynamics with explicit tie handling
-- statement:
--   States are Boolean spins interpreted as ±1. Each step updates only the scheduled neuron to the sign of its weighted input minus threshold; exactly zero input leaves it unchanged. Energy includes symmetric pair interactions and the threshold term.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def memorySpin (b : Bool) : ℝ := if b then 1 else -1
def memoryField {n : ℕ} (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  (∑ j, W i j * memorySpin (x j)) - theta i
def memoryEnergy {n : ℕ} (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (x : Fin n → Bool) : ℝ :=
  -(∑ i, ∑ j, W i j * memorySpin (x i) * memorySpin (x j))/2 +
    ∑ i, theta i * memorySpin (x i)
def memoryUpdate {n : ℕ} (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (if 0 < memoryField W theta x i then true
    else if memoryField W theta x i < 0 then false else x i)
def memoryRun {n : ℕ} (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (schedule : ℕ → Fin n) (x0 : Fin n → Bool) : ℕ → (Fin n → Bool)
  | 0 => x0
  | t+1 => memoryUpdate W theta (schedule t) (memoryRun W theta schedule x0 t)
end MindUploadingTheory


