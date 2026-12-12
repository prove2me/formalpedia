-- Prove2me | Definitions.hex_33.hex_c4.Def_MUT_SwitchedDynamics
-- name    : MUT_SwitchedDynamics
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:14:00.782731+00:00
-- url     : https://prove2.me/theorems/33c426bf-140c-5577-9101-0a5360e4cf2c
-- title:
--   Finite switched dynamics and squared Euclidean size
-- statement:
--   A mode schedule selects one state map at every discrete step. The run includes the initial state at zero; squaredSize is the sum of squared coordinates.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicit mathematical extension dated 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . Exact assumptions and limits are reproduced in the mission.

import Definitions.hex_c3.hex_d5.Def_MUT_QuadraticCovariance
import Mathlib.Logic.Function.Iterate
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def squaredSize {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2
def switchedRun {n : ℕ} {Mode : Type}
    (A : Mode → (Fin n → ℝ) → (Fin n → ℝ)) (schedule : ℕ → Mode)
    (x0 : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x0
  | t+1 => A (schedule t) (switchedRun A schedule x0 t)
end MindUploadingTheory


