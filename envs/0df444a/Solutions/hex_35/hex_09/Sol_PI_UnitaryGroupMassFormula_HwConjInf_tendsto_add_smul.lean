-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.tendsto_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T21:49:30.626153+00:00
-- url     : https://prove2.me/submissions/90522a65-1f7a-4b52-a8a0-71b976493baf

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

open Matrix
open Filter
open Topology

set_option autoImplicit false

theorem solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun x : ℂ => g + x • (1 : Matrix (Fin n) (Fin n) ℂ)) (𝓝[≠] 0) (𝓝 g) := by
  have hcont : Continuous (fun x : ℂ => g + x • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    exact (continuous_const : Continuous (fun _ : ℂ => g)).add
      ((continuous_id : Continuous (fun x : ℂ => x)).smul
        (continuous_const : Continuous (fun _ : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ))))
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa using hcont.tendsto (0 : ℂ)
