-- Prove2me | Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
-- name    : DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:13:16.776409+00:00
-- url     : https://prove2.me/theorems/2cc7e67b-fdc9-5440-a650-95733338adf0
-- title:
--   Cutoff Admissibility
-- statement:
--   Definitions and structural lemmas for Cutoff Admissibility, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
def positivePartSub {α : Type*} (u : α → ℝ) (k : ℝ) : α → ℝ :=
  fun x => max (u x - k) 0
section CutoffAdmissibility
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
def deGiorgiCutoffTestGeneral
    (η u : E → ℝ) (k : ℝ) : E → ℝ :=
  fun x => η x * (η x * positivePartSub u k x)
noncomputable def positivePartSub_memW1pWitness
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {u : E → ℝ}
    (hw : MemW1pWitness 2 u Ω) (k : ℝ)
    (happroxShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto (fun n => eLpNorm (fun x => ψ n x - (u x - k)) 2 (volume.restrict Ω))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto (fun n => eLpNorm (fun x =>
            (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            2 (volume.restrict Ω))
          atTop (nhds 0))) :
    MemW1pWitness 2 (positivePartSub u k) Ω := by
  let hwShift : MemW1pWitness 2 (fun x => u x - k) Ω := hw.sub_const hΩ k
  exact hwShift.posPart hΩ happroxShift
noncomputable def positivePartSub_memW1pWitness_on_ball
    {u : E → ℝ} {x₀ : E} {s : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (k : ℝ)
    (happroxBallShift :
      ∃ ψ : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, HasCompactSupport (ψ n)) ∧
        Tendsto
          (fun n =>
            eLpNorm (fun x => ψ n x - (u x - k)) 2
              (volume.restrict (Metric.ball x₀ s)))
          atTop (nhds 0) ∧
        (∀ i : Fin d,
          Tendsto
            (fun n =>
              eLpNorm
                (fun x =>
                  (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
                2 (volume.restrict (Metric.ball x₀ s)))
            atTop (nhds 0))) :
    MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s) := by
  have hΩ : IsOpen (Metric.ball x₀ s) := isOpen_ball
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  exact positivePartSub_memW1pWitness hΩ hw k happroxBallShift
end CutoffAdmissibility
end DeGiorgi


