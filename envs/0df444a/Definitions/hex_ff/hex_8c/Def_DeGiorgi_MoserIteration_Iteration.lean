-- Prove2me | Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
-- name    : DeGiorgi_MoserIteration_Iteration
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:52:54.837859+00:00
-- url     : https://prove2.me/theorems/ff8cc024-9875-5070-96e8-b9ff29113bcb
-- title:
--   Iteration
-- statement:
--   Definitions and structural lemmas for Iteration, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def C_weakHarnack0 (d : ℕ) [NeZero d] : ℝ :=
  if _hd : 2 < (d : ℝ) then
    C_Moser d * (moserChi d ^ 2) ^ (∑' n : ℕ, (n : ℝ) * moserDecayRatio d ^ n)
  else
    C_Moser d
noncomputable def c_crossover (d : ℕ) [NeZero d] : ℝ :=
  1 / (C_Moser d + 1)
noncomputable def C_crossover (d : ℕ) [NeZero d] : ℝ :=
  C_Moser d
noncomputable def moserIterIntegral
    {u : E → ℝ} (p₀ : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.ball (0 : E) (moserRadius n), |max (u x) 0| ^ moserExponentSeq d p₀ n ∂volume
noncomputable def moserIterNorm
    {u : E → ℝ} (p₀ : ℝ) (n : ℕ) : ℝ :=
  (moserIterIntegral (d := d) (u := u) p₀ n) ^ (1 / moserExponentSeq d p₀ n)
noncomputable def moserBaseIntegral
    {u : E → ℝ} (p₀ : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ p₀ ∂volume
noncomputable def moserStepConst
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) (p₀ : ℝ) : ℝ :=
  (32 : ℝ) * C_MoserAnchor d * A.1.Λ * (p₀ / (p₀ - 1)) ^ 2
noncomputable def moserIterMajorant
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} (p₀ : ℝ) (n : ℕ) : ℝ :=
  ((moserStepConst (d := d) A p₀) ^
        (Finset.sum (Finset.range n) (fun i => moserDecayRatio d ^ i)) *
      4 ^ (Finset.sum (Finset.range n) (fun i => (i : ℝ) * moserDecayRatio d ^ i)) *
      ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ p₀ ∂volume) ^
    (1 / p₀)
noncomputable def moserLinftyBoundPow
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} (p₀ : ℝ) : ℝ :=
  C_Moser d * A.1.Λ ^ ((d : ℝ) / 2) *
    (p₀ / (p₀ - 1)) ^ (d : ℝ) *
    ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ p₀ ∂volume
noncomputable def moserLinftyMajorant
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} (p₀ : ℝ) : ℝ :=
  (moserLinftyBoundPow (d := d) A (u := u) p₀) ^ (1 / p₀)
end DeGiorgi


