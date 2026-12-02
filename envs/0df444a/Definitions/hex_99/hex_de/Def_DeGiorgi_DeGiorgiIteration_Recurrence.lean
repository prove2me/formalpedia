-- Prove2me | Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
-- name    : DeGiorgi_DeGiorgiIteration_Recurrence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:15:00.38957+00:00
-- url     : https://prove2.me/theorems/99de5b74-0a03-5900-b312-25942c0d3f25
-- title:
--   Recurrence
-- statement:
--   Definitions and structural lemmas for Recurrence, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
def deGiorgiTail (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)
def deGiorgiRadius (n : ℕ) : ℝ :=
  (1 + deGiorgiTail n) / 2
def deGiorgiLevel (lamStar : ℝ) (n : ℕ) : ℝ :=
  lamStar * (1 - deGiorgiTail n)
def deGiorgiRecurrenceBase (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 + 4 / (d : ℝ))
def deGiorgiRecurrenceCoeff (d : ℕ) (K lamStar : ℝ) : ℝ :=
  K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) * lamStar ^ (-(4 / (d : ℝ)))
end DeGiorgi


