-- Prove2me | solution 2 for QEC.Coding.FiberBundle.RandomBase.independentProduct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:17.318888+00:00
-- url     : https://prove2.me/submissions/f12ed8fa-e699-4004-a6bb-963f8e903390

import Definitions.hex_9d.hex_63.Def_QEC_Coding_FiberBundle_Core
import Definitions.hex_e0.hex_c2.Def_QEC_Coding_CSS_ParityChecks
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_85.hex_1d.Def_QEC_Coding_FiberBundle_RandomBase
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.RandomBase
open scoped BigOperators
open MeasureTheory
universe u
theorem solution
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type u} [∀ i, Fintype (κ i)]
    (p : ∀ i, PMF (κ i)) (x : ∀ i, κ i) :
    independentProduct p x = ∏ i, p i (x i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold independentProduct; first | rfl | simp_all | ring | omega | grind | aesop)
