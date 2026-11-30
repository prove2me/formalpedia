-- Prove2me | solution 1 for BookProof.NsScalarFourier.fibreOp_fibMk
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T08:20:05.74525+00:00
-- url     : https://prove2.me/submissions/75d3c1ea-3593-4cc9-963c-a19f66b9433d

-- Generated from ChapterNsScalarFourier.lean — solution of BookProof.NsScalarFourier.fibreOp_fibMk
import Mathlib
import Definitions.hex_ee.hex_ae.Def_ChapterNsScalarFourier
import Theorems.hex_cd.hex_ac.Thm_BookProof_NsPartialFourier_fibreOp_apply
import Definitions.hex_97.hex_c0.Def_ChapterNsScalarVectorCurry
import Definitions.hex_85.hex_d2.Def_ChapterNsPartialFourier
open BookProof.NsScalarFourier



open MeasureTheory


open BookProof.NsPartialFourier BookProof.NsScalarVectorCurry

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable (V) in

set_option maxHeartbeats 1000000 in
theorem solution (T : Lp ℂ 2 (volume : Measure W) →L[ℂ] Lp ℂ 2 (volume : Measure W))
    (a : Lp ℂ 2 (volume : Measure V)) (c : Lp ℂ 2 (volume : Measure W)) :
    fibreOp V T (fibMk a c) = fibMk a (T c) := by

  refine Lp.ext ?_
  filter_upwards [T.coeFn_compLp (fibMk a c), coeFn_fibMk a c, coeFn_fibMk a (T c)]
    with x h1 h2 h3
  rw [fibreOp_apply, h1, h2, h3, map_smul]
