-- Prove2me | solution 1 for BookProof.NsScalarFourier.nsScalarFourier_fibreFourier
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T08:20:09.497982+00:00
-- url     : https://prove2.me/submissions/a402dfad-7eaa-4031-a753-43108c1250b8

-- Generated from ChapterNsScalarFourier.lean — solution of BookProof.NsScalarFourier.nsScalarFourier_fibreFourier
import Mathlib
import Definitions.hex_ee.hex_ae.Def_ChapterNsScalarFourier
import Theorems.hex_91.hex_39.Thm_BookProof_NsScalarFourier_nsScalarFourier_scalarFibreOp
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
theorem solution
    (g : Lp ℂ 2 ((volume : Measure V).prod (volume : Measure W))) :
    nsScalarFourier V W (scalarFibreOp V (fibreFourierCLM W) g)
      = scalarFibreOp V (fibreFourierCLM W) (nsScalarFourier V W g) := nsScalarFourier_scalarFibreOp _ g
