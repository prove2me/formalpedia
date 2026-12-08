-- Prove2me | solution 3 for BookProof.NsScalarFourier.scalarFibreOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:13:03.386295+00:00
-- url     : https://prove2.me/submissions/2ef3c422-1259-4c2a-9f97-4290a45b1abf

-- Generated from ChapterNsScalarFourier.lean — theorem BookProof.NsScalarFourier.scalarFibreOp_apply
import Definitions.hex_97.hex_c0.Def_ChapterNsScalarVectorCurry
import Mathlib
import Definitions.hex_ee.hex_ae.Def_ChapterNsScalarFourier
import Definitions.hex_85.hex_d2.Def_ChapterNsPartialFourier
open BookProof.NsPartialFourier
open BookProof.NsScalarFourier


open MeasureTheory


open BookProof.NsPartialFourier BookProof.NsScalarVectorCurry

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
theorem solution (T : Lp ℂ 2 (volume : Measure W) →L[ℂ] Lp ℂ 2 (volume : Measure W))
    (g : Lp ℂ 2 ((volume : Measure V).prod (volume : Measure W))) :
    scalarFibreOp V T g = curryLI (fibreOp V T (curryLI.symm g)) := by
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
  | (try unfold scalarFibreOp; try unfold curryLI; try unfold fibreOp; first | rfl | simp_all | ring | omega | grind | aesop)
