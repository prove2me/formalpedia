-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocPull.fourCopiesHermitianForm_eq_sum_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:13.206739+00:00
-- url     : https://prove2.me/submissions/d3e33a38-d796-4ff1-b68e-b7452c436e02

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTransportIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
open scoped BigOperators ComplexConjugate
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.LocPull
open Formalism.L2.Th1.H (blk4 pow4 slice imgLat tens4 kernel4)
variable {n : Type} [Fintype n] [DecidableEq n]
theorem solution (h : Matrix n n ℂ) (x y : Fin 4 × n → ℂ) :
    matH (blk4 h) x y = ∑ a : Fin 4, matH h (slice a x) (slice a y) := by
  show (∑ w, ∑ w', x w * blk4 h w w' * conj (y w')) = ∑ a : Fin 4, ∑ i, ∑ j, x (a, i) * h i j * conj (y (a, j))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [blk4]
  · intro b _ hb
    simp [blk4, Ne.symm hb]
  · intro hh
    exact absurd (Finset.mem_univ _) hh
