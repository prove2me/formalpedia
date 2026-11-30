-- Prove2me | solution 1 for BookProof.ShiftedQuadratic.shiftedHPoly_eq_quadPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:41:09.898083+00:00
-- url     : https://prove2.me/submissions/9bfa3999-e8fd-4f4b-a660-c465392a4bfc

-- Generated from ChapterShiftedQuadraticEsa.lean — solution of BookProof.ShiftedQuadratic.shiftedHPoly_eq_quadPoly
import Mathlib
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Theorems.hex_4c.hex_b8.Thm_BookProof_ShiftedQuadratic_shiftedHPoly_apply
import Theorems.hex_5f.hex_75.Thm_BookProof_ShiftedQuadratic_shiftedHPoly_term
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.ShiftedQuadratic




open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.ShiftedHermiteCore
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (c b b' : Fin d → ℝ) (hc : ∀ i, c i ≠ 0)
    (p : MvPolynomial (Fin d) ℂ) :
    shiftedHPoly (shiftVec c b) (boostVec c b') c b b' p
      = quadPoly c p + ((shiftConst c b b' : ℝ) : ℂ) • p := by

  rw [shiftedHPoly_apply, Finset.sum_congr rfl fun i _ => shiftedHPoly_term c b b' i (hc i) p,
    Finset.sum_add_distrib]
  congr 1
  · rw [quadPoly, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  · rw [← Finset.sum_smul, shiftConst]
    congr 1
    push_cast
    ring
