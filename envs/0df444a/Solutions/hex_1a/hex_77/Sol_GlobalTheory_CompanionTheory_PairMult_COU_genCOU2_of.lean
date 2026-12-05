-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.COU.genCOU2_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:50.321055+00:00
-- url     : https://prove2.me/submissions/81c47b9c-d416-4ce0-8446-90085ae8c1f2

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Definitions.hex_49.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreAnnApply
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
import Theorems.hex_5d.hex_08.Thm_GlobalTheory_CompanionTheory_PairMult_COU_shift_step
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_CompanionTheory_PairMult_COU_shift_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem solution (hR : LeviRel) : GenCOU2 := by
  intro n lev S a b hlev hS hA V _ _ E1 E2 hE j
  have key : ∀ j, ShiftAt n lev a b S j := by
    intro j
    induction j with
    | zero => exact shift_zero hA
    | succ j ih => exact shift_step hR hlev hS hA ih
  exact key j V E1 E2 hE
