-- Prove2me | solution 2 for GlobalTheory.RamStepZero.comm_of_sub_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:20:08.782551+00:00
-- url     : https://prove2.me/submissions/431dc993-878d-46c1-8c7e-0e2c2c36f545

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_35.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonStepZeroScalarFormsEqPosMulInnerStatement
import Definitions.hex_9c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsStepZeroScaleNorms
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RamStepZero
theorem _root_.solution {R : Type*} [Ring R] (M N : R) (h1 : (M - 1) * (N - 1) = 0) (h2 : (N - 1) * (M - 1) = 0) :
    M * N = N * M := by
  have e : M * N - N * M = (M - 1) * (N - 1) - (N - 1) * (M - 1) := by noncomm_ring
  rw [h1, h2, sub_zero] at e
  exact sub_eq_zero.1 e
