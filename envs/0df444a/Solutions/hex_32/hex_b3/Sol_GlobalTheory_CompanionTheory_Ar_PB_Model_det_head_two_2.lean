-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.PB.Model.det_head_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:39.951166+00:00
-- url     : https://prove2.me/submissions/7f4edcba-5bda-40f4-887e-ac9cd99e1636

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
theorem solution (hd : Fin 2 → ℝ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (gramHead hd 2 g).det = (gramOf hd g).det := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
