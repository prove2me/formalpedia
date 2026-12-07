-- Prove2me | solution 2 for GlobalTheory.SplitLift.conjAL_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:08:32.510482+00:00
-- url     : https://prove2.me/submissions/4be99744-1959-429c-b0e8-f93c57272d03

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
theorem solution (x : L) (a : AFplus L) :
    conjAL L (x ⊗ₜ[L⁺] a) = IsCMField.complexConj L x ⊗ₜ[L⁺] a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
