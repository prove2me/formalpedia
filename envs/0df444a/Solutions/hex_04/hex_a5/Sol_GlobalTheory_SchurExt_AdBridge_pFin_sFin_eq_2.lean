-- Prove2me | solution 2 for GlobalTheory.SchurExt.AdBridge.pFin_sFin_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:39:15.464506+00:00
-- url     : https://prove2.me/submissions/f5f803b8-0dee-4136-b726-9dee143fd766

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.AdBridge
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]
theorem solution (b : Af E) : pFin E (sFin E b) = b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
