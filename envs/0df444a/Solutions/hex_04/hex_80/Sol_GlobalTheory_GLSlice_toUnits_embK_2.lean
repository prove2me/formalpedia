-- Prove2me | solution 2 for GlobalTheory.GLSlice.toUnits_embK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:33:19.95003+00:00
-- url     : https://prove2.me/submissions/e3af7934-4cf2-469c-9747-2f58f6366303

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ} (f : Fin b ↪ Fin a)
omit [NumberField E] [IsTotallyComplex E]
theorem solution (k : Kinf E b) : Unitary.toUnits (embK f k) = embGL f (Unitary.toUnits k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
