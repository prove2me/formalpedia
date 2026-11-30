-- Prove2me | solution 1 for GlobalTheory.CoverDS.UnitEquiv.symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:26:22.561828+00:00
-- url     : https://prove2.me/submissions/f95ae0d4-9630-4e15-827c-f5398dd10ade

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.L2.Theta Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoverDS
open GlobalTheory.Published
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.CoverDS
namespace UnitEquiv
theorem _root_.solution {R R' : DSRep T} (h : UnitEquiv R R') : UnitEquiv R' R := by
  obtain ⟨U, hU⟩ := h
  exact ⟨U.symm, fun g x => U.injective (by rw [hU, U.apply_symm_apply, U.apply_symm_apply])⟩
end UnitEquiv
end GlobalTheory.CoverDS
