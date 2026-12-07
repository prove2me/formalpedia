-- Prove2me | solution 2 for CrystallineSemistableComparison.redPow_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:28.686504+00:00
-- url     : https://prove2.me/submissions/885afbbb-6ec7-4d44-9ebb-20b21f26e54c

import Mathlib
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open CrystallineSemistableComparison
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
  {R : Type*} [CommRing R] [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) p]
  [PerfectRing (IsLocalRing.ResidueField R) p]
theorem solution (f : R →+* O) (n : ℕ) (y : R) :
    redPow (p := p) f n y = Ideal.Quotient.mk (span {(p : O)}) (f y ^ p ^ n) := by 
  rfl
