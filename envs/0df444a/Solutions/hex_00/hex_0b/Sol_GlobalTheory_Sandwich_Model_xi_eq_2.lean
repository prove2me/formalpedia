-- Prove2me | solution 2 for GlobalTheory.Sandwich.Model.xi_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:32:44.006686+00:00
-- url     : https://prove2.me/submissions/6f178a05-3eec-4491-952d-a1c3b74f4861

import Mathlib
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMixedTsub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.Sandwich.Model
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
theorem solution (ε : PreTilt O p) : xi ε = ReciprocityTheory.PGsh.Ainf.xi p O ε := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
