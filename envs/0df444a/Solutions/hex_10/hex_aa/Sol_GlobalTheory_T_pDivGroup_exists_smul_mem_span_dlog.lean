-- Prove2me | solution 1 for GlobalTheory.T.pDivGroup_exists_smul_mem_span_dlog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:06:51.448523+00:00
-- url     : https://prove2.me/submissions/3928d7df-dca3-4c1e-a704-64587eb3016e

import Mathlib
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupExistsSmulMemSpanDlog
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_fb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupExistsSmulMemSpanDlogStatement
import Theorems.hex_04.hex_43.Thm_GlobalTheory_PDivLat_exists_smul_mem_span_dlog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ G : PDivGroup p O, HasDatum hε G → ∃ c : O, c ≠ 0 ∧ ∀ w : G.omega, c • w ∈ Submodule.span O (Set.range (dlog G)) := by
  first | exact @GlobalTheory.PDivLat.exists_smul_mem_span_dlog | exact GlobalTheory.PDivLat.exists_smul_mem_span_dlog | (intros; apply GlobalTheory.PDivLat.exists_smul_mem_span_dlog <;> assumption)
end _root_.GlobalTheory.T
