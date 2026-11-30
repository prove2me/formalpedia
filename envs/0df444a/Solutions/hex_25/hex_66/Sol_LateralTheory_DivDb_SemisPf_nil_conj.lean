-- Prove2me | solution 1 for LateralTheory.DivDb.SemisPf.nil_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:56.416323+00:00
-- url     : https://prove2.me/submissions/1e2e9ed0-930b-4b7a-87a8-856151abe567

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a3.hex_22.Def_Development_EtaleCohomology_DivisorCycles_SemisPf
import Theorems.hex_35.hex_79.Thm_LateralTheory_DivDb_SemisPf_conj_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SemisPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.SemisPf
theorem _root_.solution (P B Q : Mat C N) (h : Q * P = 1) (hB : IsNilpotent B) : IsNilpotent (P * B * Q) := by
  obtain ⟨k, hk⟩ := hB
  refine ⟨k + 1, ?_⟩
  rw [conj_pow P B Q h, pow_succ, hk]; simp
end LateralTheory.DivDb.SemisPf
