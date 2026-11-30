-- Prove2me | solution 1 for GlobalTheory.LatOrbGL.entries_of_matLat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T18:37:35.316531+00:00
-- url     : https://prove2.me/submissions/ae9f93de-6635-4c63-97bc-4edfdc2eaa59

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMatLat
import Definitions.hex_b6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGLintIffMatrixImageStandardLatticeEq
import Theorems.hex_38.hex_1f.Thm_GlobalTheory_LatOrbGL_mem_range_iff
import Theorems.hex_e6.hex_fd.Thm_GlobalTheory_LatOrb_mem_matLat
import Theorems.hex_20.hex_52.Thm_GlobalTheory_LatOrb_mem_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix GlobalTheory.LatOrb
open GlobalTheory GlobalTheory.LatOrbGL
variable {K : Type} [Field K] (V : ValuationSubring K)
namespace GlobalTheory.LatOrbGL
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) K)
    (hg : matLat V g (stdLat V n) ≤ stdLat V n) (i j : Fin n) : g i j ∈ V := by
  have hs : (Pi.single j (1 : K) : Fin n → K) ∈ stdLat V n := by
    rw [mem_stdLat]
    intro l
    rw [mem_range_iff]
    by_cases h : l = j
    · subst h; simp [V.one_mem]
    · simp [Pi.single_apply, h, V.zero_mem]
  have hm : g *ᵥ (Pi.single j (1 : K)) ∈ stdLat V n := hg ((mem_matLat _ _ _).2 ⟨_, hs, rfl⟩)
  rw [mem_stdLat] at hm
  have := (mem_range_iff V _).1 (hm i)
  simpa [Matrix.mulVec_single] using this
end GlobalTheory.LatOrbGL
