-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneResProof.oneRes_of_oneLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:55:05.158151+00:00
-- url     : https://prove2.me/submissions/f5701039-2718-4feb-82a3-9ac9bba48d27

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneResOfOneLow
import Theorems.hex_00.hex_9b.Thm_GlobalTheory_CompanionTheory_OneResProof_ez
import Theorems.hex_72.hex_c7.Thm_GlobalTheory_CompanionTheory_OneResProof_hcol
import Theorems.hex_c8.hex_3b.Thm_GlobalTheory_CompanionTheory_OneResProof_hrow
import Theorems.hex_ac.hex_9d.Thm_GlobalTheory_CompanionTheory_OneResProof_hA
import Theorems.hex_a2.hex_ad.Thm_GlobalTheory_CompanionTheory_OneResProof_high

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneResProof
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneResProof
theorem _root_.solution : OneLow → OneRes := by
  intro hL R _ ι _ A a hD hO hres
  obtain ⟨hlow, hinj, hex⟩ := hL R ι A a hD hO
  have hZ : ∀ q, EZ (dcx A) q := ez (hrow A hD) a (hcol A a hO) (hA A a hres)
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hj with h | h
    · exact hlow j h
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      exact high A a hD hO hZ q hj
  · unfold PM.Ex Cx.ResUpTo
    refine ⟨fun x => (hex _).2 ⟨x, rfl⟩, fun x hx => ?_, fun y hy => ?_, hres.2.2.2⟩
    · rw [one_smul]
      exact hinj (hx.trans (map_zero _).symm)
    · obtain ⟨x, rfl⟩ := (hex y).1 hy
      exact ⟨x, (one_smul _ _).symm⟩
end GlobalTheory.CompanionTheory.OneResProof
