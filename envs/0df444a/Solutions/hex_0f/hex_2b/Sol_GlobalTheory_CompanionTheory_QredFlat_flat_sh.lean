-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.flat_sh
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:56:57.394747+00:00
-- url     : https://prove2.me/submissions/caf93b3a-2898-4406-9618-b6996d0563dd

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp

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
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
theorem solution {L : Cx.{1} W} {l m : ℕ} (hL : FlatL l m L) (n : ℕ) :
    (∀ y : Sh L n, ((l : W) ^ m) • y = 0) ∧
      ∀ a b, a + b = m → ∀ y : Sh L n, ((l : W) ^ b) • y = 0 → ∃ t : Sh L n, ((l : W) ^ a) • t = y := by
  cases n with
  | zero => exact ⟨fun _ => rfl, fun _ _ _ y _ => ⟨0, rfl⟩⟩
  | succ n => exact ⟨(hL n).1, fun a b h y hy => mem_lp.1 ((hL n).2 a b h y hy)⟩
