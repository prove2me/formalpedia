-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.cpl_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:11:28.098339+00:00
-- url     : https://prove2.me/submissions/ddd9c488-49e9-40b5-ab9e-0a3da08513c5

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_8c.hex_87.Thm_GlobalTheory_CompanionTheory_LatCpl_Cpl_of_subsingleton
import Theorems.hex_79.hex_97.Thm_GlobalTheory_CompanionTheory_LatCpl_cpl_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l}
variable (f ξ l)
variable {f ξ l}
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) (d i : ℕ) (hd : i + d = m) : Cpl l (F f ξ l M i) := by
  induction d generalizing i with
  | zero =>
    have hm : i = m := by omega
    subst hm
    haveI : Subsingleton (F f ξ l M i) := ⟨fun a b => by
      have key : ∀ c : F f ξ l M i, c = 0 := fun c => by
        apply Subtype.ext
        apply ι_injective f ξ l M
        have := c.2
        rw [mem_F, h.nil, Ideal.span_singleton_eq_bot.2 rfl] at this
        simpa using this
      rw [key a, key b]⟩
    exact Cpl.of_subsingleton l _
  | succ d ih =>
    exact cpl_step M h (by omega) (ih (i + 1) (by omega))
end GlobalTheory.CompanionTheory.LatCpl
