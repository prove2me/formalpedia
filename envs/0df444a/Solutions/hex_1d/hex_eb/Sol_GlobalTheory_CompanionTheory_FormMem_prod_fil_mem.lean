-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormMem.prod_fil_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:00:03.290152+00:00
-- url     : https://prove2.me/submissions/fa850442-6aab-4944-9efe-b45ea1abd46e

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_d2.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltration
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormMem
namespace GlobalTheory.CompanionTheory.FormMem
theorem _root_.solution {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
    (hF : IsFil Φ Fil) (T : C) : ∀ (n : ℕ) (f : Fin n → Φ.A.obj T), (∀ k, f k ∈ (Fil 1).S T) →
      ∏ k, f k ∈ (Fil (n : ℤ)).S T
  | 0, f, _ => by
    have h : (Fil ((0 : ℕ) : ℤ)).S T = ⊤ := hF.top _ (by simp) T
    rw [h]
    exact Submodule.mem_top
  | n + 1, f, h => by
    rw [Fin.prod_univ_succ]
    have h0 : f 0 ∈ (Fil ((1 : ℕ) : ℤ)).S T := by simpa using h 0
    have := hF.mul 1 n T h0 (solution hF T n (fun k => f k.succ) fun k => h k.succ)
    rwa [Nat.add_comm] at this
end GlobalTheory.CompanionTheory.FormMem
