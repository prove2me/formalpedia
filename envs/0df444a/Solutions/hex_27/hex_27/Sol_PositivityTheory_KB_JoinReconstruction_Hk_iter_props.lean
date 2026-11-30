-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.Hk_iter_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:13.606612+00:00
-- url     : https://prove2.me/submissions/4c9b4964-de59-42c9-bdbc-9efa46e95353

import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn
import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
import Theorems.hex_22.hex_f7.Thm_PositivityTheory_KB_JoinReconstruction_Hk_finv_emb
import Theorems.hex_c1.hex_d7.Thm_PositivityTheory_KB_JoinReconstruction_Hk_finv_scal
import Theorems.hex_56.hex_22.Thm_PositivityTheory_KB_JoinReconstruction_Hk_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (q : GK L N) {ω : Form (HS L N) (k + 1)} (hG : Good ω)
    (hγ : ∀ γ, FInv ω (emb L N γ)) (hs : ∀ s, FInv ω (scal L N s)) (r : ℕ) :
    Good ((Hk q)^[r] ω) ∧ (∀ γ, FInv ((Hk q)^[r] ω) (emb L N γ)) ∧ ∀ s, FInv ((Hk q)^[r] ω) (scal L N s) := by
  induction r with
  | zero => exact ⟨hG, hγ, hs⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨Hk_good q ih.1, Hk_finv_emb q ih.2.1, Hk_finv_scal q ih.2.2⟩
end PositivityTheory.KB.JoinReconstruction
