-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_MongeAmpereCompactChange_proof_873f907d7522
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:07:41.911164+00:00
-- url     : https://prove2.me/submissions/f375070a-43d8-4fc3-b538-e2aaaedad709

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_CompactSupportStokes
import Definitions.hex_2a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PMongeAmpereCompactChange
import Theorems.hex_42.hex_31.Thm_P2M_GroundTheory_Heights__Heights_FourB_MongeAmpereCompactChange_step_5b97dcda69e7
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open MeasureTheory Filter Topology Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights.FourB
namespace MongeAmpereCompactChange
theorem _root_.solution : MongeAmpereCompactChange.Statement := by
  intro e X _ _ A P v K hyp
  obtain ⟨hP, hv, hvc, hK, hvK⟩ := hyp
  classical
  unfold mInt
  split_ifs with h
  swap
  · rfl
  cases e with
  | zero =>
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n =>
    let Ψ : Finset (Fin (n + 1)) → Fin (n + 1) → LocPot X := fun S i =>
      if i ∈ S then P + LocPot.ofFun v else P
    have hΨ : ∀ S i, IsPotential A (Ψ S i) := by
      intro S i
      by_cases hi : i ∈ S
      · simp only [Ψ, if_pos hi]
        exact isPotentialAdd A _ _ hP (isPotential_ofFun A _ hv)
      · simp only [Ψ, if_neg hi]
        exact hP
    have key : ∀ S, integralWith A h.some (Ψ S) (K.indicator 1) =
        integralWith A h.some (Ψ ∅) (K.indicator 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a S ha ih =>
        have hupd : Ψ (insert a S) = Function.update (Ψ S) a (Ψ S a + LocPot.ofFun v) := by
          funext i
          by_cases hi : i = a
          · subst hi
            simp [Ψ, ha]
          · simp [Ψ, hi]
        rw [hupd, MongeAmpereCompactChange.step A h.some (Ψ S) (hΨ S) a v hv hvc hK hvK, ih]
    have := key Finset.univ
    simpa [Ψ] using this
end MongeAmpereCompactChange
end GroundTheory.Heights₂.Heights.FourB
