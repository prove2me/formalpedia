-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEEnergy_proof_2beeb7265b6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:34.822241+00:00
-- url     : https://prove2.me/submissions/21d6041b-5a11-4c5c-bd4c-e9b2f53a0a7a

import Mathlib
import Definitions.hex_09.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEEnergy
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_41.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEEnergy
import Theorems.hex_e8.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_lemmaEEnergy_step_e10b89ec391b
import Theorems.hex_0e.hex_14.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_da.hex_6f.Thm_ReciprocityTheory_AnForm_M_st_mInt_congr_phi
import Theorems.hex_59.hex_6e.Thm_ReciprocityTheory_AnForm_M_st_smooth_const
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace LemmaEEnergy
theorem _root_.solution : LemmaEEnergy.Statement := by
  intro D X _ _ _ A Om v w hv hpsh hb hw hwp
  cases D with
  | zero =>
    have e : (fun i : Fin 0 => potForm Om.pot (v i)) = fun _ => Om.pot := funext fun i => i.elim0
    simp [e]
  | succ n =>
    let u : ℕ → Fin (n + 1) → X → ℝ := fun k i => if (i : ℕ) < k then v i else 0
    have hu : ∀ k i, A.Smooth (u k i) := fun k i => by
      dsimp only [u]; split_ifs
      exacts [hv i, st_smooth_const A 0]
    have hup : ∀ k i, IsPsh A (potForm Om.pot (u k i)) := fun k i => by
      dsimp only [u]; split_ifs
      exacts [hpsh i, isPsh_add_const Om.isPsh 0]
    have key : ∀ k ≤ n + 1, mInt A (fun i => potForm Om.pot (u k i)) (fun x => -w x) ≤
        mInt A (fun i => potForm Om.pot (u 0 i)) (fun x => -w x) + k * Om.vol := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hupd : Function.update (u (k + 1)) ⟨k, hk⟩ 0 = u k := by
          funext i
          by_cases h : i = ⟨k, hk⟩
          · subst h; simp [u]
          · rw [Function.update_of_ne h]
            have hik : (i : ℕ) ≠ k := fun e => h (Fin.ext e)
            by_cases hlt : (i : ℕ) < k
            · simp [u, hlt, Nat.lt_succ_of_lt hlt]
            · have : ¬ (i : ℕ) < k + 1 := by omega
              simp [u, hlt, this]
        have step := lemmaEEnergy_step A Om (u (k + 1)) w (hu _) (hup _) ⟨k, hk⟩
          (fun x => by simpa [u] using hb ⟨k, hk⟩ x) hw hwp
        rw [hupd] at step
        have := ih (by omega)
        push_cast
        linarith
    have h1 := key (n + 1) le_rfl
    have e1 : (fun i => potForm Om.pot (u (n + 1) i)) = fun i => potForm Om.pot (v i) :=
      funext fun i => by simp [u, i.isLt]
    have e0 : mInt A (fun i => potForm Om.pot (u 0 i)) (fun x => -w x) =
        mInt A (fun _ => Om.pot) (fun x => -w x) := by
      apply st_mInt_congr_phi
      intro i
      funext x y
      simp [u, potForm, locPot_add_φ, LocPot.ofFun]
    rw [e1, e0] at h1
    simpa using h1
end LemmaEEnergy
end GroundTheory.Heights₂.Heights.AnalyticLimit
