-- Prove2me | solution 1 for PositivityTheory.ThKF0.exists_frOK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:36:37.33221+00:00
-- url     : https://prove2.me/submissions/7b6408ab-3e27-42b9-9a92-7c0c432df49e

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_9e.hex_9f.Thm_P2M_PositivityTheory_ThKF0_incM_one__40d79229af75
import Theorems.hex_f6.hex_b9.Thm_PositivityTheory_Mix_Adapt_conj_conj
import Theorems.hex_fb.hex_d9.Thm_PositivityTheory_Mix_Adapt_exists_frame_inv
import Theorems.hex_26.hex_61.Thm_PositivityTheory_Mix_Adapt_frame_gram
import Theorems.hex_0d.hex_5b.Thm_PositivityTheory_Mix_Adapt_incM_mask
import Theorems.hex_db.hex_dd.Thm_PositivityTheory_Mix_Adapt_incM_mul
import Theorems.hex_b3.hex_39.Thm_PositivityTheory_Mix_Adapt_mask_mem
import Theorems.hex_b7.hex_78.Thm_PositivityTheory_ThKF0_gram_herm
import Theorems.hex_66.hex_de.Thm_PositivityTheory_ThKF0_inc_herm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
theorem solution (hB : B.IsGood σ) {m m₁ i₀ i₁ : ℕ} {Y : Spc F E m} {Y₁ : Spc F E m₁} {H : Plane E m m₁}
    (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) (hL : Y.L.IsLattice E) {η : ℤ} (hη : η * η = 1)
    (hJ : ∀ i j, σ (Y.J j i) = η * Y.J i j) : ∃ Q, FrOK σ Y Y₁ H η Q := by
  obtain ⟨Q, hPQ, hQP, hQ⟩ := exists_frame_inv hH hL
  have hA : incM F Q * incM F (frame H) = 1 := by rw [← incM_mul, hQP, incM_one']
  refine ⟨Q, by rw [← incM_mul, hPQ, incM_one'], ?_, inc_herm hJ, inc_herm fun i j => ?_, ?_, ?_, ?_,
    fun u hu => (hQ u hu).1, fun c s t => ⟨_, mask_mem hH hQ c s t, ?_⟩⟩
  · have h := congrArg (incM F) (frame_gram hB hH (η := η) (by exact_mod_cast congrArg (Int.cast : ℤ → E) hη) hJ)
    rw [incM_mul, incM_mul] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · ext (i | i) (j | j)
      · rfl
      · simp [incM]
      · simp [incM]
      · fin_cases i <;> fin_cases j <;> simp [incM]
  · rw [← hH.gram]
    exact gram_herm σ (conj_conj hB) hJ _ _ _
  · funext i
    have := congrFun (congrFun hA i) (.inr 0)
    rw [Matrix.one_apply, ← Pi.single_apply (Sum.inr 0) (1 : AE F E) i] at this
    exact this
  · funext i
    have := congrFun (congrFun hA i) (.inr 1)
    rw [Matrix.one_apply, ← Pi.single_apply (Sum.inr 1) (1 : AE F E) i] at this
    exact this
  · ext i j
    refine (congrFun (congrFun hA i) (.inl j)).trans ?_
    rcases i with i | i <;> simp [Matrix.one_apply]
  · rw [incM_mul, incM_mul, incM_mask, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul]
