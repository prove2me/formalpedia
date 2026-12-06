-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.sz_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:55.813332+00:00
-- url     : https://prove2.me/submissions/bbef8211-16be-491c-9978-e1e3bb7af66b

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_32.hex_06.Thm_PositivityTheory_ThKEst_LatticeQuotientCompactness_continuous_piInf
import Theorems.hex_e8.hex_05.Thm_PositivityTheory_ThKEst_W_fi_mul
import Theorems.hex_2f.hex_5b.Thm_PositivityTheory_ThKEst_W_lin_cont
import Theorems.hex_89.hex_27.Thm_PositivityTheory_ThKEst_W_piInf_fi
import Theorems.hex_53.hex_15.Thm_PositivityTheory_ThKEst_W_re_mul_fi
import Theorems.hex_0b.hex_04.Thm_PositivityTheory_ThKEst_W_spl_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK NumberField.mixedEmbedding
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct ENNReal NNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {n d : ℕ}
theorem solution (τ : ∀ w : InfinitePlace F, EmbOver E w) (m : ((κ → AF F) × (κ → AF F)) →ₗ[AF F] Ten F E n d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y, 1 + sz τ (m (spl F κ x, spl F κ y)) ≤ K * (1 + ‖x.1‖ + ‖y.1‖) := by
  let L : InfinitePlace F → Fin n → Fin d → ((κ → mixedSpace F) × (κ → mixedSpace F)) →+ ℂ := fun w i j =>
    { toFun := fun p => piInf (τ w) (m (spl F κ (p.1, 0), spl F κ (p.2, 0)) i j)
      map_zero' := by
        rw [show ((0 : (κ → mixedSpace F) × (κ → mixedSpace F)).1, (0 : κ → Af F)) = 0 from rfl]
        simp only [show ((0 : (κ → mixedSpace F) × (κ → mixedSpace F)).2, (0 : κ → Af F)) = 0 from rfl, map_zero,
          Prod.mk_zero_zero, Matrix.zero_apply]
      map_add' := fun p q => by
        have e : ∀ a b : κ → mixedSpace F, spl F κ (a + b, 0) = spl F κ (a, 0) + spl F κ (b, 0) := fun a b => by
          rw [← map_add, Prod.mk_add_mk, add_zero]
        rw [Prod.fst_add, Prod.snd_add, e, e, ← Prod.mk_add_mk, map_add, Matrix.add_apply, map_add] }
  have hL : ∀ w i j, Continuous (L w i j) := fun w i j =>
    (LatticeQuotientCompactness.continuous_piInf (τ w)).comp ((continuous_apply j).comp ((continuous_apply i).comp ((lin_cont m).comp
      ((spl_cont.comp (continuous_fst.prodMk continuous_const)).prodMk
        (spl_cont.comp (continuous_snd.prodMk continuous_const))))))
  let K := ∑ w, ∑ i, ∑ j, ‖(L w i j).toRealLinearMap (hL w i j)‖
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + K, by linarith, fun x y => ?_⟩
  have e : (spl F κ x, spl F κ y) = (spl F κ (x.1, 0), spl F κ (y.1, 0)) + fi F 1 • (spl F κ x, spl F κ y) := by
    have : ∀ x, spl F κ x = spl F κ (x.1, 0) + fi F 1 • spl F κ x := fun x => funext fun i => by
      show re F _ + fi F _ = re F _ + fi F 0 + fi F 1 * (re F _ + fi F _)
      rw [map_zero, add_zero, mul_add, mul_comm (fi F 1) (re F _), re_mul_fi, fi_mul, zero_add, one_mul]
    exact Prod.ext (this x) (this y)
  have h1 : sz τ (m (spl F κ x, spl F κ y)) ≤ K * (‖x.1‖ + ‖y.1‖) := by
    simp only [sz, K, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [e, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, map_add, piInf_fi, add_zero]
    refine (((L w i j).toRealLinearMap (hL w i j)).le_opNorm (x.1, y.1)).trans ?_
    gcongr
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  nlinarith [norm_nonneg x.1, norm_nonneg y.1]
