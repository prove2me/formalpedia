-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.tScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:59:43.924255+00:00
-- url     : https://prove2.me/submissions/7b00c585-0f86-4b72-b59a-01b3ded2b781

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
import Theorems.hex_db.hex_e4.Thm_PositivityTheory_KB_CentralizerFixed_mat_actL_scalar
import Theorems.hex_94.hex_62.Thm_PositivityTheory_KB_CentralizerFixed_actL_eq_of_scalar
import Theorems.hex_97.hex_6f.Thm_PositivityTheory_KB_CentralizerFixed_scal_coe
import Theorems.hex_9a.hex_62.Thm_PositivityTheory_KB_CentralizerFixed_sc_coe
import Theorems.hex_85.hex_68.Thm_PositivityTheory_KB_CentralizerFixed_emb_scalar_coe
import Theorems.hex_85.hex_0f.Thm_PositivityTheory_KB_CentralizerFixed_exp_ne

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution : TScal := by
  unfold TScal
  intro L _ _ N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t t'
    funext w
    apply Units.ext
    simp only [Pi.mul_apply, Units.val_mul, sc_coe, Pi.add_apply, Real.exp_add, Complex.ofReal_mul,
      map_mul]
  · intro t x
    funext w
    apply Units.ext
    simp only [Pi.mul_apply, Units.val_mul, sc_coe]
    exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
  · intro u
    have hx : ((u : 𝓞 L) : L) ≠ 0 := by simp
    refine actL_eq_of_scalar _ _ (fun w => w.embedding ((u : 𝓞 L) : L))
      (fun w => ((Real.exp (lg u w) : ℝ) : ℂ)) (fun w => (map_ne_zero _).2 hx) (fun w => exp_ne _)
      (emb_scalar_coe u) (fun w => sc_coe _ w) (fun w => ?_)
    rw [InfinitePlace.norm_embedding_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), lg, Real.exp_log (w.pos_iff.2 hx)]
  · intro s
    refine actL_eq_of_scalar _ _ (fun w => (s w : ℂ)) (fun w => ((Real.exp (Real.log ‖(s w : ℂ)‖) : ℝ) : ℂ))
      (fun w => (s w).ne_zero) (fun w => exp_ne _) (scal_coe s) (fun w => sc_coe _ w) (fun w => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_log (norm_pos_iff.2 (s w).ne_zero)]
  · have key : ∀ (t : InfinitePlace L → ℝ) (h : HS L N) w i j,
        ((actL (sc t) h : HS L N) : InfinitePlace L → Fin N → Fin N → ℂ) w i j =
          (((‖((Real.exp (t w) : ℝ) : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
            (h : InfinitePlace L → Fin N → Fin N → ℂ) w i j := by
      intro t h w i j
      exact congrFun (congrFun (mat_actL_scalar (sc t) (fun w => ((Real.exp (t w) : ℝ) : ℂ))
        (fun w => exp_ne _) (fun w => sc_coe t w) h w) i) j
    rw [continuous_clm_apply]
    intro h
    apply continuous_induced_rng.2
    refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Function.comp_apply, key]
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    refine Continuous.inv₀ (by fun_prop) fun t => pow_ne_zero _ (norm_ne_zero_iff.2 (exp_ne _))
end PositivityTheory.KB.CentralizerFixed
