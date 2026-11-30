-- Prove2me | Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:24:53.804815+00:00
-- url     : https://prove2.me/theorems/ad7dffe4-9fc1-4246-8f77-1c2a713b895c
-- title:
--   Schwartz Integral Eq Of Derivs
-- statement:
--   Definitions and structural lemmas for Schwartz Integral Eq Of Derivs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivs.lean

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Theorems.hex_50.hex_72.Thm_GlobalTheory_SchwInt_iterEvalCLM_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SchwInt.iterEvalCLM_apply


set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory.SchwClm
abbrev WeightedTarget (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset (ℕ × ℕ)) :
    Type :=
  (i : s) → BoundedContinuousFunction V (ContinuousMultilinearMap ℝ (fun _ : Fin i.1.2 => V) ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
noncomputable def weightedDeriv (k n : ℕ) (f : SchwartzMap V ℂ) :
    BoundedContinuousFunction V (ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (‖x‖ ^ k : ℝ) • iteratedFDeriv ℝ n f x)
    ((continuous_norm.pow k).smul ((f.smooth n).continuous_iteratedFDeriv (le_refl _)))
    (SchwartzMap.seminorm ℂ k n f)
    (fun x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact f.le_seminorm ℂ k n x)
theorem weightedDeriv_apply (k n : ℕ) (f : SchwartzMap V ℂ) (x : V) :
    weightedDeriv k n f x = (‖x‖ ^ k : ℝ) • GlobalTheory.SchwInt.iterEvalCLM n x f := rfl
theorem norm_weightedDeriv_le (k n : ℕ) (f : SchwartzMap V ℂ) :
    ‖weightedDeriv k n f‖ ≤ SchwartzMap.seminorm ℂ k n f :=
  (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).2 fun x => by
    rw [weightedDeriv_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact f.le_seminorm ℂ k n x
noncomputable def toWeighted (s : Finset (ℕ × ℕ)) : SchwartzMap V ℂ →L[ℂ] WeightedTarget V s :=
  SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (fun f i => weightedDeriv i.1.1 i.1.2 f)
    (fun f g => by
      funext i
      ext1 x
      simp only [weightedDeriv_apply, map_add, smul_add, Pi.add_apply,
        BoundedContinuousFunction.coe_add])
    (fun a f => by
      funext i
      ext1 x
      simp only [weightedDeriv_apply, map_smul, RingHom.id_apply, Pi.smul_apply,
        BoundedContinuousFunction.coe_smul]
      exact smul_comm _ _ _)
    ⟨s, 1, zero_le_one, fun f => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).2 fun i => ?_
      refine (norm_weightedDeriv_le _ _ f).trans ?_
      have := Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ V ℂ) (x := f) i.2
      exact this⟩
end GlobalTheory.SchwClm
namespace GlobalTheory.SchwClm
end GlobalTheory.SchwClm


