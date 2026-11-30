-- Prove2me | solution 1 for Auto.aux_shortLong_twistedAverageAtScale_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:02:40.333653+00:00
-- url     : https://prove2.me/submissions/15a935bb-2128-4dc6-a3ed-98ddd2c04496

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_71.hex_bd.Thm_Auto_aux_twistedAverageAtScale_hasDerivAt


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ContDiffOn ℝ 1
      (fun t ↦ twistedAverageAtScale t (fun u ↦ phi u) (fun i y ↦ f i y) x)
      (Set.Icc α β) := by
  let a : ℝ → ℝ := fun t ↦
    twistedAverageAtScale t (fun u ↦ phi u) (fun i y ↦ f i y) x
  let b : ℝ → ℝ := fun t ↦
    twistedAverageAtScale t (aux_tBump phi) (fun i y ↦ f i y) x
  let psi : SchwartzMap ℝ ℝ :=
    SchwartzMap.smulLeftCLM ℝ (fun u : ℝ ↦ u) phi
  let tau : SchwartzMap ℝ ℝ := SchwartzMap.derivCLM ℝ ℝ psi
  have htau : (tau : ℝ → ℝ) = aux_tBump phi := by
    funext u
    change SchwartzMap.derivCLM ℝ ℝ psi u = aux_tBump phi u
    simp only [SchwartzMap.derivCLM_apply, aux_tBump]
    congr 1
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [smul_eq_mul]
  have hdiff : DifferentiableOn ℝ a (Set.Icc α β) := by
    intro t ht
    exact (aux_twistedAverageAtScale_hasDerivAt phi f x t
      (lt_of_lt_of_le hα ht.1)).differentiableAt.differentiableWithinAt
  have hcontb : ContinuousOn b (Set.Icc α β) := by
    have hconttau : ContinuousOn
        (fun t ↦ twistedAverageAtScale t (fun u ↦ tau u) (fun i y ↦ f i y) x)
        (Set.Icc α β) := by
      intro t ht
      exact (aux_twistedAverageAtScale_hasDerivAt tau f x t
        (lt_of_lt_of_le hα ht.1)).continuousAt.continuousWithinAt
    refine hconttau.congr ?_
    intro t ht
    dsimp [b]
    rw [← htau]
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc α β) := by
    exact continuousOn_id.inv₀ (fun t ht ↦ ne_of_gt (lt_of_lt_of_le hα ht.1))
  have hcontg : ContinuousOn (fun t : ℝ ↦ -t⁻¹ * b t) (Set.Icc α β) := by
    change ContinuousOn ((fun t : ℝ ↦ -(t⁻¹)) * b) (Set.Icc α β)
    exact hinv.neg.mul hcontb
  rw [show (1 : WithTop ℕ∞) = 1 by rfl,
    contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hαβ)]
  refine ⟨hdiff, hcontg.congr ?_⟩
  intro t ht
  exact (aux_twistedAverageAtScale_hasDerivAt phi f x t
    (lt_of_lt_of_le hα ht.1)).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hαβ) t ht)
end Auto
