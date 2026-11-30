-- Prove2me | solution 1 for GlobalTheory.FockCompare.exists_real_chart_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:04:39.01513+00:00
-- url     : https://prove2.me/submissions/b107ff2d-75ef-4d27-9b6e-1c99420e5f4d

import Mathlib
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Theorems.hex_bf.hex_05.Thm_GlobalTheory_InfAdeleCM_ext_eq_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockCompare
open NumberField GlobalTheory.InfAdeleCM
open scoped TensorProduct
namespace GlobalTheory.FockCompare
theorem _root_.solution {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {I : Type}
    (σ : I → (F →+* ℂ)) (hb : Function.Bijective fun i => InfinitePlace.mk (σ i)) :
    ∃ ρ : (I → ℝ) →+ InfiniteAdeleRing F, Continuous ρ ∧ (∀ x i, ext (σ i) (ρ x) = (x i : ℂ)) ∧
      ∀ a : InfiniteAdeleRing F, (∀ i, ext (σ i) a = 0) → a = 0 := by
  let e : I ≃ InfinitePlace F := Equiv.ofBijective _ hb
  let r : ∀ v : InfinitePlace F, v.Completion ≃+* ℝ := fun v =>
    InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)
  have hr : ∀ v, Continuous (r v).symm := fun v =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal v)).symm.continuous
  refine ⟨{ toFun := fun x v => (r v).symm (x (e.symm v))
            map_zero' := funext fun v => map_zero (r v).symm
            map_add' := fun x y => funext fun v => map_add (r v).symm _ _ }, ?_, ?_, ?_⟩
  · exact continuous_pi fun v => (hr v).comp (continuous_apply _)
  · intro x i
    rw [ext_eq_ofReal]
    congr 1
    have h := (r (e i)).apply_symm_apply (x (e.symm (e i)))
    refine Eq.trans h ?_
    rw [e.symm_apply_apply]
  · intro a ha
    funext v
    obtain ⟨i, rfl⟩ := hb.2 v
    exact (InfinitePlace.Completion.extensionEmbedding _).injective ((ha i).trans (map_zero _).symm)
end GlobalTheory.FockCompare
