-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.eventually_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:34.835147+00:00
-- url     : https://prove2.me/submissions/551ff760-c2e7-4035-b876-97c7df95aa5c

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n D : Type} [Fintype n] [DecidableEq n] [Fintype D] [DecidableEq D]
omit [DecidableEq n]
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution {Φ : Matrix n D k → ℂ} (hΦ : Φ ∈ SB (Matrix n D k)) :
    ∀ᶠ u in 𝓝 (1 : GL D k), ∀ X, Φ (X * u.val) = Φ X := by
  have hK : IsCompact (tsupport Φ) := hΦ.2
  have hev : ∀ᶠ u in 𝓝 (1 : GL D k), ∀ X ∈ tsupport Φ, Φ (X * u.val) = Φ X := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have h1 : IsLocallyConstant fun z : GL D k × Matrix n D k => Φ (z.2 * z.1.val) :=
      hΦ.1.comp_continuous (continuous_snd.matrix_mul (Units.continuous_val.comp continuous_fst))
    have h2 : IsLocallyConstant fun z : GL D k × Matrix n D k => Φ z.2 := hΦ.1.comp_continuous continuous_snd
    filter_upwards [h1.eventually_eq (1, x), h2.eventually_eq (1, x)] with z e1 e2
    rw [e1, e2, Units.val_one, Matrix.mul_one]
  have hev' : ∀ᶠ u in 𝓝 (1 : GL D k), ∀ X ∈ tsupport Φ, Φ (X * (u⁻¹).val) = Φ X :=
    (continuous_inv.tendsto' (1 : GL D k) 1 inv_one).eventually hev
  filter_upwards [hev, hev'] with u h1 h2 X
  by_cases hx : X ∈ tsupport Φ
  · exact h1 X hx
  by_cases hxy : X * u.val ∈ tsupport Φ
  · have := h2 _ hxy
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    exact this.symm
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxy]
end PositivityTheory.ThK.SplitLoc
