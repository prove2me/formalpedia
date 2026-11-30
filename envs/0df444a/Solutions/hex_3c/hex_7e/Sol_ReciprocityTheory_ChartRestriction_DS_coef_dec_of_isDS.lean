-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coef_dec_of_isDS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:59:01.134418+00:00
-- url     : https://prove2.me/submissions/7871929a-635e-4559-b403-57359adb692b

import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_ba.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefDec
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_3d.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiExists
import Theorems.hex_01.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_anyF
import Theorems.hex_61.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isPsiFor
import Theorems.hex_f8.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_rq_UJ_mul
import Theorems.hex_7e.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_rq_exp_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ε : Fin n → Bool} {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution [CompleteSpace H] (hDS : Formalism.MainNotions.S.IsDS ε lam σ) (hlam : Formalism.QuantumDeterminants.IsHCParam lam)
    {h : ℝ} (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hq : 1 ≤ S7.q0 ε) (h8 : 8 * (n : ℝ) * S7.q0 ε < h)
    (hstd : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h) {w : H} (hw : Formalism.MainNotions.S.IsLowUnit ε lam σ w)
    (k : S7.KG ε) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inP ε X) :
    ‖⟪w, σ (S7.toMK k * NormedSpace.exp X) w⟫_ℂ‖ ≤
      Real.exp (-(h / 8) * min (S7.hs X) (Real.sqrt (S7.hs X) / Real.sqrt (2 * S7.q0 ε))) := by
  obtain ⟨T⟩ := HW.kType_exists ε lam hlam
  obtain ⟨Ψ, hP, hdec⟩ := exists_isPsiFor S7.psiExists T hlam hgap hq h8
  have hsg : StdGap ε lam := ⟨hlam.1, h, hgap, hstd⟩
  obtain ⟨j, hj, -, hrange, hadj⟩ := anyF hDS hsg hP
  obtain ⟨hw1, hwS⟩ := hw
  rw [← hrange] at hwS
  obtain ⟨v, rfl⟩ := hwS
  have hexp : NormedSpace.exp X ∈ UJset ε := by
    have := rq_exp_mem ε X hX.1 1
    rwa [Complex.ofReal_one, one_smul] at this
  have hg : S7.toMK k * NormedSpace.exp X ∈ UJset ε := rq_UJ_mul (ffa_toMK_mem k) hexp
  have hv1 : ‖v‖ = 1 := by rw [← hj v]; exact hw1
  have e : ⟪j v, σ (S7.toMK k * NormedSpace.exp X) (j v)⟫_ℂ =
      ⟪v, Ψ (S7.toMK k * NormedSpace.exp X) v⟫_ℂ := by
    rw [← hadj _ hg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  change ‖⟪j v, σ (S7.toMK k * NormedSpace.exp X) (j v)⟫_ℂ‖ ≤ _
  rw [e]
  calc ‖⟪v, Ψ (S7.toMK k * NormedSpace.exp X) v⟫_ℂ‖
      ≤ ‖v‖ * ‖Ψ (S7.toMK k * NormedSpace.exp X) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Ψ (S7.toMK k * NormedSpace.exp X)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖Ψ (S7.toMK k * NormedSpace.exp X)‖ := by rw [hv1]; ring
    _ ≤ _ := hdec k X hX
end ReciprocityTheory.ChartRestriction.DS
