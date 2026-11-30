-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDsTor.torW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:29.161198+00:00
-- url     : https://prove2.me/submissions/08c39717-f3f3-424c-aaa2-974d38ad35f8

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_59.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OneParam
import Definitions.hex_1f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusWeightDecomposition
import Theorems.hex_f8.hex_46.Thm_GlobalTheory_CompanionTheory_RgDsTor_diagI_inK
import Theorems.hex_ae.hex_23.Thm_GlobalTheory_CompanionTheory_RgDsTor_tor_eq_exp
import Theorems.hex_a1.hex_fc.Thm_GlobalTheory_CompanionTheory_RgDsTor_exp_apply_of_eigen
import Theorems.hex_ae.hex_27.Thm_GlobalTheory_CompanionTheory_RgDsTor_dtau_diag_w
import Theorems.hex_ca.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_op_curve
import Theorems.hex_23.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_exists_curve
import Theorems.hex_78.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_HW_onep_KG_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDsTor
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW PositivityTheory.RgDs.K
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgDsTor
theorem _root_.solution : TorW := by
  intro n ε Λ T θ k hk
  have hX := diagI_inK ε θ
  obtain ⟨γ, hγ⟩ := exists_curve ε hX
  have h1 : γ 1 = k := onep_KG_ext (by rw [hγ 1, hk, tor_eq_exp])
  rw [← h1, KType.op_curve T hX γ hγ 1]
  apply exp_apply_of_eigen
  rw [ContinuousLinearMap.smul_apply, dtau_diag_w, smul_smul, Complex.ofReal_one, one_mul]
end GlobalTheory.CompanionTheory.RgDsTor
