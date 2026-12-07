-- Prove2me | solution 1 for GlobalTheory.StdUnn.PolesModel.hypotheses_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:37.548122+00:00
-- url     : https://prove2.me/submissions/df772140-3712-457b-967e-02d3a32c49f5

import Mathlib
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIff
import Definitions.hex_b8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryHeightIsSiegelHeightFunction
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Theorems.hex_bc.hex_ab.Thm_GlobalTheory_StdUnn_PolesModel_continuous_modP
import Theorems.hex_b1.hex_69.Thm_GlobalTheory_StdUnn_PolesModel_isIwasawa
import Theorems.hex_07.hex_bc.Thm_GlobalTheory_StdUnn_PolesModel_isSection_iff
import Theorems.hex_23.hex_80.Thm_GlobalTheory_Doubling_IsIwasawa_npow_iwAbs_mem
import Theorems.hex_55.hex_f5.Thm_GlobalTheory_Doubling_iwAbs_pos
import Theorems.hex_d5.hex_2b.Thm_GlobalTheory_Doubling_npow_ne_zero
import Theorems.hex_97.hex_f9.Thm_GlobalTheory_Eis_SimplePoleModel_resEta_one_two_mul
import Theorems.hex_d0.hex_24.Thm_GlobalTheory_StdUnn_HeightExists_isClosed_P
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_StdUnn_HeightExists_isCompact_K
import Theorems.hex_cf.hex_56.Thm_GlobalTheory_StdUnn_Model_isClosed_P
import Theorems.hex_3a.hex_ee.Thm_GlobalTheory_StdUnn_Model_isCompact_K
import Theorems.hex_b6.hex_c5.Thm_GlobalTheory_StdUnn_exists_height
import Theorems.hex_01.hex_9c.Thm_GlobalTheory_SubspaceHeight_exists_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.PolesModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.HeightExists GlobalTheory.Eis
variable {D : D7} {n : ℕ}
namespace GlobalTheory.StdUnn.PolesModel
theorem _root_.solution (D : D7) (n k : ℕ) (s₁ : ℂ) : ∃ (H : G D n → ℝ≥0) (φ : G D n → ℂ),
    IsHeckeChar D 1 ∧ ResEta D 1 (2 * k) ∧ IsHeight H ∧ IsSection 1 s₁ φ ∧ ∀ g, φ g ≠ 0 := by
  haveI := t2Space_adeleRing' (F := D.host.F)
  obtain ⟨H, hH⟩ := exists_height D n
  refine ⟨H, fun g => npow (iwAbs modP (K D n) g) (s₁ + (n : ℂ) / 2), ⟨continuous_const, fun _ => rfl⟩,
    SimplePoleModel.resEta_one_two_mul D k, hH, isSection_iff.2 ?_, fun g => npow_ne_zero (iwAbs_pos _ _ g) _⟩
  exact isIwasawa.npow_iwAbs_mem isClosed_P continuous_modP isCompact_K _
end GlobalTheory.StdUnn.PolesModel
