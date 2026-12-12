-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.FibKer.LatInv.exists_Lc_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:19.435733+00:00
-- url     : https://prove2.me/submissions/cd627b61-ec82-47c3-9dbe-f41ce9057964

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
import Definitions.hex_dc.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticePeriodicity
import Theorems.hex_82.hex_86.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibKer_LatInv_exists_inv_integer_subset
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
open scoped TensorProduct
noncomputable section
open ValuativeRel Topology Uniformity GlobalTheory.CompanionTheory.BZPsiPG.FibKer
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer GlobalTheory.CompanionTheory.BZPsiPG.FibKer.LatInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibKer.LatInv
theorem _root_.solution (t : ℕ) {W : Set (Fin t → k)} (hW : W ∈ 𝓝 (0 : Fin t → k)) :
    ∃ c : k, c ≠ 0 ∧ ∀ o ∈ Lc t c, o.toAdd ∈ W := by
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, -, s, hs, hsub⟩ := hW
  have hU : (⋂ j, s j) ∈ 𝓝 (0 : k) := Filter.iInter_mem.2 hs
  obtain ⟨c, hc, h⟩ := exists_inv_integer_subset hU
  exact ⟨c, hc, fun o ho => hsub fun j _ => Set.mem_iInter.1 (h _ (ho j)) j⟩
end GlobalTheory.CompanionTheory.BZPsiPG.FibKer.LatInv
