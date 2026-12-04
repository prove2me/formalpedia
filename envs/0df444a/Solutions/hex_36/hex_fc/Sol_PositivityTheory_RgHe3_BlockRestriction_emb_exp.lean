-- Prove2me | solution 1 for PositivityTheory.RgHe3.BlockRestriction.emb_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:06:02.602773+00:00
-- url     : https://prove2.me/submissions/1d748011-b0de-445b-8ccd-87dc6eada07c

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
import Theorems.hex_15.hex_92.Thm_PositivityTheory_RgHe3_BlockRestriction_continuous_psi
import Theorems.hex_a4.hex_e0.Thm_Formalism_FourierDecayAlt_P_G7_continuous_psi
import Theorems.hex_bf.hex_80.Thm_Formalism_FourierDecayAlt_P_G8_continuous_psi
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_47.hex_af.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_continuous_psi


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
open PositivityTheory PositivityTheory.RgHe3
open PositivityTheory.RgHe3.BlockRestriction
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false
namespace PositivityTheory.RgHe3.BlockRestriction
theorem _root_.solution (e : Fin n ⊕ Unit ≃ Fin (n + 1)) (Y : Matrix (Fin n) (Fin n) ℂ) :
    emb e (NormedSpace.exp Y) = NormedSpace.exp (blk0 e Y) := by
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedRing (Matrix Unit Unit ℂ) := Matrix.linftyOpNormedRing
  letI : NormedRing (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix Unit Unit ℂ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.map_exp (psi e) (by exact continuous_psi e) (Y, 0)
  have h3 : psi e (NormedSpace.exp (Y, 0)) = emb e (NormedSpace.exp Y) := by
    show Matrix.reindex e e (Matrix.fromBlocks (NormedSpace.exp (Y, (0 : Matrix Unit Unit ℂ))).1 0 0
      (NormedSpace.exp (Y, (0 : Matrix Unit Unit ℂ))).2) = _
    rw [Prod.fst_exp, Prod.snd_exp, NormedSpace.exp_zero]
    rfl
  rw [← h3, h]
  rfl
end PositivityTheory.RgHe3.BlockRestriction
