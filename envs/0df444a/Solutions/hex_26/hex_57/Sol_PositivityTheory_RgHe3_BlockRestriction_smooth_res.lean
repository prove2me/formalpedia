-- Prove2me | solution 1 for PositivityTheory.RgHe3.BlockRestriction.smooth_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:41:29.807797+00:00
-- url     : https://prove2.me/submissions/a7988453-9037-48dd-b46b-4d0a4cfe9336

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
import Theorems.hex_41.hex_b3.Thm_PositivityTheory_RgHe3_BlockRestriction_emb_mem
import Theorems.hex_00.hex_23.Thm_P2M_PositivityTheory_RgHe3_BlockRestriction_continuous_emb__6b99d0bd6204
import Theorems.hex_88.hex_20.Thm_PositivityTheory_RgHe3_BlockRestriction_contDiff_emb
import Theorems.hex_90.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mem
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_b3.hex_e9.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_emb_mem
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_22.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_comp
import Theorems.hex_38.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_emb_mem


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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.RgHe3.BlockRestriction
theorem _root_.solution {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)} (hF : Fits ε ε' e)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {v : H} (hv : IsSmoothVecU ε π v) :
    IsSmoothVecU ε' (res e π) v := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, h1, hFs, hFe⟩ := hv (emb e g₀) (emb_mem hF hg₀)
  refine ⟨(fun h => emb e h) ⁻¹' U, fun h => F (emb e h), hU.preimage (continuous_emb' e), h1,
    hFs.comp (contDiff_emb e).contDiffOn (fun h hh => hh), fun g hg hJ => ?_⟩
  exact hFe _ hg (emb_mem hF hJ)
end PositivityTheory.RgHe3.BlockRestriction
