-- Prove2me | solution 1 for PositivityTheory.RgHe3.BlockRestriction.continuous_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:05:16.660786+00:00
-- url     : https://prove2.me/submissions/2dd7244c-a05f-4ad8-95ac-0bbf6b354dc8

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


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
namespace PositivityTheory.RgHe3.BlockRestriction
theorem _root_.solution (e : Fin n ⊕ Unit ≃ Fin (n + 1)) : Continuous (psi e) := by
  show Continuous fun p : Matrix (Fin n) (Fin n) ℂ × Matrix Unit Unit ℂ =>
    (Matrix.fromBlocks p.1 0 0 p.2).submatrix e.symm e.symm
  exact (continuous_fst.matrix_fromBlocks continuous_const continuous_const
    continuous_snd).matrix_submatrix _ _
end PositivityTheory.RgHe3.BlockRestriction
