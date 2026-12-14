-- Prove2me | solution 2 for P2M_PositivityTheory_RgHe3_BlockRestriction_continuous_emb__6b99d0bd6204
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:29:06.87467+00:00
-- url     : https://prove2.me/submissions/b35caa95-1522-4547-ab70-bc32a51e070c

import Mathlib
import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_9e.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_EmbeddingContinuity_BlockEmbedConjTranspose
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
theorem solution (e : Fin n ⊕ Unit ≃ Fin (n + 1)) : Continuous fun h : Matrix (Fin n) (Fin n) ℂ => emb e h := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold emb; first | fun_prop | continuity | measurability | simp_all | aesop)
