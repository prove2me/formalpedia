-- Prove2me | Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightRestDegreeAfterGapsBounds
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightRestDegreeAfterGapsBounds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T01:03:43.701359+00:00
-- url     : https://prove2.me/theorems/24d59600-6b38-4e31-9b96-43197e056728
-- title:
--   Weight Rest Degree After Gaps Bounds
-- statement:
--   Definitions and structural lemmas for Weight Rest Degree After Gaps Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeightRestDegreeAfterGapsBounds.lean

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
noncomputable section
namespace GlobalTheory.RestDegree
section Place
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (j : ℕ)
def restAt {j : ℕ} (w : WeightFamilies.Wt D j) (τ : D.what₂.Tau) : ℝ :=
  (∑ i, (w.aP τ i : ℝ)) + (∑ i, (w.aM τ i : ℝ)) -
    ((D.R.k : ℝ) - 1) * ((ext0 (w.aP τ) (D.R.k - 2) : ℝ) - ext0 (w.aP τ) (D.R.k - 1))
end Place
end GlobalTheory.RestDegree


