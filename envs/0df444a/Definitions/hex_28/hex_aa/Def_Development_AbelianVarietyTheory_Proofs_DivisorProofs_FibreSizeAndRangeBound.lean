-- Prove2me | Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:52:45.34278+00:00
-- url     : https://prove2.me/theorems/28aa6d12-c611-54b9-b344-a66d79f2b94f
-- title:
--   Fibre Size And Range Bound
-- statement:
--   Definitions and structural lemmas for Fibre Size And Range Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSizeAndRangeBound.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_62.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundaryStatement
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBoundStatement
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowthStatement
import Definitions.hex_20.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmoothStatement
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialVanishesFarStatement
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialApproximationStatement
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
namespace GlobalTheory.InterpMetricObj
end GlobalTheory.InterpMetricObj


