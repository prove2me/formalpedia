-- Prove2me | Definitions.hex_39.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRootSymbolDifferenceHeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRootSymbolDifferenceHeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:34:00.425103+00:00
-- url     : https://prove2.me/theorems/391899ba-db54-5c50-adf7-98b7fce8cb41
-- title:
--   Log Root Symbol Difference Height
-- statement:
--   Definitions and structural lemmas for Log Root Symbol Difference Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogRootSymbolDifferenceHeight.lean

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComparisonOnPoints
import Definitions.hex_1e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
noncomputable section
namespace GlobalTheory.CovHt.Link
end GlobalTheory.CovHt.Link


