-- Prove2me | Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntPullbackEqMongeAmpere
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntPullbackEqMongeAmpere
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:39:15.112276+00:00
-- url     : https://prove2.me/theorems/a0528ccf-b3bb-5f2b-b654-00d8b26efd9b
-- title:
--   Ch Int Pullback Eq Monge Ampere
-- statement:
--   Definitions and structural lemmas for Ch Int Pullback Eq Monge Ampere, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChIntPullbackEqMongeAmpere.lean

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_a1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjectiveStatement
import Definitions.hex_03.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarChartMeasureTransferStatement
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompatStatement
import Definitions.hex_94.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqDifferencePotentialMeasuresStatement
import Definitions.hex_18.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationChartCompatStatement
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedNullSetChartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O.CoverInt
open MeasureTheory GlobalTheory.ChartGlue
end GlobalTheory.Mean4O.CoverInt
namespace GlobalTheory.Mean4O.CoverInt
end GlobalTheory.Mean4O.CoverInt


