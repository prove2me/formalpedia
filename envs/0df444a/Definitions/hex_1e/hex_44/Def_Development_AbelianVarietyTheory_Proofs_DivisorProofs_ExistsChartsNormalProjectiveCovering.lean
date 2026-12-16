-- Prove2me | Definitions.hex_1e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsNormalProjectiveCovering
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsNormalProjectiveCovering
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:40:27.939453+00:00
-- url     : https://prove2.me/theorems/1e441c29-2954-5b0c-a35c-f9f6459e9afb
-- title:
--   Exists Charts Normal Projective Covering
-- statement:
--   Definitions and structural lemmas for Exists Charts Normal Projective Covering, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartsNormalProjectiveCovering.lean

import Mathlib
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNatCastRes
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineIntersectionChartsStatement
import Definitions.hex_df.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitRatioOnChartOverlapStatement
import Definitions.hex_48.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedLineBundleInvertibleStatement
import Definitions.hex_b9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBundleSpecialFibreGeneratorStatement
import Definitions.hex_a2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedGeneratorIsGeneratorStatement
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointFactorsOpenImmersionStatement
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPointGenericFibreStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory.UnitGlue
namespace GlobalTheory.UnitGlue
end GlobalTheory.UnitGlue


