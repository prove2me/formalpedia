-- Prove2me | Definitions.hex_ed.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularityOfDensity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularityOfDensity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:56:47.367645+00:00
-- url     : https://prove2.me/theorems/edaa0ba3-faed-584f-bb10-40b08f53cfb0
-- title:
--   Modularity Of Density
-- statement:
--   Definitions and structural lemmas for Modularity Of Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModularityOfDensity.lean

import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_66.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelWithRatio
import Definitions.hex_b7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlowupNormalizationCartierStatement
import Definitions.hex_e0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointLiftProperStatement
import Definitions.hex_11.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIrreduciblePullbackIsoStatement
import Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAtInvertiblePStatement
import Definitions.hex_ce.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenImmersionRingFactorStatement
import Definitions.hex_a1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationUnitsChartsStatement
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
namespace GlobalTheory.FlatModel.Modif
end GlobalTheory.FlatModel.Modif
namespace GlobalTheory.FlatModel
open Modif
end GlobalTheory.FlatModel


