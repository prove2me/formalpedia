-- Prove2me | Definitions.hex_d8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRiemannFormPeriodChartGenericFibre
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRiemannFormPeriodChartGenericFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:50.5066+00:00
-- url     : https://prove2.me/theorems/d84f857f-790a-582d-aac9-66d85d0d2b10
-- title:
--   Exists Riemann Form Period Chart Generic Fibre
-- statement:
--   Definitions and structural lemmas for Exists Riemann Form Period Chart Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRiemannFormPeriodChartGenericFibre.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChange
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstForm
import Definitions.hex_9d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodChartHolomorphicLatticeFamilyStatement
import Definitions.hex_40.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExpChartRescale
import Definitions.hex_89.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelLatticeOfIsUnf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.ShFam.Hor.LogCh.PerChart
end GlobalTheory.ShFam.Hor.LogCh.PerChart


