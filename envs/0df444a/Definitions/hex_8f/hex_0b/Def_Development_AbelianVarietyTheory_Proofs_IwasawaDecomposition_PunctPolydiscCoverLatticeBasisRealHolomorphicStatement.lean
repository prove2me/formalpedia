-- Prove2me | Definitions.hex_8f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscCoverLatticeBasisRealHolomorphicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscCoverLatticeBasisRealHolomorphicStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:22:56.705811+00:00
-- url     : https://prove2.me/theorems/8f0b9d75-9d83-5875-9d79-ff1b8df759d5
-- title:
--   Punct Polydisc Cover Lattice Basis Real Holomorphic Statement
-- statement:
--   Definitions and structural lemmas for Punct Polydisc Cover Lattice Basis Real Holomorphic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PunctPolydiscCoverLatticeBasisRealHolomorphicStatement.lean

import Mathlib
import Definitions.hex_24.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscCoverLatticeBasisRealHolomorphic
import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChange
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMatAddMul
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBasisRealBasisOfHolomorphicFamily
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalytic
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackAnalytic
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


