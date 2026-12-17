-- Prove2me | Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodBasisAlongArc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodBasisAlongArc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:14:52.658709+00:00
-- url     : https://prove2.me/theorems/6b638c15-5d70-58b3-b99b-98ecc6d4d986
-- title:
--   Exists Continuous Period Basis Along Arc
-- statement:
--   Definitions and structural lemmas for Exists Continuous Period Basis Along Arc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousPeriodBasisAlongArc.lean

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_f3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianExponentialAlongDiscStatement
import Definitions.hex_f0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousLatticeVectorsAlongArc
import Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameChangeEigenframeExponentialsHolArcStatement
import Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodLatticeBasisArcStatement
import Definitions.hex_65.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialGrowthOfPeriodicIntegralSpansStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped CategoryTheory.MonObj
namespace GlobalTheory.ShFam.BdArc
end GlobalTheory.ShFam.BdArc


