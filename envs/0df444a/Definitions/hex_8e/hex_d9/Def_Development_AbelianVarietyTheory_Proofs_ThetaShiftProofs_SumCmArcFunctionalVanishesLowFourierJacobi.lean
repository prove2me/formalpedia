-- Prove2me | Definitions.hex_8e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SumCmArcFunctionalVanishesLowFourierJacobi
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SumCmArcFunctionalVanishesLowFourierJacobi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:25:17.766561+00:00
-- url     : https://prove2.me/theorems/8ed965db-f994-5b99-90ca-650956463a3b
-- title:
--   Sum Cm Arc Functional Vanishes Low Fourier Jacobi
-- statement:
--   Definitions and structural lemmas for Sum Cm Arc Functional Vanishes Low Fourier Jacobi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SumCmArcFunctionalVanishesLowFourierJacobi.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_7a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumSectionValueCoeffEqFourierJacobiStatement
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoeffEqZeroOfVanishOnInvertibleLetterBlocksStatement
import Definitions.hex_3d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FourierJacobiCoeffLinearBoundedSectionsStatement
import Definitions.hex_af.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SumReCmTypeEqHalfTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.ArcCM
namespace GlobalTheory.ArcKill
end GlobalTheory.ArcKill


