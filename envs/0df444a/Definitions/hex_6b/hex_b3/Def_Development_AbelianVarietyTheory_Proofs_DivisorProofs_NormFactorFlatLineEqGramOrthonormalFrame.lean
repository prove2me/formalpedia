-- Prove2me | Definitions.hex_6b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorFlatLineEqGramOrthonormalFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorFlatLineEqGramOrthonormalFrame
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T20:43:31.17767+00:00
-- url     : https://prove2.me/theorems/6bb3018d-e965-53b0-9c9f-e073a0f82b96
-- title:
--   Norm Factor Flat Line Eq Gram Orthonormal Frame
-- statement:
--   Definitions and structural lemmas for Norm Factor Flat Line Eq Gram Orthonormal Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormFactorFlatLineEqGramOrthonormalFrame.lean

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_29.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ImDiagEqTrace
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_4a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousNormFactorFlatLineOrthonormalFrameStatement
import Definitions.hex_c2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDiagonalTorusCharacterFlatLineWeightStatement
import Definitions.hex_74.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGramLowerTriangularCoordVecReStatement
import Definitions.hex_2f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameGramDetEqUniformizationHermFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
noncomputable section
namespace GlobalTheory.PtDegOrtho
end GlobalTheory.PtDegOrtho


