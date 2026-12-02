-- Prove2me | Definitions.hex_75.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaximalCuspsNoLowCoefficientIffFourierJacobi
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaximalCuspsNoLowCoefficientIffFourierJacobi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:54.917093+00:00
-- url     : https://prove2.me/theorems/75083d53-b2d8-5506-82d9-80964e09a340
-- title:
--   Maximal Cusps No Low Coefficient Iff Fourier Jacobi
-- statement:
--   Definitions and structural lemmas for Maximal Cusps No Low Coefficient Iff Fourier Jacobi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MaximalCuspsNoLowCoefficientIffFourierJacobi.lean

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemFormsLowCoeffsVanishIffFourierJacobiStatement
import Definitions.hex_c4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PoincarePointwiseStatement
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
namespace GlobalTheory.MaxCuspRecord
end GlobalTheory.MaxCuspRecord


