-- Prove2me | Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:50:41.384014+00:00
-- url     : https://prove2.me/theorems/8b9b541c-bc3a-5273-8020-c5d973841766
-- title:
--   Log Gauss Abs Support Finite
-- statement:
--   Definitions and structural lemmas for Log Gauss Abs Support Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGaussAbsSupportFinite.lean

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_c7.hex_77.Def_ReciprocityTheory_SemistableReduction_GaussAbsMulOfMonomialOrder
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_4e.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GaussAbsMulSupportFinite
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open Polynomial (nthRootsFinset)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
namespace GlobalTheory.HSFinPart
end GlobalTheory.HSFinPart


