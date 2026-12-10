-- Prove2me | Definitions.hex_94.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRelativeFrobeniusPrimitiveDeRhamEqConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRelativeFrobeniusPrimitiveDeRhamEqConjugate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:50:36.407482+00:00
-- url     : https://prove2.me/theorems/94aff3c1-267d-55ca-bc93-ebdff603b1d9
-- title:
--   Range Relative Frobenius Primitive De Rham Eq Conjugate
-- statement:
--   Definitions and structural lemmas for Range Relative Frobenius Primitive De Rham Eq Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeRelativeFrobeniusPrimitiveDeRhamEqConjugate.lean

import Mathlib
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_1b.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrpSchemeAbsoluteFrobeniusKillsHodgeFiltration_a8c1ce949d0820db
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.AbDual
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ConjSeq
end GlobalTheory.ConjSeq


