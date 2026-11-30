-- Prove2me | Definitions.hex_12.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramComplexConjugate
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramComplexConjugate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:53:02.320414+00:00
-- url     : https://prove2.me/theorems/128911f2-8407-5b59-a04a-2bf0f9fb9ad5
-- title:
--   Hodge Gram Complex Conjugate
-- statement:
--   Definitions and structural lemmas for Hodge Gram Complex Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeGramComplexConjugate.lean

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
import Definitions.hex_15.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeBaseChangeConj
import Theorems.hex_5a.hex_26.Thm_GlobalTheory_ArchMetricCompare_carry_isAH
import Theorems.hex_ee.hex_4b.Thm_GlobalTheory_ArchMetricCompare_cj_isAH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompanionTheory.Ar.GramConj
open GlobalTheory.ArchMetricCompare (cj cjPt cjUnif cj_isAH cj_val isIso_of_cj carry carry_isAH)
attribute [local instance] Over.cartesianMonoidalCategory
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {ψ : A'.left ⟶ A.left} {M : LB A.left} {M' : LB A'.left} {g : ℕ}
end GlobalTheory.CompanionTheory.Ar.GramConj


