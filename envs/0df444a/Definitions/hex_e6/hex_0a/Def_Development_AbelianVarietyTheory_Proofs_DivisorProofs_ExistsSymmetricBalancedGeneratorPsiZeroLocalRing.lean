-- Prove2me | Definitions.hex_e6.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricBalancedGeneratorPsiZeroLocalRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricBalancedGeneratorPsiZeroLocalRing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:39:22.873369+00:00
-- url     : https://prove2.me/theorems/e60a3ca6-8db5-57df-b9eb-7bb07a673d2f
-- title:
--   Exists Symmetric Balanced Generator Psi Zero Local Ring
-- statement:
--   Definitions and structural lemmas for Exists Symmetric Balanced Generator Psi Zero Local Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymmetricBalancedGeneratorPsiZeroLocalRing.lean

import Mathlib
import Definitions.hex_14.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalTau
import Definitions.hex_ba.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedBimultiplicativeGeneratorLambdaInvStatement
import Definitions.hex_d6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTrivialisationOfBalancedBimultiplicativStatement
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPsiGeneratorsDegenerationLawsSymmetricBalaStatement
import Definitions.hex_5d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationPreDataLawsOfGeneratorValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UTau0
end GlobalTheory.UTau0


