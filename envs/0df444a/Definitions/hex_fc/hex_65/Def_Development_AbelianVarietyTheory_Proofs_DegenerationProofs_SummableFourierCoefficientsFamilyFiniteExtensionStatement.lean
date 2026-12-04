-- Prove2me | Definitions.hex_fc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableFourierCoefficientsFamilyFiniteExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableFourierCoefficientsFamilyFiniteExtensionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:41:33.507224+00:00
-- url     : https://prove2.me/theorems/fc65ecff-783c-5b6a-b0fe-6ca178e7fc89
-- title:
--   Summable Fourier Coefficients Family Finite Extension Statement
-- statement:
--   Definitions and structural lemmas for Summable Fourier Coefficients Family Finite Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SummableFourierCoefficientsFamilyFiniteExtensionStatement.lean

import Mathlib
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableFourierCoefficientsFamilyFiniteExtension
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra


