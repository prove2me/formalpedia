-- Prove2me | Definitions.hex_18.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianRelDimEqOfGrpPullbackField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianRelDimEqOfGrpPullbackField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:37:22.756307+00:00
-- url     : https://prove2.me/theorems/181705c3-573d-5137-9963-0747da21d383
-- title:
--   Polarised Abelian Rel Dim Eq Of Grp Pullback Field
-- statement:
--   Definitions and structural lemmas for Polarised Abelian Rel Dim Eq Of Grp Pullback Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedAbelianRelDimEqOfGrpPullbackField.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastMore
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormPsiPullLocalRingsOfIntegersStatement
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiNormIff
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_NotRelAmpleOfNotIsProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PolDim
end GlobalTheory.PolDim


