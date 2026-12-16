-- Prove2me | Definitions.hex_29.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseOfRefinesPolarisedData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseOfRefinesPolarisedData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:52:01.844071+00:00
-- url     : https://prove2.me/theorems/295e4df9-f760-5f4c-b1a6-e18a405a238f
-- title:
--   Comes From Base Of Refines Polarised Data
-- statement:
--   Definitions and structural lemmas for Comes From Base Of Refines Polarised Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComesFromBaseOfRefinesPolarisedData.lean

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataBaseChangeSymmetric
import Definitions.hex_30.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenDefectDegenerationDataBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
open GlobalTheory.PsiRing GlobalTheory.PrimCocycle
noncomputable section
namespace GlobalTheory.TInj.FromRefine
end GlobalTheory.TInj.FromRefine


