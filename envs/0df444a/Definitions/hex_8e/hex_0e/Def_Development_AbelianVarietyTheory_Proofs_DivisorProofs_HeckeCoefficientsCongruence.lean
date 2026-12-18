-- Prove2me | Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCoefficientsCongruence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCoefficientsCongruence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:16:43.848334+00:00
-- url     : https://prove2.me/theorems/8e0e6f3d-1322-5d53-84cd-02b9bbc759b7
-- title:
--   Hecke Coefficients Congruence
-- statement:
--   Definitions and structural lemmas for Hecke Coefficients Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCoefficientsCongruence.lean

import Mathlib
import Definitions.hex_ad.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOffVarietyMul
import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_14.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSubAFiniteFree
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField


