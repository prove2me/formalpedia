-- Prove2me | Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeAndArithmeticCompatibility
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeAndArithmeticCompatibility
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:01:39.70784+00:00
-- url     : https://prove2.me/theorems/5641ed11-972c-51cf-b42e-e218e8090409
-- title:
--   Degree And Arithmetic Compatibility
-- statement:
--   Definitions and structural lemmas for Degree And Arithmetic Compatibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeAndArithmeticCompatibility.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDegreeOfPrintsStatement
import Definitions.hex_e5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeAsIntegralStatement
import Definitions.hex_a8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticSelfIntersectionFormulaStatement
import Definitions.hex_dc.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveIffPlurisubharmonicStatement
import Definitions.hex_a7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeOfPrintsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
namespace GlobalTheory.TiesOnObj
end GlobalTheory.TiesOnObj


