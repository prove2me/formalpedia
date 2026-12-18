-- Prove2me | Definitions.hex_4c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyRelabel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyRelabel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T07:11:22.880491+00:00
-- url     : https://prove2.me/theorems/4c66c2c0-1dc4-5f98-901e-ff16aff5f185
-- title:
--   Limit Family Relabel
-- statement:
--   Definitions and structural lemmas for Limit Family Relabel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyRelabel.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameLinRootPerm
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMetsRootStatement
import Definitions.hex_b8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeDifferenceTendsZeroStatement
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
namespace GlobalTheory.Mean4O.RelabelObj
end GlobalTheory.Mean4O.RelabelObj


