-- Prove2me | Definitions.hex_f5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthParamsPlusMinusCountsEqKappa
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthParamsPlusMinusCountsEqKappa
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:40.673181+00:00
-- url     : https://prove2.me/theorems/f532567f-21a6-50be-882b-4f18ba3bf57a
-- title:
--   Depth Params Plus Minus Counts Eq Kappa
-- statement:
--   Definitions and structural lemmas for Depth Params Plus Minus Counts Eq Kappa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthParamsPlusMinusCountsEqKappa.lean

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_6b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqFStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
namespace GlobalTheory.RunDepth
end GlobalTheory.RunDepth


