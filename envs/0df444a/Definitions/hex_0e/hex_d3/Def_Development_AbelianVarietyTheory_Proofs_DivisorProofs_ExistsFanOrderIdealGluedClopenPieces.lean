-- Prove2me | Definitions.hex_0e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealGluedClopenPieces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealGluedClopenPieces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T05:40:40.666034+00:00
-- url     : https://prove2.me/theorems/0ed35e9d-be7c-5b14-9404-8a7508e4522b
-- title:
--   Exists Fan Order Ideal Glued Clopen Pieces
-- statement:
--   Definitions and structural lemmas for Exists Fan Order Ideal Glued Clopen Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFanOrderIdealGluedClopenPieces.lean

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_c3.hex_cc.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WMultA
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


