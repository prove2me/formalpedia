-- Prove2me | Definitions.hex_3c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigPull
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigPull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:58:09.947528+00:00
-- url     : https://prove2.me/theorems/3c104f75-293a-57a1-ac1d-b88ea5381f70
-- title:
--   Is Big Pull
-- statement:
--   Definitions and structural lemmas for Is Big Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBigPull.lean

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BigPull
end GlobalTheory.BigPull


