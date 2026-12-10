-- Prove2me | Definitions.hex_fc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKaehlerResidueField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKaehlerResidueField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T16:57:20.636009+00:00
-- url     : https://prove2.me/theorems/fc52bf1c-d5b2-5288-a75a-a863a5fa57c8
-- title:
--   Finrank Kaehler Residue Field
-- statement:
--   Definitions and structural lemmas for Finrank Kaehler Residue Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKaehlerResidueField.lean

import Mathlib
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_68.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAffineOpenFinitePresentationStalkKaehlerFr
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
open GlobalTheory GlobalTheory.LogPair
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
namespace GlobalTheory.SmoothStalk
end GlobalTheory.SmoothStalk


