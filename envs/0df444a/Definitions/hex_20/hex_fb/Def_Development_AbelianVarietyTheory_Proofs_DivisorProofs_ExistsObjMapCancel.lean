-- Prove2me | Definitions.hex_20.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapCancel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapCancel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:20.114204+00:00
-- url     : https://prove2.me/theorems/20fb9159-be21-51f0-be4b-7a10c562608f
-- title:
--   Exists Obj Map Cancel
-- statement:
--   Definitions and structural lemmas for Exists Obj Map Cancel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsObjMapCancel.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineCert
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory.UPel.HT GlobalTheory.IwLevel GlobalTheory.UPel.HT.MapComp
namespace GlobalTheory.IwLevel
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
end GlobalTheory.IwLevel


