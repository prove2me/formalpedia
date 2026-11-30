-- Prove2me | Definitions.hex_db.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxCosetNormGe
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTxCosetNormGe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:42:25.633589+00:00
-- url     : https://prove2.me/theorems/db3a5d96-62f0-4b09-953e-e285153c3d9e
-- title:
--   Twist Tx Coset Norm Ge
-- statement:
--   Definitions and structural lemmas for Twist Tx Coset Norm Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistTxCosetNormGe.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_bd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterion
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Ex
open scoped BigOperators
namespace GlobalTheory.TwistCoset
variable {O : Type} [CommRing O] {N : NumD O} {k : ℕ} {β : N.Form k} {u r : Oˣ} {l : ℕ}
variable {La : Type} [AddCommGroup La] {q : La → N.QT l}
end GlobalTheory.TwistCoset


