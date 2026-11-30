-- Prove2me | Definitions.hex_3b.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientEquivOfIrreducibleImage
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientEquivOfIrreducibleImage
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:08.543479+00:00
-- url     : https://prove2.me/theorems/3b66f20a-ebb2-58e6-a8cd-0b398c4ceccd
-- title:
--   Subquotient Equiv Of Irreducible Image
-- statement:
--   Definitions and structural lemmas for Subquotient Equiv Of Irreducible Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubquotientEquivOfIrreducibleImage.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.CompanionTheory.IsoSub
def inclusion {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y] {R : Representation ℂ G Y}
    (S : Subrepresentation R) : S.toRepresentation.IntertwiningMap R :=
  ⟨S.toSubmodule.subtype, fun _ => rfl⟩
end GlobalTheory.CompanionTheory.IsoSub


