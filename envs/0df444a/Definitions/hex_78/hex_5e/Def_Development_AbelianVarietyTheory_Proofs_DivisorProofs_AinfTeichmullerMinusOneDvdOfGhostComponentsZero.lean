-- Prove2me | Definitions.hex_78.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfTeichmullerMinusOneDvdOfGhostComponentsZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfTeichmullerMinusOneDvdOfGhostComponentsZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:13:18.74376+00:00
-- url     : https://prove2.me/theorems/785e3ffd-54f2-52ee-9ad0-001b3e8004b0
-- title:
--   Ainf Teichmuller Minus One Dvd Of Ghost Components Zero
-- statement:
--   Definitions and structural lemmas for Ainf Teichmuller Minus One Dvd Of Ghost Components Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfTeichmullerMinusOneDvdOfGhostComponentsZero.lean

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_c1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdOfDvdIterates
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
namespace GlobalTheory.GhostKer
section SlopeTestRemainingChoices
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
variable (p O) in

def ghostHom (n : ℕ) : Ainf p O →+* O where
  toFun := ghost p O n
  map_one' := by rw [ghost, iterate_map_one, map_one]
  map_mul' := ghost_mul n
  map_zero' := ghost_zero n
  map_add' := ghost_add n
end SlopeTestRemainingChoices
end GlobalTheory.GhostKer


