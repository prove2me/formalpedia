-- Prove2me | Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:20:03.612374+00:00
-- url     : https://prove2.me/theorems/fbe5d441-737e-4671-9708-6eaea7ca2868
-- title:
--   Val Le Of Mem
-- statement:
--   Definitions and structural lemmas for Val Le Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
def zq (p : ℕ) (R : Type) [CommRing R] : ZMod p →+* R ⧸ Ideal.span {(p : R)} :=
  haveI := ringChar.charP (R ⧸ Ideal.span {(p : R)})
  ZMod.castHom (ringChar.dvd (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _)) _
end PositivityTheory.Xgn.TestGroupPoint


