-- Prove2me | Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:20:53.933442+00:00
-- url     : https://prove2.me/theorems/a21df9f4-22f2-4f7b-b144-474549046c1b
-- title:
--   Mem Span Valuation Subring Iff
-- statement:
--   Definitions and structural lemmas for Mem Span Valuation Subring Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanValuationSubringIff.lean

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
namespace GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
def embVal (hv : v.Integers O) {Λ : Type} [CommRing Λ] (α : Λ) :
    (Λ →+* O) → v.valuationSubring :=
  fun σ => ⟨algebraMap O C (σ α), (Valuation.mem_valuationSubring_iff _ _).2 (hv.map_le_one _)⟩
def modelLattice {S : Type} {h N : ℕ} (Φ : (Fin h → C) ≃ₗ[C] (S → Fin N → C))
    (L : Submodule O (Fin h → O)) : Submodule v.valuationSubring (S → Fin N → C) :=
  Submodule.span v.valuationSubring ((fun t => Φ (incl C h t)) '' (L : Set (Fin h → O)))
end GlobalTheory.FrameModel


