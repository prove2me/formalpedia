-- Prove2me | Definitions.hex_3b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemR1IffLocalHom
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemR1IffLocalHom
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:45:43.910419+00:00
-- url     : https://prove2.me/theorems/3ba817a7-6d76-507b-8f59-45ade164e8c1
-- title:
--   Mem R1 Iff Local Hom
-- statement:
--   Definitions and structural lemmas for Mem R1 Iff Local Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemR1IffLocalHom.lean

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
namespace GlobalTheory.RankOneMatrix
def stepAt (M : ℕ) {N : ℕ} (l : Fin N) : ℕ := if l.val < M then 1 else l.val - M + 1
variable {E : Type} [Field E] {M c : ℕ}
def ColCond (x : Sp E (M + c) ≃ₗ[E] Sp E (M + c)) : Prop :=
  ∀ l m : Fin (M + c), stepAt M m ≤ stepAt M l → (M ≤ l.val ∨ M ≤ m.val) →
    x (Pi.single m 1) l = (Pi.single m 1 : Sp E (M + c)) l
section Matrix
variable {k : Type} [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A]
  (e : A ⊕ Fin c ≃ Fin (M + c)) (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val)
end Matrix
end GlobalTheory.RankOneMatrix


