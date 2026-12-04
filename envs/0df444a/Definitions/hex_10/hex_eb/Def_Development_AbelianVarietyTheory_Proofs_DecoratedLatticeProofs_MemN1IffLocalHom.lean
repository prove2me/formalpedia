-- Prove2me | Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHom
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:48:30.248616+00:00
-- url     : https://prove2.me/theorems/10ebfb31-1e5f-5521-b9b2-b512498449f9
-- title:
--   Mem N1 Iff Local Hom
-- statement:
--   Definitions and structural lemmas for Mem N1 Iff Local Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemN1IffLocalHom.lean

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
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
namespace GlobalTheory.UnipRead
variable {E : Type} [Field E] {M c : ℕ}
def lv (M u : ℕ) : ℕ := if u < M then 1 else u - M + 1
def Unip (x : (Fin (M + c) → E) ≃ₗ[E] (Fin (M + c) → E)) : Prop :=
  ∀ u v : Fin (M + c), lv M v.1 ≤ lv M u.1 → x (Pi.single v 1) u = if u = v then 1 else 0
section Read
variable {k : Type} [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A]
  (e : A ⊕ Fin c ≃ Fin (M + c)) (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val)
end Read
end GlobalTheory.UnipRead


