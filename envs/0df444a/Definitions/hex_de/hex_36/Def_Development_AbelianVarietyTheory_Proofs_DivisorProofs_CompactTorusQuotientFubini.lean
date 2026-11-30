-- Prove2me | Definitions.hex_de.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubini
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubini
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:28.526149+00:00
-- url     : https://prove2.me/theorems/de3611bf-22e8-584b-a681-9f7d302d4b5b
-- title:
--   Compact Torus Quotient Fubini
-- statement:
--   Definitions and structural lemmas for Compact Torus Quotient Fubini, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientFubini.lean

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal Pointwise
namespace GlobalTheory.ParabolicCoord
def coordSet {G T : Type} [Group G] [CommGroup T] (Q : Subgroup G) (m : T →* G) : Set G :=
  {x : G | ∃ q ∈ Q, ∃ t, x = q * m t}
def coordAct {G T : Type} [Group G] [CommGroup T] (Q : Subgroup G) (m : T →* G) :
    MulAction (Q × T) (coordSet Q m) where
  smul g x := ⟨(g.1 : G) * x * (m g.2)⁻¹, by
    obtain ⟨q, hq, t, ht⟩ := x.2
    refine ⟨g.1 * q, Q.mul_mem g.1.2 hq, t * g.2⁻¹, ?_⟩
    rw [ht, map_mul, map_inv]; group⟩
  one_smul x := Subtype.ext (by show ((1 : Q) : G) * x * (m 1)⁻¹ = x; simp)
  mul_smul g h x := Subtype.ext (by
    show ((g * h).1 : G) * x * (m (g * h).2)⁻¹ = (g.1 : G) * ((h.1 : G) * x * (m h.2)⁻¹) * (m g.2)⁻¹
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]; group)
end GlobalTheory.ParabolicCoord
namespace GlobalTheory.ParabolicCoord
end GlobalTheory.ParabolicCoord


