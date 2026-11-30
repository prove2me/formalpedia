-- Prove2me | Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:39:27.934132+00:00
-- url     : https://prove2.me/theorems/678ebfbb-9fc6-5f9c-8fd2-c2b438a0fe02
-- title:
--   Compact Torus Quotient Measure
-- statement:
--   Definitions and structural lemmas for Compact Torus Quotient Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactTorusQuotientMeasure.lean

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk


set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
namespace GlobalTheory.TwoSidedInv
end GlobalTheory.TwoSidedInv
namespace GlobalTheory.TwoSidedInv
def parabolic {G T : Type} [Group G] [CommGroup T] (Q : Subgroup G) (m : T →* G)
    (hn : ∀ t, ∀ q ∈ Q, (m t)⁻¹ * q * m t ∈ Q) : Subgroup G where
  carrier := {x | ∃ q ∈ Q, ∃ t, x = q * m t}
  one_mem' := ⟨1, Q.one_mem, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨q, hq, t, rfl⟩ ⟨q', hq', t', rfl⟩
    refine ⟨q * (m t * q' * (m t)⁻¹), Q.mul_mem hq ?_, t * t', ?_⟩
    · have := hn t⁻¹ q' hq'
      simpa [map_inv] using this
    · simp [map_mul, mul_assoc]
  inv_mem' := by
    rintro _ ⟨q, hq, t, rfl⟩
    refine ⟨(m t)⁻¹ * q⁻¹ * m t, hn t _ (Q.inv_mem hq), t⁻¹, ?_⟩
    simp [map_inv, mul_assoc]
@[reducible] def twoSidedAction {G K : Type} [Group G] [Group K] (P : Subgroup G) (κ : K →* G) :
    MulAction (P × K) G where
  smul h x := (h.1 : G) * x * (κ h.2)⁻¹
  one_smul x := by
    show ((1 : P) : G) * x * (κ 1)⁻¹ = x
    simp
  mul_smul a b x := by
    show ((a.1 * b.1 : P) : G) * x * (κ (a.2 * b.2))⁻¹ = (a.1 : G) * ((b.1 : G) * x * (κ b.2)⁻¹) * (κ a.2)⁻¹
    simp only [Subgroup.coe_mul, map_mul, mul_inv_rev, mul_assoc]
end GlobalTheory.TwoSidedInv


