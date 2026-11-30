-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:11:56.928296+00:00
-- url     : https://prove2.me/submissions/3c7fbc6c-4a0a-47ba-9533-0fd0399ab130

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_f9.hex_6c.Thm_GlobalTheory_ValCount_vord_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (V : ValuationSubring L) [IsDiscreteValuationRing V] {x : L} (h0 : x ≠ 0) (hx : x ∈ V.nonunits) :
    0 < vord V x := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : V, a ∈ maximalIdeal V ∧ (a : L) = x := by
    have h := V.nonunits_subset hx
    exact ⟨⟨x, h⟩, V.coe_mem_nonunits_iff.1 hx, rfl⟩
  have ha0 : a ≠ 0 := by simpa using h0
  rw [vord_coe V ha0]
  have h1 := mt IsDiscreteValuationRing.addVal_eq_zero_iff.1 ha
  have h2 := mt IsDiscreteValuationRing.addVal_eq_top_iff.1 ha0
  exact_mod_cast Nat.pos_of_ne_zero (by simp [ENat.toNat_eq_zero, h1, h2])
end GlobalTheory.ValCount
