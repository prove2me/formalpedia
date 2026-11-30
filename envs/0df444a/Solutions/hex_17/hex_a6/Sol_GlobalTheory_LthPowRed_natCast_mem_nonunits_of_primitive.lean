-- Prove2me | solution 1 for GlobalTheory.LthPowRed.natCast_mem_nonunits_of_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:46:50.568797+00:00
-- url     : https://prove2.me/submissions/04833f4c-3259-4951-8f06-6b51f2ee9f50

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial
namespace GlobalTheory.LthPowRed
theorem _root_.solution {F : Type} [Field F] (V : ValuationSubring F) {l : ℕ}
    (hl : 1 < l) {ζ : F} (hζ : IsPrimitiveRoot ζ l) (hV : ζ - 1 ∈ V.nonunits) :
    (l : F) ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hV ⊢
  have hζV : ζ ∈ V := by
    have h1 : ζ - 1 ∈ V := (V.valuation_le_one_iff _).1 (le_of_lt hV)
    have : ζ = (ζ - 1) + 1 := by ring
    rw [this]; exact add_mem h1 V.one_mem
  have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := hζ.geom_sum_eq_zero hl
  have hl' : (l : F) = ∑ i ∈ Finset.range l, (1 - ζ ^ i) := by
    rw [Finset.sum_sub_distrib, hsum]; simp
  rw [hl']
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  have hg : (∑ j ∈ Finset.range i, ζ ^ j) * (ζ - 1) = ζ ^ i - 1 := geom_sum_mul ζ i
  have hgV : V.valuation (∑ j ∈ Finset.range i, ζ ^ j) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (Subring.sum_mem _ fun j _ => V.pow_mem hζV j)
  rw [← neg_sub, Valuation.map_neg, ← hg, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hgV) hV
end GlobalTheory.LthPowRed
