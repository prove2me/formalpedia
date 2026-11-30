-- Prove2me | solution 1 for Erdos274.Step4Closure.prod_le_piBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:44.981885+00:00
-- url     : https://prove2.me/submissions/20223ff5-ad6a-408f-8d36-6b0eb85a4a35

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Theorems.hex_05.hex_26.Thm_Erdos274_PrimeOrder_piBelow_def
public import Theorems.hex_73.hex_a7.Thm_Erdos274_mertensProd_le_of_subset


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v
namespace Erdos274.Step4Closure
theorem _root_.solution {p : ℕ} (hp : p.Prime) {Q : Finset ℕ}
    (hQ : ∀ x ∈ Q, x.Prime ∧ x ≤ p) :
    ∏ x ∈ Q, (1 - (x : ℝ)⁻¹)⁻¹ ≤ (piBelow p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hsub : Q ⊆ insert p p.primesBelow := by
    intro x hx
    obtain ⟨hxp, hle⟩ := hQ x hx
    rcases hle.lt_or_eq with hlt | rfl
    · exact Finset.mem_insert_of_mem (Nat.mem_primesBelow.mpr ⟨hlt, hxp⟩)
    · exact Finset.mem_insert_self _ _
  have hprime : ∀ x ∈ insert p p.primesBelow, x.Prime := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · exact Nat.prime_of_mem_primesBelow hx
  have hle : ((mertensProd Q : ℚ) : ℝ) ≤ ((mertensProd (insert p p.primesBelow) : ℚ) : ℝ) :=
    Rat.cast_le.mpr (mertensProd_le_of_subset hprime hsub)
  have hnot : p ∉ p.primesBelow := fun h ↦ lt_irrefl p (Nat.lt_of_mem_primesBelow h)
  have hL : ∏ x ∈ Q, (1 - (x : ℝ)⁻¹)⁻¹ = ((mertensProd Q : ℚ) : ℝ) := by
    rw [mertensProd, Rat.cast_prod]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hx1 : (1 : ℝ) < x := by exact_mod_cast (hQ x hx).1.one_lt
    push_cast
    field_simp
  have hR : ((mertensProd (insert p p.primesBelow) : ℚ) : ℝ) =
      (piBelow p : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [mertensProd, Finset.prod_insert hnot, piBelow_def, mertensProd]
    push_cast
    ring
  rw [hL, ← hR]
  exact hle
end Erdos274.Step4Closure
