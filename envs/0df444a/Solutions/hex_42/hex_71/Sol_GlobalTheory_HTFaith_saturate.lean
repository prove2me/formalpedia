-- Prove2me | solution 1 for GlobalTheory.HTFaith.saturate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:04.964128+00:00
-- url     : https://prove2.me/submissions/cb75f038-a9e3-4f2a-9015-02a1295b4c90

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct
open GlobalTheory GlobalTheory.HTFaith
namespace GlobalTheory.HTFaith
theorem _root_.solution (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (x : M) (hx : x ≠ 0) :
    ∃ k : ℕ, ∃ x' : M, x = ((p : ℤ) ^ k) • x' ∧ ¬ ∃ u : M, x' = (p : ℤ) • u := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  let N : M → ℕ := fun x => ∑ i, (b.repr x i).natAbs
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hNpos : ∀ u : M, u ≠ 0 → 0 < N u := by
    intro u hu
    by_contra h
    push_neg at h
    apply hu
    have h0 : ∀ i, b.repr u i = 0 := fun i =>
      Int.natAbs_eq_zero.1 (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans h))
    exact b.repr.injective (by ext i; simp [h0 i])
  have hNs : ∀ u : M, N ((p : ℤ) • u) = p * N u := by
    intro u
    simp only [N, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Finset.mul_sum]
  induction hN : N x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases h : ∃ u, x = (p : ℤ) • u
  · obtain ⟨u, rfl⟩ := h
    have hu : u ≠ 0 := by rintro rfl; simp at hx
    have hlt : N u < n := by
      rw [← hN, hNs]
      have := hNpos u hu
      nlinarith
    obtain ⟨k, x', hk, h'⟩ := ih _ hlt u hu rfl
    exact ⟨k + 1, x', by rw [hk, smul_smul, pow_succ'], h'⟩
  · exact ⟨0, x, by simp, h⟩
end GlobalTheory.HTFaith
