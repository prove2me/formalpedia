-- Prove2me | solution 1 for Hadamard.General.tprod_sigma_weierstrass_E_eq_tprod_pow_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:21:50.430692+00:00
-- url     : https://prove2.me/submissions/343ca43e-876d-47ab-a37a-3b79c6fec085

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
import Theorems.hex_46.hex_74.Thm_Hadamard_OrderOne_multipliable_weierstrass_E_of_summable_inv_norm_pow


set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General
namespace Hadamard.General
theorem _root_.solution
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (s / z j.1)) =
      ∏' i : ι, weierstrass_E p (s / z i) ^ m i := by
  classical
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  -- Summability on the sigma type: `∑_{(i,k)} 1/‖z i‖^(p+1) = ∑_i (m i)/‖z i‖^(p+1)`.
  have hsum_sigma :
      Summable (fun j : Σ i : ι, Fin (m i) =>
        (1 : ℝ) / ‖z j.1‖ ^ (p + 1)) := by
    have hnonneg : ∀ j : Σ i : ι, Fin (m i),
        0 ≤ (1 : ℝ) / ‖z j.1‖ ^ (p + 1) := by
      intro j; positivity
    refine (summable_sigma_of_nonneg hnonneg).2 ?_
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    refine hsum.congr (fun i => ?_)
    have heq :
        (fun b : Fin (m i) => (1 : ℝ) / ‖z (⟨i, b⟩ : Σ i : ι, Fin (m i)).1‖ ^ (p + 1))
          = (fun _ : Fin (m i) => (1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
      funext b; rfl
    rw [tsum_fintype, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div]
  -- Multipliability on the sigma type via the library lemma.
  have hmul :
      Multipliable (fun j : Σ i : ι, Fin (m i) => weierstrass_E p (s / z j.1)) :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma s
  -- Each fiber is a finite product, hence trivially multipliable.
  have hmul_inner :
      ∀ i : ι, Multipliable
        (fun k : Fin (m i) => weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    fun _ => Multipliable.of_finite
  -- Sigma → iterated. Use `tprod_sigma'` (explicit fiber multipliability) rather
  -- than `hmul.tprod_sigma`, which triggers a whnf timeout.
  have hsigma :
      (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (s / z j.1)) =
        ∏' (i : ι) (k : Fin (m i)),
          weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1) :=
    Multipliable.tprod_sigma' hmul_inner hmul
  rw [hsigma]
  refine tprod_congr (fun i => ?_)
  -- Inner tprod: reduce `⟨i, k⟩.1` to `i`, then constant product.
  have hconst :
      (fun k : Fin (m i) => weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1))
        = (fun _ : Fin (m i) => weierstrass_E p (s / z i)) := by
    funext k; rfl
  rw [hconst, tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end Hadamard.General
