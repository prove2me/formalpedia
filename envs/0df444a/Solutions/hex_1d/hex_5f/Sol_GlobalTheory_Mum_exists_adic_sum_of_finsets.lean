-- Prove2me | solution 1 for GlobalTheory.Mum.exists_adic_sum_of_finsets
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:30:57.162295+00:00
-- url     : https://prove2.me/submissions/5cd8eef9-892b-44ca-a98b-6e51da04e40e

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_b9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumFieldOfCoeffTendstoZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
theorem _root_.solution {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    {Ix : Type} (c : Ix → R) (S : ℕ → Finset Ix) (hmono : Monotone S)
    (hS : ∀ n i, i ∉ S n → c i ∈ I ^ n) :
    ∃ a : R, ∀ n, ∀ T : Finset Ix, S n ⊆ T → a - ∑ i ∈ T, c i ∈ I ^ n := by
  classical
  have hsub : ∀ n (T : Finset Ix), S n ⊆ T → ∑ i ∈ T, c i - ∑ i ∈ S n, c i ∈ I ^ n := by
    intro n T hT
    rw [← Finset.sum_sdiff hT, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun i hi => hS n i (Finset.mem_sdiff.mp hi).2
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (M := R) (fun n => ∑ i ∈ S n, c i) (fun {m n} hmn => by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    have h0 := hsub m (S n) (hmono hmn)
    rw [← neg_sub]; exact neg_mem h0)
  refine ⟨L, fun n T hT => ?_⟩
  have h1 := SModEq.sub_mem.mp (hL n)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h1
  have h2 := hsub n T hT
  have h3 : L - ∑ i ∈ T, c i = -((∑ i ∈ S n, c i - L) + (∑ i ∈ T, c i - ∑ i ∈ S n, c i)) := by ring
  rw [h3]; exact neg_mem (add_mem h1 h2)
