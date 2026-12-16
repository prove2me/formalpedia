-- Prove2me | solution 2 for GlobalTheory.Poinc.dichQuadBound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:26:19.338403+00:00
-- url     : https://prove2.me/submissions/03fb7ce3-115b-4589-88c0-8b0b9b7da52b

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_bf.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSqMulPowLeProdBilinFormLatticeBasisStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruentTupleUnimodularImageOrLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc
theorem _root_.solution {X : Type} [AddCommGroup X] (β : LinearMap.BilinForm ℤ X) (hs : ∀ x y, β x y = β y x)
    (hp : ∀ y, 0 ≤ β y y) {ι : Type} [Fintype ι] (c : ι → ℤ) (μ : ι → X) :
    β (∑ i, c i • μ i) (∑ i, c i • μ i) ≤ ((Fintype.card ι : ℤ) * ∑ i, c i ^ 2) * ∑ i, β (μ i) (μ i) := by
  set x : ι → X := fun i => c i • μ i with hxdef
  show β (∑ i, x i) (∑ i, x i) ≤ _
  have hsum : β (∑ i, x i) (∑ i, x i) = ∑ i, ∑ j, β (x i) (x j) := by
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  have hpair : ∀ i j, 2 * β (x i) (x j) ≤ β (x i) (x i) + β (x j) (x j) := by
    intro i j
    have := hp (x i - x j)
    simp only [map_sub, LinearMap.sub_apply] at this
    rw [hs (x j) (x i)] at this
    linarith
  have h2 : ∑ i, ∑ j, 2 * β (x i) (x j) ≤ ∑ i, ∑ j, (β (x i) (x i) + β (x j) (x j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  have h3 : ∑ i, ∑ j, (β (x i) (x i) + β (x j) (x j)) = 2 * ((Fintype.card ι : ℤ) * ∑ i, β (x i) (x i)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]; ring
  have h4 : ∑ i, ∑ j, 2 * β (x i) (x j) = 2 * ∑ i, ∑ j, β (x i) (x j) := by
    simp only [Finset.mul_sum]
  have hxi : ∀ i, β (x i) (x i) ≤ (∑ j, c j ^ 2) * β (μ i) (μ i) := by
    intro i
    simp only [hxdef, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hc := Finset.single_le_sum (f := fun j => c j ^ 2) (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    have hμ := hp (μ i)
    nlinarith [mul_le_mul_of_nonneg_right hc hμ]
  have hcard : (0 : ℤ) ≤ Fintype.card ι := by positivity
  calc β (∑ i, x i) (∑ i, x i) = ∑ i, ∑ j, β (x i) (x j) := hsum
    _ ≤ (Fintype.card ι : ℤ) * ∑ i, β (x i) (x i) := by linarith
    _ ≤ (Fintype.card ι : ℤ) * ∑ i, (∑ j, c j ^ 2) * β (μ i) (μ i) := by
        gcongr with i; exact hxi i
    _ = _ := by rw [← Finset.mul_sum]; ring
