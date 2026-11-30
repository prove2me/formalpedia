-- Prove2me | solution 1 for Auto.aux_reductionDecay_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:32.230628+00:00
-- url     : https://prove2.me/submissions/7c36b006-ad20-4044-b3f1-5cbb5236ba46

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (h : ℕ) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) ∧
    Real.rpow 2 (-((h : ℝ) / 12)) *
      (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
        ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) ≤
      (2 : ℝ) ^ (18 : ℕ) := by
  have hqM : Real.rpow 2 (-(1 / 6 : ℝ)) ≤ (9 / 10 : ℝ) := by
    apply (pow_le_pow_iff_left₀
      (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)).mp
    calc
      (Real.rpow 2 (-(1 / 6 : ℝ))) ^ (6 : ℕ) = Real.rpow 2 (-1 : ℝ) := by
        convert
          (Real.rpow_mul_natCast (x := (2 : ℝ)) (by norm_num) (-(1 / 6 : ℝ)) 6).symm
          using 1 <;>
          norm_num
      _ = (1 / 2 : ℝ) := by
        norm_num [Real.rpow_neg]
      _ ≤ (9 / 10 : ℝ) ^ (6 : ℕ) := by norm_num
  have hqH : Real.rpow 2 (-(1 / 12 : ℝ)) ≤ (19 / 20 : ℝ) := by
    apply (pow_le_pow_iff_left₀
      (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (12 : ℕ) ≠ 0)).mp
    calc
      (Real.rpow 2 (-(1 / 12 : ℝ))) ^ (12 : ℕ) = Real.rpow 2 (-1 : ℝ) := by
        convert
          (Real.rpow_mul_natCast (x := (2 : ℝ)) (by norm_num) (-(1 / 12 : ℝ)) 12).symm
          using 1 <;>
          norm_num
      _ = (1 / 2 : ℝ) := by
        norm_num [Real.rpow_neg]
      _ ≤ (19 / 20 : ℝ) ^ (12 : ℕ) := by norm_num
  let rH : ℝ := 19 / 20
  let rM : ℝ := 9 / 10
  let H : ℝ := (h : ℝ) + 1
  let f0 : ℕ → ℝ := fun a => rM ^ a
  let f2 : ℕ → ℝ := fun a => ((a : ℝ) + 1) ^ (2 : ℕ) * rM ^ a
  let F : (Fin 2 → ℕ) → ℝ := fun m =>
    3 * (H ^ (2 : ℕ) * (f0 (m 0) * f0 (m 1)) +
      (f2 (m 0) * f0 (m 1) + f0 (m 0) * f2 (m 1)))
  have hrHnonneg : 0 ≤ rH := by
    dsimp [rH]
    norm_num
  have hrMnonneg : 0 ≤ rM := by
    dsimp [rM]
    norm_num
  have hrMnorm : ‖rM‖ < 1 := by
    dsimp [rM]
    norm_num [Real.norm_eq_abs]
  have hqHpow : Real.rpow 2 (-((h : ℝ) / 12)) =
      (Real.rpow 2 (-(1 / 12 : ℝ))) ^ h := by
    calc
      Real.rpow 2 (-((h : ℝ) / 12)) =
          Real.rpow 2 (-(1 / 12 : ℝ) * (h : ℝ)) := by
            congr 1
            ring
      _ = (Real.rpow 2 (-(1 / 12 : ℝ))) ^ h :=
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) _ h
  have hqHle : Real.rpow 2 (-((h : ℝ) / 12)) ≤ rH ^ h := by
    rw [hqHpow]
    apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
    dsimp [rH]
    exact hqH
  have hweight (m : Fin 2 → ℕ) : gaussianExpansionWeight m =
      (Real.rpow 2 (-(1 / 6 : ℝ))) ^ (m 0 + m 1) := by
    unfold gaussianExpansionWeight
    calc
      Real.rpow 2 (-((m 0 + m 1 : ℕ) : ℝ) / 6) =
          Real.rpow 2 (-(1 / 6 : ℝ) * ((m 0 + m 1 : ℕ) : ℝ)) := by
            congr 1
            ring
      _ = (Real.rpow 2 (-(1 / 6 : ℝ))) ^ (m 0 + m 1) :=
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) _ _
  have hweightle (m : Fin 2 → ℕ) : gaussianExpansionWeight m ≤ rM ^ (m 0 + m 1) := by
    rw [hweight]
    apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
    dsimp [rM]
    exact hqM
  have hf0 : Summable f0 := by
    dsimp [f0]
    exact summable_geometric_of_norm_lt_one hrMnorm
  have hchoose1 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hrMnorm
  have hchoose2 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hrMnorm
  have hchoose := (hchoose2.mul_left (2 : ℝ)).sub hchoose1
  have hf2 : Summable f2 := by
    apply hchoose.summable.congr
    intro a
    dsimp [f2]
    norm_num [Nat.cast_choose_two]
    ring
  have hf0nonneg (a : ℕ) : 0 ≤ f0 a := by
    exact pow_nonneg hrMnonneg _
  have hf2nonneg (a : ℕ) : 0 ≤ f2 a := by
    exact mul_nonneg (sq_nonneg _) (pow_nonneg hrMnonneg _)
  have h00 : Summable (fun m : Fin 2 → ℕ => f0 (m 0) * f0 (m 1)) :=
    aux_summable_finTwo_product hf0nonneg hf0nonneg hf0 hf0
  have h20 : Summable (fun m : Fin 2 → ℕ => f2 (m 0) * f0 (m 1)) :=
    aux_summable_finTwo_product hf2nonneg hf0nonneg hf2 hf0
  have h02 : Summable (fun m : Fin 2 → ℕ => f0 (m 0) * f2 (m 1)) :=
    aux_summable_finTwo_product hf0nonneg hf2nonneg hf0 hf2
  have hproduct (g k : ℕ → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hk0 : ∀ a, 0 ≤ k a)
      (hg : Summable g) (hk : Summable k) :
      (∑' m : Fin 2 → ℕ, g (m 0) * k (m 1)) =
        (∑' a : ℕ, g a) * (∑' a : ℕ, k a) := by
    have hprod : Summable (fun m : Fin 2 → ℕ => g (m 0) * k (m 1)) :=
      aux_summable_finTwo_product hg0 hk0 hg hk
    have hprodPair : Summable (fun z : ℕ × ℕ => g z.1 * k z.2) := by
      refine (aux_finTwoNatEquivProd.symm.summable_iff
        (f := fun m : Fin 2 → ℕ => g (m 0) * k (m 1))).mpr hprod
    calc
      (∑' m : Fin 2 → ℕ, g (m 0) * k (m 1)) =
          ∑' z : ℕ × ℕ, g z.1 * k z.2 :=
        (aux_finTwoNatEquivProd.symm.tsum_eq
          (fun m : Fin 2 → ℕ => g (m 0) * k (m 1))).symm
      _ = (∑' a : ℕ, g a) * (∑' a : ℕ, k a) :=
        (hg.tsum_mul_tsum hk hprodPair).symm
  have hf0tsum : (∑' a : ℕ, f0 a) = 10 := by
    dsimp [f0]
    rw [tsum_geometric_of_norm_lt_one hrMnorm]
    dsimp [rM]
    norm_num
  have hf2tsum : (∑' a : ℕ, f2 a) = 1900 := by
    calc
      (∑' a : ℕ, f2 a) =
          2 * (1 / (1 - rM) ^ (2 + 1)) - 1 / (1 - rM) ^ (1 + 1) := by
        rw [← hchoose.tsum_eq]
        apply tsum_congr
        intro a
        dsimp [f2]
        norm_num [Nat.cast_choose_two]
        ring
      _ = 1900 := by
        dsimp [rM]
        norm_num
  have h00tsum : (∑' m : Fin 2 → ℕ, f0 (m 0) * f0 (m 1)) = 100 := by
    rw [hproduct f0 f0 hf0nonneg hf0nonneg hf0 hf0, hf0tsum]
    norm_num
  have h20tsum : (∑' m : Fin 2 → ℕ, f2 (m 0) * f0 (m 1)) = 1900 * 10 := by
    rw [hproduct f2 f0 hf2nonneg hf0nonneg hf2 hf0, hf2tsum, hf0tsum]
  have h02tsum : (∑' m : Fin 2 → ℕ, f0 (m 0) * f2 (m 1)) = 10 * 1900 := by
    rw [hproduct f0 f2 hf0nonneg hf2nonneg hf0 hf2, hf0tsum, hf2tsum]
  have hF : Summable F := by
    dsimp [F]
    exact Summable.mul_left 3 ((h00.mul_left (H ^ (2 : ℕ))).add (h20.add h02))
  have hFtsum : (∑' m : Fin 2 → ℕ, F m) = 300 * H ^ (2 : ℕ) + 114000 := by
    change (∑' m : Fin 2 → ℕ,
      3 * (H ^ (2 : ℕ) * (f0 (m 0) * f0 (m 1)) +
        (f2 (m 0) * f0 (m 1) + f0 (m 0) * f2 (m 1)))) = _
    rw [tsum_mul_left]
    rw [Summable.tsum_add (h00.mul_left _) (h20.add h02)]
    rw [Summable.tsum_add h20 h02]
    rw [tsum_mul_left]
    rw [h00tsum, h20tsum, h02tsum]
    ring
  have hsquare (m : Fin 2 → ℕ) :
      (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) ≤
        3 * (H ^ (2 : ℕ) + ((m 0 : ℝ) + 1) ^ (2 : ℕ) +
          ((m 1 : ℝ) + 1) ^ (2 : ℕ)) := by
    have h0 : 0 ≤ (m 0 : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (m 1 : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg (H - (m 0 : ℝ)), sq_nonneg (H - (m 1 : ℝ)),
      sq_nonneg ((m 0 : ℝ) - (m 1 : ℝ))]
  have hpoint (m : Fin 2 → ℕ) : gaussianExpansionWeight m *
      (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) ≤ F m := by
    calc
      gaussianExpansionWeight m *
          (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) ≤
          rM ^ (m 0 + m 1) *
            (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right (hweightle m) (sq_nonneg _)
      _ ≤ rM ^ (m 0 + m 1) *
          (3 * (H ^ (2 : ℕ) + ((m 0 : ℝ) + 1) ^ (2 : ℕ) +
            ((m 1 : ℝ) + 1) ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left (hsquare m) (pow_nonneg hrMnonneg _)
      _ = F m := by
        rw [pow_add]
        dsimp [F, f0, f2]
        ring
  have hsource : Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) :=
    Summable.of_nonneg_of_le (fun m =>
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)) hpoint hF
  have hsum : (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
      (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) ≤
      300 * H ^ (2 : ℕ) + 114000 := by
    calc
      (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) ≤ ∑' m : Fin 2 → ℕ, F m :=
        Summable.tsum_le_tsum hpoint hsource hF
      _ = 300 * H ^ (2 : ℕ) + 114000 := hFtsum
  have hstep (k : ℕ) : rH * (300 * ((k : ℝ) + 2) ^ (2 : ℕ) + 114000) ≤
      300 * ((k : ℝ) + 1) ^ (2 : ℕ) + 114000 := by
    dsimp [rH]
    nlinarith [sq_nonneg ((k : ℝ) - 18)]
  have hpoly : ∀ k : ℕ,
      rH ^ k * (300 * ((k : ℝ) + 1) ^ (2 : ℕ) + 114000) ≤ 114300 := by
    intro k
    induction k with
    | zero =>
        dsimp [rH]
        norm_num
    | succ k ih =>
        change rH ^ Nat.succ k *
          (300 * (((Nat.succ k : ℕ) : ℝ) + 1) ^ (2 : ℕ) + 114000) ≤ 114300
        calc
          rH ^ (Nat.succ k) *
              (300 * (((Nat.succ k : ℕ) : ℝ) + 1) ^ (2 : ℕ) + 114000) =
              rH ^ k * (rH * (300 * ((k : ℝ) + 2) ^ (2 : ℕ) + 114000)) := by
                simp only [pow_succ, Nat.cast_succ]
                ring
          _ ≤ rH ^ k * (300 * ((k : ℝ) + 1) ^ (2 : ℕ) + 114000) :=
            mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg hrHnonneg _)
          _ ≤ 114300 := ih
  have hsum_mul : rH ^ h *
      (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
        (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) ≤
      rH ^ h * (300 * H ^ (2 : ℕ) + 114000) :=
    mul_le_mul_of_nonneg_left hsum (pow_nonneg hrHnonneg _)
  refine ⟨?_, ?_⟩
  · simpa [H] using hsource
  calc
    Real.rpow 2 (-((h : ℝ) / 12)) *
        (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) =
        Real.rpow 2 (-((h : ℝ) / 12)) *
          (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
            (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) := by
          simp [H]
    _ ≤ rH ^ h *
          (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
            (H + (m 0 : ℝ) + (m 1 : ℝ)) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_right hqHle (tsum_nonneg fun m =>
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _))
    _ ≤ rH ^ h * (300 * H ^ (2 : ℕ) + 114000) := hsum_mul
    _ = rH ^ h * (300 * ((h : ℝ) + 1) ^ (2 : ℕ) + 114000) := by rfl
    _ ≤ 114300 := hpoly h
    _ ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
end Auto
