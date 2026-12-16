-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P35.positiveErrorLimit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:22:54.294463+00:00
-- url     : https://prove2.me/submissions/456ddada-3f96-42ec-a82b-f6a4f3aaef44
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_28.hex_78.Def_QAlgorithms_Papers_Independent_Bridge50_P35
import Theorems.hex_27.hex_47.Thm_QAlgorithms_Papers_Independent_Bridge50_P35_prettyStrongConverse

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open Filter
open QAlgorithms.Papers.Independent.Dependency50.P48 (cqPower)
open QAlgorithms.Papers.Independent.Information100.P56 (PrivateCode)
open QAlgorithms.Papers.Independent.Information100.P67
  (purifiedDistance idealClassicalKey)
open QAlgorithms.Papers.Independent.Bridge50.P35

attribute [local instance] Classical.propDecidable

variable {X B E : Type*}
variable [Fintype X] [DecidableEq X]
variable [Fintype B] [DecidableEq B]
variable [Fintype E] [DecidableEq E]

theorem solution [Nonempty X] [Nonempty B] [Nonempty E]
    (W : CqqChannel X B E) (hW : W.IsDegraded)
    (epsilon delta : ℝ) (he : 0 < epsilon) (hd : 0 < delta)
    (hslack : epsilon + 2 * delta < 1) :
    Tendsto (fun n : ℕ => cqqBlockRate W n epsilon delta) atTop
      (nhds (cqqPrivateCapacity W)) := by
  classical
  let s : ℝ := 1 - epsilon - 2 * delta
  have hs : 0 < s := by
    dsimp only [s]
    linarith
  have hsone : s ≤ 1 := by
    dsimp only [s]
    nlinarith
  obtain ⟨c, hcpos, n0, hn0, hbound⟩ :=
    prettyStrongConverse (X := X) (B := B) (E := E) W hW s hs hsone
  have hinf : cqqPrivateCapacity W ≤
      Filter.liminf (fun n : ℕ => cqqBlockRate W n epsilon delta) atTop := by
    dsimp only [cqqPrivateCapacity]
    refine iInf_le_of_le epsilon ?_
    refine iInf_le_of_le he ?_
    refine iInf_le_of_le delta ?_
    refine iInf_le_of_le hd ?_
    exact le_rfl
  let err : ℕ → ℝ := fun n =>
    c * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / (n : ℝ)
  have herr_t : Tendsto err atTop (nhds 0) := by
    have hlogR : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (nhds 0) := by
      simpa using (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) (a := 1)
        (c := 0) (n := 1) one_ne_zero)
    have hlogN : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (n : ℝ)) atTop
        (nhds 0) := hlogR.comp tendsto_natCast_atTop_atTop
    have hsqrtN : Tendsto
        (fun n : ℕ => Real.sqrt (Real.logb 2 (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa [Real.sqrt_zero] using hlogN.sqrt
    have hsqrtMul : Tendsto
        (fun n : ℕ => c * Real.sqrt (Real.logb 2 (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using hsqrtN.const_mul c
    refine hsqrtMul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_eq : Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / (n : ℝ) =
        Real.sqrt (Real.logb 2 (n : ℝ) / (n : ℝ)) := by
      calc
        Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) / (n : ℝ)
            = (Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ))) / (n : ℝ) := by
              rw [Real.sqrt_mul hnpos.le]
        _ = Real.sqrt (Real.logb 2 (n : ℝ)) / Real.sqrt (n : ℝ) := by
              have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos_of_pos hnpos).ne'
              field_simp [hsn]
              rw [Real.sq_sqrt hnpos.le]
              ring
        _ = Real.sqrt (Real.logb 2 (n : ℝ) / (n : ℝ)) := by
              rw [Real.sqrt_div' _ hnpos.le]
    simp only [err, div_eq_mul_inv, mul_assoc]
    change c * Real.sqrt (Real.logb 2 (n : ℝ) / (n : ℝ)) =
      c * (Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) * (n : ℝ)⁻¹)
    rw [← hsqrt_eq]
    ring
  have hves : Tendsto
      (fun n : ℕ => cqqPrivateCapacity W + (err n : EReal)) atTop
      (nhds (cqqPrivateCapacity W)) := by
    have hcoe : Tendsto (fun n : ℕ => (err n : EReal)) atTop (nhds (0 : EReal)) := by
      have h := (EReal.tendsto_coe).2 herr_t
      simpa using h
    have hpair : Tendsto
        (fun n : ℕ => Prod.mk (cqqPrivateCapacity W) (err n : EReal)) atTop
        (nhds (Prod.mk (cqqPrivateCapacity W) (0 : EReal))) := by
      exact tendsto_const_nhds.prodMk_nhds hcoe
    have hcont : ContinuousAt
        (fun p : EReal × EReal => p.1 + p.2)
        (Prod.mk (cqqPrivateCapacity W) (0 : EReal)) := by
      apply EReal.continuousAt_add
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
    have hcomp := hcont.tendsto.comp hpair
    simpa [Function.comp_def] using hcomp
  have hev : ∀ᶠ n : ℕ in atTop,
      cqqBlockRate W n epsilon delta ≤
        cqqPrivateCapacity W + (err n : EReal) := by
    filter_upwards [eventually_ge_atTop (max n0 2)] with n hn
    have hn0le : n0 ≤ n := le_trans (le_max_left n0 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hnposN : 0 < n := by omega
    have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnposN
    have hb := hbound n hn0le epsilon delta he.le hd.le (by rfl)
    have hblock : cqqBlockRate W n epsilon delta =
        ((n : ℝ)⁻¹ : EReal) * logMessageNumber W n epsilon delta := by
      unfold cqqBlockRate
      rw [if_neg (by omega)]
    have hA_nonneg : (0 : EReal) ≤ ((n : ℝ)⁻¹ : EReal) := by
      exact EReal.coe_nonneg.mpr (inv_nonneg.mpr hnposR.le)
    have hmul := mul_le_mul_of_nonneg_left hb hA_nonneg
    have hleft : ((n : ℝ)⁻¹ : EReal) * logMessageNumber W n epsilon delta =
        cqqBlockRate W n epsilon delta := by rw [hblock]
    have hright : ((n : ℝ)⁻¹ : EReal) *
        ((n : EReal) * cqqPrivateCapacity W +
          (c * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) : EReal)) =
        cqqPrivateCapacity W + (err n : EReal) := by
      have hnEReal : (n : EReal) = ((n : ℝ) : EReal) := by simp
      have hcoemul : ((n : ℝ)⁻¹ : EReal) * ((n : EReal) * cqqPrivateCapacity W) =
          cqqPrivateCapacity W := by
        rw [hnEReal]
        have hnnE : ((n : ℝ) : EReal)⁻¹ * ((n : ℝ) : EReal) = (1 : EReal) := by
          rw [← EReal.coe_inv, ← EReal.coe_mul]
          have hnn : (n : ℝ)⁻¹ * (n : ℝ) = 1 := by field_simp [hnposR.ne']
          rw [hnn]
          simp
        rw [← mul_assoc, hnnE, one_mul]
      have hterm2 : ((n : ℝ)⁻¹ : EReal) *
          ((c : EReal) * (Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) : EReal)) =
          (err n : EReal) := by
        rw [← EReal.coe_inv ((n : ℝ))]
        rw [← EReal.coe_mul]
        rw [← EReal.coe_mul]
        congr 1
        simp only [err, div_eq_mul_inv, mul_assoc]
        ring
      calc
        ((n : ℝ)⁻¹ : EReal) *
            ((n : EReal) * cqqPrivateCapacity W +
              ((c : EReal) * (Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) : EReal)))
            = ((n : ℝ)⁻¹ : EReal) * ((n : EReal) * cqqPrivateCapacity W) +
              ((n : ℝ)⁻¹ : EReal) *
                ((c : EReal) * (Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) : EReal)) := by
              exact EReal.left_distrib_of_nonneg_of_ne_top hA_nonneg
                (EReal.coe_ne_top _) _ _
        _ = cqqPrivateCapacity W + (err n : EReal) := by
              rw [hcoemul, hterm2]
    calc
      cqqBlockRate W n epsilon delta
          = ((n : ℝ)⁻¹ : EReal) * logMessageNumber W n epsilon delta := hblock
      _ ≤ ((n : ℝ)⁻¹ : EReal) *
            ((n : EReal) * cqqPrivateCapacity W +
              ((c : EReal) * (Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) : EReal))) := hmul
      _ = cqqPrivateCapacity W + (err n : EReal) := hright
  refine tendsto_of_le_liminf_of_limsup_le hinf ?_ ?_ ?_
  · -- limsup of block rates is at most the capacity via the eventual upper bound
    have hlimsup_le : Filter.limsup
        (fun n : ℕ => cqqBlockRate W n epsilon delta) atTop ≤
        Filter.limsup
          (fun n : ℕ => cqqPrivateCapacity W + (err n : EReal)) atTop :=
      Filter.limsup_le_limsup hev
    have hlimsup_ves : Filter.limsup
        (fun n : ℕ => cqqPrivateCapacity W + (err n : EReal)) atTop =
        cqqPrivateCapacity W :=
      hves.limsup_eq
    rw [← hlimsup_ves]
    exact hlimsup_le
  · -- boundedness above
    have herr_lt_one : ∀ᶠ n : ℕ in atTop, err n < 1 :=
      herr_t.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    apply isBoundedUnder_of_eventually_le (a := cqqPrivateCapacity W + (1 : EReal))
    filter_upwards [hev, herr_lt_one] with n hn hlt
    calc
      cqqBlockRate W n epsilon delta
          ≤ cqqPrivateCapacity W + (err n : EReal) := hn
      _ ≤ cqqPrivateCapacity W + (1 : EReal) := by
            exact add_le_add (le_refl _) (EReal.coe_le_coe_iff.mpr hlt.le)
  · -- boundedness below holds trivially because EReal has a bottom element
    exact isBoundedUnder_of_eventually_ge (a := (⊥ : EReal))
      (Eventually.of_forall fun _ => bot_le)

end
