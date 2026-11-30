-- Prove2me | solution 1 for Auto.aux_leftBumpOne_shortLong_finish_of_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:51:34.729474+00:00
-- url     : https://prove2.me/submissions/a9bcba42-14df-4633-8b78-1c6bf0451a08

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_57.hex_8e.Thm_Auto_aux_leftBumpOne_averageLp_enorm_sub
public import Theorems.hex_33.hex_ad.Thm_Auto_aux_leftBumpOne_kappa_card_le
public import Theorems.hex_14.hex_07.Thm_Auto_aux_leftBumpOne_energy_of_root_le
public import Theorems.hex_34.hex_1f.Thm_Auto_aux_leftBumpOne_long_variation_sq_le
public import Theorems.hex_e1.hex_29.Thm_Auto_shortlongJumps


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (B A : ℝ)
    (hBnonneg : 0 ≤ B) (hAnonneg : 0 ≤ A)
    (hA : aux_dyadicVariationBound A (fun x ↦ phi x) f.1)
    (hlocal : ∀ (J : ℕ), 0 < J → ∀ κ : Finset ℤ, κ.card ≤ J + 1 →
      ∑ k ∈ κ,
        (finiteVariationSeminorm
          (fun s : aux_dyadicInterval k ↦
            aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) :
    aux_variationBound (8 * B + 2 * A) (fun x ↦ phi x) f.1 := by
  unfold aux_variationBound
  intro J hJ t
  let a : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    aux_leftBumpOne_averageLp hn phi f
  obtain ⟨κ, hκ, hsplit⟩ :=
    (shortlongJumps a J 2 (by norm_num : (1 : ℝ) ≤ 2)).1 t.1 t.2.1.monotone t.2.2
  let S : ℝ≥0∞ := ∑ k ∈ κ,
    (finiteVariationSeminorm (fun s : aux_dyadicInterval k ↦ a s) 2 J) ^ (2 : ℝ)
  let V : ℝ≥0∞ := finiteVariationSeminorm
    (fun s : Set.range (fun k : ℤ ↦ (2 : ℝ) ^ k) ↦ a s) 2 J
  have henergy :
      (∑ j : Fin J,
        (‖a (t.1 j.succ) - a (t.1 j.castSucc)‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ≤
        8 * S + 2 * V ^ (2 : ℝ) := by
    exact aux_leftBumpOne_energy_of_root_le _ S V hsplit
  have hlocal' : S ≤ ENNReal.ofReal B *
      ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
    have hcard : κ.card ≤ J + 1 :=
      aux_leftBumpOne_kappa_card_le t.1 t.2.2 κ hκ
    dsimp [S, a]
    exact hlocal J hJ κ hcard
  have hlong' : V ^ (2 : ℝ) ≤
      ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
    dsimp [V, a]
    exact aux_leftBumpOne_long_variation_sq_le hn phi f J hJ A hA
  have htarget :
      8 * S + 2 * V ^ (2 : ℝ) ≤
        ENNReal.ofReal (8 * B + 2 * A) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
    calc
      8 * S + 2 * V ^ (2 : ℝ) ≤
          8 * (ENNReal.ofReal B * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) +
          2 * (ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)) := by
            gcongr
      _ = (8 * ENNReal.ofReal B + 2 * ENNReal.ofReal A) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by ring
      _ = ENNReal.ofReal (8 * B + 2 * A) *
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
        rw [ENNReal.ofReal_add]
        · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        · exact mul_nonneg (by norm_num) hBnonneg
        · exact mul_nonneg (by norm_num) hAnonneg
  have hjump : aux_jumpEnergy (fun x ↦ phi x) f.1 J t =
      ∑ j : Fin J,
        (‖a (t.1 j.succ) - a (t.1 j.castSucc)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    unfold aux_jumpEnergy twistedJumpEnergy
    simp only [ENNReal.rpow_two]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [← enorm_eq_nnnorm, ENNReal.rpow_two] using
      (congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℕ))
        (aux_leftBumpOne_averageLp_enorm_sub hn phi f (t.1 j.succ) (t.1 j.castSucc))).symm
  rw [hjump]
  exact henergy.trans htarget
end Auto
