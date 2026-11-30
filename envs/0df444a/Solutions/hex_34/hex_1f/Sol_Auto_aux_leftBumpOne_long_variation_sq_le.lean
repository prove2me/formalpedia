-- Prove2me | solution 1 for Auto.aux_leftBumpOne_long_variation_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:50:36.192674+00:00
-- url     : https://prove2.me/submissions/7ea6f4ab-986c-455e-af1d-a482c3f37029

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
public import Theorems.hex_70.hex_1c.Thm_Auto_aux_leftBumpOne_compress_mono_chain
public import Theorems.hex_53.hex_b8.Thm_Auto_aux_leftBumpOne_variationExponent_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (J : ℕ) (_hJ : 0 < J)
    (A : ℝ) (hA : aux_dyadicVariationBound A (fun x ↦ phi x) f.1) :
    (finiteVariationSeminorm
      (fun s : Set.range (fun k : ℤ ↦ (2 : ℝ) ^ k) ↦
        aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by
  let R : ℝ≥0∞ := ENNReal.ofReal A * ENNReal.ofReal ((J : ℝ) ^ variationExponent n)
  have hexpNonneg : 0 ≤ variationExponent n := aux_leftBumpOne_variationExponent_nonneg hn
  have hchain (u : {v : Fin (J + 1) → Set.range (fun k : ℤ ↦ (2 : ℝ) ^ k) //
      Monotone v}) :
      (∑ j : Fin J,
        ‖aux_leftBumpOne_averageLp hn phi f (u.1 j.succ) -
          aux_leftBumpOne_averageLp hn phi f (u.1 j.castSucc)‖ₑ ^ (2 : ℝ)) ≤ R := by
    let z : Fin (J + 1) → ℤ := fun j ↦ (u.1 j).2.choose
    have hzval (j : Fin (J + 1)) : (2 : ℝ) ^ z j = u.1 j :=
      (u.1 j).2.choose_spec
    have hzmono : Monotone z := by
      intro i j hij
      apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      calc
        (2 : ℝ) ^ z i = u.1 i := hzval i
        _ ≤ u.1 j := u.2 hij
        _ = (2 : ℝ) ^ z j := (hzval j).symm
    let d : ℤ → ℤ → ℝ≥0∞ := fun p q ↦
      ‖aux_leftBumpOne_averageLp hn phi f ((2 : ℝ) ^ p) -
        aux_leftBumpOne_averageLp hn phi f ((2 : ℝ) ^ q)‖ₑ ^ (2 : ℕ)
    have hdiag (p : ℤ) : d p p = 0 := by
      simp [d]
    obtain ⟨M, hMJ, q, hq, hq0, hqlast, hcompress⟩ :=
      aux_leftBumpOne_compress_mono_chain d hdiag J z hzmono
    have horig :
        (∑ j : Fin J,
          ‖aux_leftBumpOne_averageLp hn phi f (u.1 j.succ) -
            aux_leftBumpOne_averageLp hn phi f (u.1 j.castSucc)‖ₑ ^ (2 : ℝ)) =
          aux_leftBumpOne_intEnergy d z := by
      unfold aux_leftBumpOne_intEnergy d
      simp only [ENNReal.rpow_two]
      apply Finset.sum_congr rfl
      intro j _
      rw [hzval]
      rw [hzval]
    by_cases hM : M = 0
    · subst M
      have hzero : aux_leftBumpOne_intEnergy d q = 0 := by simp [aux_leftBumpOne_intEnergy]
      rw [horig, hcompress, hzero]
      exact bot_le
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      let qc : aux_dyadicChain M := ⟨q, hq⟩
      have hqEnergy : aux_leftBumpOne_intEnergy d q =
          aux_dyadicJumpEnergy (fun x ↦ phi x) f.1 M qc := by
        unfold aux_leftBumpOne_intEnergy d aux_dyadicJumpEnergy
        apply Finset.sum_congr rfl
        intro j _
        dsimp [qc]
        simpa only [← enorm_eq_nnnorm] using congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℕ))
          (aux_leftBumpOne_averageLp_enorm_sub hn phi f ((2 : ℝ) ^ (q j.succ))
            ((2 : ℝ) ^ (q j.castSucc)))
      have hq := hA M hMpos qc
      have hMJreal : (M : ℝ) ≤ J := by exact_mod_cast hMJ
      have hpow : (M : ℝ) ^ variationExponent n ≤
          (J : ℝ) ^ variationExponent n :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hMJreal hexpNonneg
      have hpowENN : ENNReal.ofReal ((M : ℝ) ^ variationExponent n) ≤
          ENNReal.ofReal ((J : ℝ) ^ variationExponent n) :=
        ENNReal.ofReal_le_ofReal hpow
      calc
        (∑ j : Fin J,
          ‖aux_leftBumpOne_averageLp hn phi f (u.1 j.succ) -
            aux_leftBumpOne_averageLp hn phi f (u.1 j.castSucc)‖ₑ ^ (2 : ℝ)) =
            aux_leftBumpOne_intEnergy d z := horig
        _ = aux_leftBumpOne_intEnergy d q := hcompress
        _ = aux_dyadicJumpEnergy (fun x ↦ phi x) f.1 M qc := hqEnergy
        _ ≤ ENNReal.ofReal A * ENNReal.ofReal ((M : ℝ) ^ variationExponent n) := hq
        _ ≤ R := by
          dsimp [R]
          exact mul_le_mul_of_nonneg_left hpowENN bot_le
  have hroot : finiteVariationSeminorm
      (fun s : Set.range (fun k : ℤ ↦ (2 : ℝ) ^ k) ↦
        aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J ≤ R ^ ((2 : ℝ)⁻¹) := by
    rw [finiteVariationSeminorm]
    apply iSup_le
    intro u
    have h := ENNReal.rpow_le_rpow (hchain u)
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    simpa only [← enorm_eq_nnnorm] using h
  have hsquare := ENNReal.rpow_le_rpow hroot (by norm_num : (0 : ℝ) ≤ 2)
  have hright : (R ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) = R := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hright] at hsquare
  exact hsquare
end Auto
