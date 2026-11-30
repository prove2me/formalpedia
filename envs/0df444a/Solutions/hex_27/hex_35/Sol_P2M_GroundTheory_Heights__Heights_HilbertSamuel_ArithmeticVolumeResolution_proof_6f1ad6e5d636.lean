-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_proof_6f1ad6e5d636
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:35:38.080386+00:00
-- url     : https://prove2.me/submissions/6a5990b7-9381-4f31-89d8-1ae112ca7c57

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_d6.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResVolume
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_3a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
import Definitions.hex_df.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AevalMulMemChartRingZ
import Theorems.hex_dc.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_blockDeg_one_d5f77b62221d
import Theorems.hex_fb.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_blockBirational_one_86cf62933791
import Theorems.hex_7e.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_isMultiHomogIdeal_top_e3f1036e1373
import Theorems.hex_f4.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_secM_le_chartLatNm_830db3b75d32
import Theorems.hex_af.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_error_isLittleO_60b578061d52
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
open ArithmeticVolumeResolution
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ArithmeticVolumeResolution
theorem _root_.solution (hHSM : TheoremHSMBlock.Statement) (hVol : ResVolume.Statement)
    (hCount : SupBoundCount.Statement) (hPack : SmallPacking.Statement) : ArithmeticVolumeResolution.Statement := by
  intro hE _ ι0 _ Ω _ _ x D A II hD hII hA harith hbir hsemi hconj
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  set y : (Σ _ : Unit, ι0) → Ω := fun p => x p.2 with hy_def

  have hprime : (mCoordIdeal y).IsPrime := by
    obtain ⟨-, ⟨hp, -, -⟩, -, -⟩ := harith
    exact hp
  have hnot : ¬ (⊤ : Ideal (MRing (fun _ : Unit => ι0))) ≤ mCoordIdeal y :=
    fun h => hprime.ne_top (top_le_iff.mp h)
  obtain ⟨J, -, -, -, ⟨R⟩⟩ := hE Unit (fun _ => ι0) (mCoordIdeal y) ⊤ D harith isMultiHomogIdeal_top hnot
  let _ : MeasurableSpace R.toAnRes.X := borel _
  have : BorelSpace R.toAnRes.X := ⟨rfl⟩
  obtain ⟨dV, hdV⟩ := hVol Unit (fun _ => ι0) (mCoordIdeal y) J D R.toAnRes harith

  obtain ⟨d, hdy, hdk, hdA⟩ : ∃ d : HSMBlockDatum D Unit (fun _ => ι0) Ω, d.y = y ∧ d.k₀ = () ∧ d.A = A :=
    ⟨{ y := y, k₀ := (), A := A, P0 := mCoordIdeal y, J := J, R := R.toAnRes, meas := borel _,
        borel := ⟨rfl⟩, dV := dV, one_le := hD, arith := harith, birat := blockBirational_one y,
        deg := by rw [hA]; funext k; simp [ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.unitDeg], conjInv := hconj,
        normalForm_baseLattice_le_dualSpan_sup_line := le_rfl, semipos := hsemi, vol := hdV }, rfl, rfl, rfl⟩
  obtain ⟨hchi, C, hC⟩ := hHSM D Unit (fun _ => ι0) Ω II d hII
  rw [hdy, hdA] at hchi

  have hsmooth : IsSmoothHerm A := by
    obtain ⟨h1, -⟩ := hsemi
    exact h1
  obtain ⟨-, Cp, hCp⟩ := hPack Unit (fun _ => ι0) Ω y D A (fun τ => secM y (fun _ => τ)) harith hbir hsmooth
    (fun τ => secM_le_chartLatNm y A hA τ)
  set t := II Unit (fun _ => ι0) (mCoordIdeal y) (D + 1) (fun _ => A) with ht
  set h0 : ℕ → ℝ := fun τ => smallSectionCount (IsSmallH (mCoordIdeal y) y A) (fun τ => secM y (fun _ => τ)) τ with hh0

  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hsq : ∀ n : ℕ, (n : ℝ) ^ ((D : ℝ) / 2) = Real.sqrt ((n : ℝ) ^ D) := by
    intro n
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  set E : ℕ → ℝ := fun n => 2 * C' ^ 2 * Real.log (Real.sqrt 2 * C' ^ 2) * (n : ℝ) ^ D +
    2 * C' ^ 2 * D * ((n : ℝ) ^ D * Real.log n) with hE_def
  have hlow : ∀ n : ℕ, 1 ≤ n → blockChi d n - E n ≤ h0 n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set c := C' * Real.sqrt ((n : ℝ) ^ D) with hc
    have hc1 : 1 ≤ c := by
      have : 1 ≤ Real.sqrt ((n : ℝ) ^ D) := Real.one_le_sqrt.mpr (one_le_pow₀ hn1)
      nlinarith
    have hc2 : c ^ 2 = C' ^ 2 * (n : ℝ) ^ D := by
      rw [hc, mul_pow, Real.sq_sqrt (by positivity)]
    have hbound : ∀ f : MRing (fun _ : Unit => ι0), IsMultiHomog f (blockDeg d.k₀ n) →
        ∀ z ∈ mcPts (mCoordIdeal d.y),
          ‖eval z (map (Int.castRingHom ℂ) f)‖ / d.A.h z ^ n ≤ c * blockL2Norm d n f := by
      intro f hf z hz
      refine (hC n hn f hf z hz).trans ?_
      rw [hc, ← hsq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (Real.sqrt_nonneg _)
    have hcnt := hCount D Unit (fun _ => ι0) Ω d n c (by linarith) hbound
    simp only [hdy, hdk, hdA, blockDeg_one] at hcnt
    obtain ⟨hr, hcnt⟩ := hcnt
    set r : ℝ := (Module.finrank ℤ (secM d.y (blockDeg d.k₀ n)) : ℝ) with hr_def
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hL : 0 ≤ Real.log (Real.sqrt 2 * c ^ 2) := by
      apply Real.log_nonneg
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      nlinarith
    have hrE : r * Real.log (c * Real.sqrt r) ≤ 2 * c ^ 2 * Real.log (Real.sqrt 2 * c ^ 2) := by
      by_cases h0r : r = 0
      · rw [h0r, zero_mul]
        positivity
      have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0r)
      have hlog : Real.log (c * Real.sqrt r) ≤ Real.log (Real.sqrt 2 * c ^ 2) := by
        apply Real.log_le_log (by positivity)
        have h1 : Real.sqrt r ≤ Real.sqrt 2 * c := by
          rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ c), ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt hr
        nlinarith
      calc r * Real.log (c * Real.sqrt r) ≤ r * Real.log (Real.sqrt 2 * c ^ 2) :=
            mul_le_mul_of_nonneg_left hlog hr0
        _ ≤ 2 * c ^ 2 * Real.log (Real.sqrt 2 * c ^ 2) := mul_le_mul_of_nonneg_right hr hL
    have hEn : 2 * c ^ 2 * Real.log (Real.sqrt 2 * c ^ 2) = E n := by
      have hnpos : (0 : ℝ) < n := by linarith
      have hlg : Real.log (Real.sqrt 2 * c ^ 2) = Real.log (Real.sqrt 2 * C' ^ 2) + D * Real.log n := by
        rw [hc2, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      rw [hlg, hc2]
      simp only [hE_def]
      ring
    have : blockChi d n - E n ≤ blockChi d n - r * Real.log (c * Real.sqrt r) := by linarith
    exact this.trans hcnt

  have hF : (fun n => hsDefect D (blockChi d) t n - E n) =o[atTop] pw D :=
    hchi.sub (error_isLittleO D _ _)

  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun τ : ℕ => h0 τ / ((τ : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ))) := by
    refine (isBoundedUnder_of_eventually_le (a := |Cp| * 2 ^ (D + 1) * ((D + 1).factorial : ℝ)) ?_).isCoboundedUnder_flip
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfac : (0 : ℝ) < ((D + 1).factorial : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((n : ℝ) + 1) ^ (D + 1) ≤ (2 * (n : ℝ)) ^ (D + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : Cp * ((n : ℝ) + 1) ^ (D + 1) ≤ |Cp| * (2 * (n : ℝ)) ^ (D + 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cp) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    have h3 : |Cp| * 2 ^ (D + 1) * ((D + 1).factorial : ℝ) * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) =
        |Cp| * (2 * (n : ℝ)) ^ (D + 1) := by
      field_simp
      ring
    rw [h3]
    exact (hCp n).trans h2

  refine le_of_forall_sub_le fun ε hε => le_liminf_of_le hcob ?_
  have hfac : (0 : ℝ) < ((D + 1).factorial : ℝ) := by positivity
  filter_upwards [hF.def (div_pos hε hfac), eventually_ge_atTop 1] with n hFn hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) ^ (D + 1) := by positivity
  have habs : -(ε / ((D + 1).factorial : ℝ) * (n : ℝ) ^ (D + 1)) ≤ hsDefect D (blockChi d) t n - E n := by
    have := neg_abs_le (hsDefect D (blockChi d) t n - E n)
    rw [Real.norm_eq_abs, pw, Real.norm_eq_abs, abs_of_pos hnpos] at hFn
    linarith
  have hl := hlow n hn
  rw [le_div_iff₀ (by positivity)]
  have key : (t - ε) * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) =
      t * (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ) - ε / ((D + 1).factorial : ℝ) * (n : ℝ) ^ (D + 1) := by
    ring
  rw [key]
  simp only [hsDefect] at habs
  linarith
end ArithmeticVolumeResolution
end GroundTheory.Heights₂.Heights.HilbertSamuel
