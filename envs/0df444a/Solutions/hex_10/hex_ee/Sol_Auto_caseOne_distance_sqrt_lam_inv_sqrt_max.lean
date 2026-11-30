-- Prove2me | solution 1 for Auto.caseOne_distance_sqrt_lam_inv_sqrt_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:17.142112+00:00
-- url     : https://prove2.me/submissions/92e5c18c-a613-4bc7-9d2f-7a46d6888f35

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_66.hex_5f.Thm_Auto_caseOne_within_max
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_f9.hex_0e.Thm_Auto_sequenceDistance_pow_two_smul_le
public import Theorems.hex_1d.hex_1f.Thm_Auto_sequenceDistance_smul
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {a q₀ q₁ lam : ℤ → ℝ} {d h : ℕ}
    (hq₀ : WithinSequenceDistance a q₀ d) (hq₁ : WithinSequenceDistance a q₁ d)
    (hlam : WithinSequenceDistance a lam (d + h)) (hlam_mem : SpacedSequence lam)
    (hone : 1 ≤ h) :
    SequenceDistance (fun j => Real.sqrt 2 * lam j)
      (fun j => (Real.sqrt 2)⁻¹ * max (q₀ j) (q₁ j)) ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by
  let qmax : ℤ → ℝ := fun j => max (q₀ j) (q₁ j)
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmax : WithinSequenceDistance a qmax d := caseOne_within_max hq₀ hq₁
  have hmaxdist : SequenceDistance a qmax ≤ (d : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within hmax
  have hlamdist : SequenceDistance a lam ≤ ((d + h : ℕ) : WithTop ℕ) :=
    aux_sequenceDistance_le_of_within hlam
  have htwo : SequenceDistance lam (fun j => (2 : ℝ) * lam j) ≤ (1 : WithTop ℕ) := by
    have h := sequenceDistance_pow_two_smul_le hlam_mem (1 : ℤ)
    norm_num at h ⊢
    simpa using h
  have htworev : SequenceDistance (fun j => (2 : ℝ) * lam j) lam ≤ (1 : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    exact htwo
  have hlammax : SequenceDistance lam qmax ≤ ((d + h : ℕ) : WithTop ℕ) + d := by
    calc
      SequenceDistance lam qmax ≤ SequenceDistance lam a + SequenceDistance a qmax :=
        sequenceDistance_triangle _ _ _
      _ ≤ ((d + h : ℕ) : WithTop ℕ) + d := by
        apply add_le_add
        · rw [sequenceDistance_comm]
          exact hlamdist
        · exact hmaxdist
  have hscaled : SequenceDistance (fun j => Real.sqrt 2 * lam j)
      (fun j => (Real.sqrt 2)⁻¹ * qmax j) =
      SequenceDistance (fun j => (2 : ℝ) * lam j) qmax := by
    calc
      SequenceDistance (fun j => Real.sqrt 2 * lam j)
          (fun j => (Real.sqrt 2)⁻¹ * qmax j) =
          SequenceDistance
            (fun j => Real.sqrt 2 * (Real.sqrt 2 * lam j))
            (fun j => Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * qmax j)) :=
        (sequenceDistance_smul _ _ hsqrt).symm
      _ = SequenceDistance (fun j => (2 : ℝ) * lam j) qmax := by
        congr 2
        · funext j
          rw [← mul_assoc, hsqrt_sq]
        · funext j
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqrt), one_mul]
  change SequenceDistance (fun j => Real.sqrt 2 * lam j)
      (fun j => (Real.sqrt 2)⁻¹ * qmax j) ≤ _
  rw [hscaled]
  calc
    SequenceDistance (fun j => (2 : ℝ) * lam j) qmax ≤
        SequenceDistance (fun j => (2 : ℝ) * lam j) lam + SequenceDistance lam qmax :=
      sequenceDistance_triangle _ _ _
    _ ≤ (1 : WithTop ℕ) + (((d + h : ℕ) : WithTop ℕ) + d) := by
      exact add_le_add htworev hlammax
    _ ≤ (1 : WithTop ℕ) + ((d + h : ℕ) : WithTop ℕ) + d := by
      simp [add_assoc]
    _ ≤ ((2 * (d + h) : ℕ) : WithTop ℕ) := by
      norm_cast
      omega
end Auto
