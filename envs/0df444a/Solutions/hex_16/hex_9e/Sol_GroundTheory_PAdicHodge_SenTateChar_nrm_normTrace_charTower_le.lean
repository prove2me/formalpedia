-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.nrm_normTrace_charTower_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:26:11.712553+00:00
-- url     : https://prove2.me/submissions/477960ed-b749-44ca-a272-afa59823e322

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Theorems.hex_6d.hex_77.Thm_GroundTheory_PAdicHodge_SenTateChar_baseUnifNrm_le_one
import Theorems.hex_07.hex_05.Thm_GroundTheory_PAdicHodge_SenTateChar_charTower_mono
import Theorems.hex_98.hex_56.Thm_GroundTheory_PAdicHodge_SenTateChar_finiteDimensional_charTower
import Theorems.hex_73.hex_69.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_normTrace_step_le
import Theorems.hex_f6.hex_c0.Thm_GroundTheory_PAdicHodge_SenTateChar_sum_zpow_neg_le
import Theorems.hex_9d.hex_1c.Thm_GroundTheory_PAdicHodge_baseUnifNrm_pos
import Theorems.hex_8d.hex_29.Thm_GroundTheory_PAdicHodge_normTrace_mem
import Theorems.hex_91.hex_26.Thm_GroundTheory_PAdicHodge_normTrace_normTrace_of_le
import Theorems.hex_6b.hex_93.Thm_GroundTheory_PAdicHodge_normTrace_of_mem
import Theorems.hex_89.hex_44.Thm_GroundTheory_PAdicHodge_nrm_nonneg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
theorem solution (hη : Continuous η) (hA : ∀ n, artinImage K η n ≠ ⊥)
    {n' n₀ : ℕ} (hn' : n' ≤ n₀) (h2 : 2 ≤ artinLevel K η n')
    (hper : ∀ n, n₀ ≤ n →
      artinLevel K η (n + absRamificationIndex K) = artinLevel K η n + 1)
    {τ : Gal(PadicAlgCl p/K)} {b : ℕ} (hb2 : 2 ≤ b) (hτb : η τ ∈ unitsOneAdd p b)
    (hτb' : η τ ∉ unitsOneAdd p (b + 1)) {n : ℕ} (hnb : b ≤ n) (hn : artinLevel K η n₀ ≤ n)
    {m : ℕ} {y : PadicAlgCl p} (hy : y ∈ charTower η m) :
    nrm K (normTrace (charTower η n) y) ≤
      baseUnifNrm K (PadicAlgCl p) ^ (-(2 * absRamificationIndex K : ℝ)) * nrm K y := by
  have hfin : ∀ k, FiniteDimensional K (charTower η k) := fun k => finiteDimensional_charTower hη k
  have hϖ0 : 0 < baseUnifNrm K (PadicAlgCl p) := baseUnifNrm_pos
  have hϖ1 : baseUnifNrm K (PadicAlgCl p) ≤ 1 := baseUnifNrm_le_one
  have hone : 1 ≤ baseUnifNrm K (PadicAlgCl p) ^ (-(2 * absRamificationIndex K : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hϖ0 hϖ1 (by
      have : (0 : ℝ) ≤ 2 * absRamificationIndex K := by positivity
      linarith)
  rcases le_total m n with hmn | hnm
  · rw [normTrace_of_mem _ (charTower_mono η hmn hy)]
    exact le_mul_of_one_le_left (nrm_nonneg _) hone
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm

  have hclaim : ∀ j, ∀ z ∈ charTower η (n + j), nrm K (normTrace (charTower η n) z) ≤
      baseUnifNrm K (PadicAlgCl p) ^ (-(∑ i ∈ Finset.range j, (absRamificationIndex K : ℝ) *
        (p : ℝ) ^ (-((n + i - artinLevel K η n₀ : ℕ) : ℤ)))) * nrm K z := by
    intro j
    induction j with
    | zero =>
      intro z hz
      rw [add_zero] at hz
      rw [normTrace_of_mem _ hz]
      simp
    | succ j ih =>
      intro z hz
      have hz' : normTrace (charTower η (n + j)) z ∈ charTower η (n + j) := normTrace_mem _ z
      have hcomp : normTrace (charTower η n) (normTrace (charTower η (n + j)) z) =
          normTrace (charTower η n) z :=
        normTrace_normTrace_of_le (charTower_mono η (Nat.le_add_right n j)) z
      have hstep := nrm_normTrace_step_le hη hA hn' h2 hper hb2 hτb hτb'
        (show b ≤ n + j by omega) (show artinLevel K η n₀ ≤ n + j by omega)
        (show z ∈ charTower η (n + j + 1) by simpa [add_assoc] using hz)
      rw [← hcomp]
      refine (ih _ hz').trans ?_
      rw [Finset.sum_range_succ, neg_add, Real.rpow_add hϖ0, mul_assoc]
      exact mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hϖ0.le _)
  refine (hclaim j y hy).trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))
  refine Real.rpow_le_rpow_of_exponent_ge hϖ0 hϖ1 (neg_le_neg ?_)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  calc ∑ i ∈ Finset.range j, (absRamificationIndex K : ℝ) *
        (p : ℝ) ^ (-((n + i - artinLevel K η n₀ : ℕ) : ℤ))
      ≤ ∑ i ∈ Finset.range j, (absRamificationIndex K : ℝ) * (p : ℝ) ^ (-(i : ℤ)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact zpow_le_zpow_right₀ hp1 (by omega)
    _ = (absRamificationIndex K : ℝ) * ∑ i ∈ Finset.range j, (p : ℝ) ^ (-(i : ℤ)) := by
        rw [Finset.mul_sum]
    _ ≤ (absRamificationIndex K : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ((sum_zpow_neg_le j).trans ?_) (Nat.cast_nonneg _)
        have : 0 ≤ (p : ℝ) ^ (-(j : ℤ)) := by positivity
        linarith
    _ = 2 * absRamificationIndex K := by ring
