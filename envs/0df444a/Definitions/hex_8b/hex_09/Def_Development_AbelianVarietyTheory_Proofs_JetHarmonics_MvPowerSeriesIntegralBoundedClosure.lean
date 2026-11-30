-- Prove2me | Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:13.532418+00:00
-- url     : https://prove2.me/theorems/8b09d12e-d7d1-4479-86b4-d0dfc6fcd366
-- title:
--   Mv Power Series Integral Bounded Closure
-- statement:
--   Definitions and structural lemmas for Mv Power Series Integral Bounded Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
namespace GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
def Le (c : ℝ) (S : MvPowerSeries σ K) : Prop := ∀ ν, ‖MvPowerSeries.coeff ν S‖ ≤ c
omit [IsUltrametricDist K] in
theorem Le.nonneg {c : ℝ} {S : MvPowerSeries σ K} (h : Le c S) : 0 ≤ c :=
  (norm_nonneg _).trans (h 0)
theorem Le.mul {c d : ℝ} {S T : MvPowerSeries σ K} (h : Le c S) (h' : Le d T) :
    Le (c * d) (S * T) := fun ν => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg h.nonneg h'.nonneg) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h _) (h' _) (norm_nonneg _) h.nonneg
omit [IsUltrametricDist K] in
theorem le_C (a : K) : Le ‖a‖ (MvPowerSeries.C a : MvPowerSeries σ K) := fun ν => by
  classical
  rw [MvPowerSeries.coeff_C]
  split_ifs <;> simp
theorem intg_mul {S T : MvPowerSeries σ K} (h : Intg S) (h' : Intg T) : Intg (S * T) := by
  have := Le.mul (c := 1) (d := 1) h h'
  rwa [one_mul] at this
omit [IsUltrametricDist K] in
theorem intg_C {a : K} (ha : ‖a‖ ≤ 1) : Intg (MvPowerSeries.C a : MvPowerSeries σ K) :=
  fun ν => (le_C a ν).trans ha
omit [IsUltrametricDist K] in
theorem intg_one : Intg (1 : MvPowerSeries σ K) := by
  have := intg_C (σ := σ) (a := (1 : K)) (by simp)
  rwa [map_one] at this
theorem intg_prod {ι : Type} (t : Finset ι) (f : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ t, Intg (f i)) : Intg (∏ i ∈ t, f i) :=
  Finset.prod_induction f Intg (fun _ _ => intg_mul) intg_one h
theorem intg_pow {S : MvPowerSeries σ K} (h : Intg S) (n : ℕ) : Intg (S ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact intg_one
  | succ n ih => rw [pow_succ]; exact intg_mul ih h
theorem norm_finsum_le {ι : Type} {c : ℝ} (hc : 0 ≤ c) (f : ι → K) (h : ∀ i, ‖f i‖ ≤ c) :
    ‖∑ᶠ i, f i‖ ≤ c := by
  classical
  rw [finsum_def]
  split_ifs with hf
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i _ => h i
  · simpa using hc
theorem Le.subst {ρ : Type} [Fintype ρ] {a : ρ → MvPowerSeries σ K} {S : MvPowerSeries ρ K}
    {c : ℝ} (ha : ∀ j, Intg (a j)) (h0 : ∀ j, MvPowerSeries.constantCoeff (a j) = 0)
    (hS : Le c S) : Le c (MvPowerSeries.subst a S) := fun ν => by
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero h0)]
  refine norm_finsum_le hS.nonneg _ fun d => ?_
  rw [smul_eq_mul, norm_mul]
  have h1 : Intg (d.prod fun s e => a s ^ e) :=
    intg_prod _ _ fun i _ => intg_pow (ha i) _
  exact (mul_le_mul (hS d) (h1 ν) (norm_nonneg _) hS.nonneg).trans (mul_one c).le
end GlobalTheory.BddAlg


