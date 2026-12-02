-- Prove2me | solution 1 for HighUncertHT.Game.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:57:31.52343+00:00
-- url     : https://prove2.me/submissions/89457aa3-e161-4b70-a573-2e4cf1efea78

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority
import Theorems.hex_e6.hex_cf.Thm_HighUncertHT_Game_lemma_2
import Theorems.hex_fb.hex_5a.Thm_HighUncertHT_Game_lemma_3
import Theorems.hex_59.hex_c5.Thm_HighUncertHT_Game_lemma_4
import Theorems.hex_6a.hex_7c.Thm_HighUncertHT_Game_lemma_5
import Theorems.hex_4a.hex_0f.Thm_HighUncertHT_Game_betaStar_admissible
import Theorems.hex_e4.hex_53.Thm_HighUncertHT_Game_ae_ctrlPath_mem_pathSpace
import Theorems.hex_19.hex_c4.Thm_HighUncertHT_Game_aemeasurable_supNorm

namespace HighUncertHT.Game
open MeasureTheory Filter Topology
open scoped ENNReal

namespace T1Red

variable {L : ℕ}

lemma lintegral_exp_neg_le {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) :
    ∫⁻ t in s, ENNReal.ofReal (Real.exp (-t)) ≤ 1 := by
  calc ∫⁻ t in s, ENNReal.ofReal (Real.exp (-t)) ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) :=
        lintegral_mono_set hs
    _ = ENNReal.ofReal (∫ t in Set.Ioi 0, Real.exp (-t)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · have := exp_neg_integrableOn_Ioi 0 (b := 1) one_pos
          simp only [neg_mul, one_mul] at this
          exact this
        · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    _ = 1 := by rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

lemma le_supNorm (g : ℝ → ℝ) {t s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ENNReal.ofReal |g s| ≤ supNorm g t :=
  le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (0 : ℝ) t) => ENNReal.ofReal |g s|) s hs

lemma hμ_ge_one (S : Setting L) (ℓ : Fin L) : 1 ≤ S.h ℓ * S.μ ℓ := by
  have := S.label (show (⟨0, S.one_le_L⟩ : Fin L) ≤ ℓ from Fin.le_iff_val_le_val.2 (Nat.zero_le _))
  simp only at this
  rw [S.normalize] at this
  exact this

lemma queue_nonneg (n : ℕ) (a : ControlPath L) (B : EffortPath L) (t : ℝ) (ℓ : Fin L) :
    0 ≤ scaledQueue n a B t ℓ := by
  unfold scaledQueue scale queue
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)

variable (S : Setting L) (n : ℕ) (a : ControlPath L) (B : EffortPath L)

/-- the error functional `Σ_ℓ h^ℓ ‖Q̂^ℓ - µ^ℓ Ŵ^ℓ‖_{t₀}` -/
noncomputable def errQW (t₀ : ℝ) : ℝ≥0∞ :=
  ∑ ℓ, ENNReal.ofReal (S.h ℓ) *
    supNorm (fun s => scaledQueue n a B s ℓ - S.μ ℓ * scaledWorkload n a B s ℓ) t₀

/-- the scaled total workload integrated against `e^{-t}` on `(0, t₀]` -/
noncomputable def Gint (t₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 t₀, ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, scaledWorkload n a B t ℓ)

lemma sum_abs_le (t₀ t : ℝ) (ht : t ∈ Set.Icc 0 t₀) :
    ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, S.h ℓ * |scaledQueue n a B t ℓ - S.μ ℓ * scaledWorkload n a B t ℓ|)
      ≤ ENNReal.ofReal (Real.exp (-t)) * errQW S n a B t₀ := by
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_sum_of_nonneg
    (fun ℓ _ => mul_nonneg (S.h_pos ℓ).le (abs_nonneg _))]
  unfold errQW
  gcongr with ℓ _
  rw [ENNReal.ofReal_mul (S.h_pos ℓ).le]
  gcongr
  exact le_supNorm _ ht

/-- pathwise lower bound (22) -/
lemma lower_pathwise (hW : ∀ t, 0 ≤ t → ∀ ℓ, 0 ≤ scaledWorkload n a B t ℓ) (t₀ : ℝ) :
    Gint n a B t₀ ≤ pathCost S n a B + errQW S n a B t₀ := by
  unfold Gint pathCost
  calc ∫⁻ t in Set.Ioc 0 t₀, ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, scaledWorkload n a B t ℓ)
      ≤ ∫⁻ t in Set.Ioc 0 t₀, (ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ) +
          ENNReal.ofReal (Real.exp (-t)) * errQW S n a B t₀) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro t ht
        have ht' : t ∈ Set.Icc 0 t₀ := ⟨ht.1.le, ht.2⟩
        refine le_trans ?_ ((add_le_add_right (sum_abs_le S n a B t₀ t ht') _).trans_eq' rfl)
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le)
        rw [← mul_add, ← Finset.sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Finset.sum_le_sum
        intro ℓ _
        have h1 := hμ_ge_one S ℓ
        have h2 := hW t ht.1.le ℓ
        have h3 := le_abs_self (scaledQueue n a B t ℓ - S.μ ℓ * scaledWorkload n a B t ℓ)
        have h4 := neg_abs_le (scaledQueue n a B t ℓ - S.μ ℓ * scaledWorkload n a B t ℓ)
        have h5 := (S.h_pos ℓ).le
        nlinarith
    _ = (∫⁻ t in Set.Ioc 0 t₀, ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ)) +
          ∫⁻ t in Set.Ioc 0 t₀, ENNReal.ofReal (Real.exp (-t)) * errQW S n a B t₀ :=
        lintegral_add_right'
          (fun t => ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ))
          (Measurable.aemeasurable (μ := volume.restrict (Set.Ioc 0 t₀)) (by fun_prop :
            Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) * errQW S n a B t₀))
    _ ≤ (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ)) +
          errQW S n a B t₀ := by
        gcongr
        · exact Set.Ioc_subset_Ioi_self
        · rw [lintegral_mul_const _ (by fun_prop)]
          calc _ ≤ 1 * errQW S n a B t₀ := by gcongr; exact lintegral_exp_neg_le Set.Ioc_subset_Ioi_self
            _ = _ := one_mul _


/-- `‖Σ_{ℓ ≥ 2} Ŵ^ℓ‖_{t₀}` -/
noncomputable def errW1 (t₀ : ℝ) : ℝ≥0∞ :=
  supNorm (fun s => ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), scaledWorkload n a B s ℓ) t₀

/-- the discretized tail `Σ_{k ≥ k₀} e^{-k} H ‖Q̂^{tot}‖_{k+1}` -/
noncomputable def tailQ (k₀ : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (Real.exp (-((k₀ + k : ℕ) : ℝ)) * ∑ ℓ, S.h ℓ) *
    supNorm (fun s => scaledTotalQueue n a B s) (((k₀ + k : ℕ) : ℝ) + 1)

lemma hμ_first : S.h S.first * S.μ S.first = 1 := S.normalize

lemma upper_real (hW : ∀ t, 0 ≤ t → ∀ ℓ, 0 ≤ scaledWorkload n a B t ℓ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ ≤ ∑ ℓ, scaledWorkload n a B t ℓ +
      ∑ ℓ, S.h ℓ * |scaledQueue n a B t ℓ - S.μ ℓ * scaledWorkload n a B t ℓ| +
      (∑ ℓ, S.h ℓ * S.μ ℓ) *
        |∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), scaledWorkload n a B t ℓ| := by
  set K := ∑ ℓ, S.h ℓ * S.μ ℓ
  have hK : ∀ ℓ, S.h ℓ * S.μ ℓ ≤ K := fun ℓ =>
    Finset.single_le_sum (f := fun ℓ => S.h ℓ * S.μ ℓ)
      (fun ℓ _ => (mul_pos (S.h_pos ℓ) (S.μ_pos ℓ)).le) (Finset.mem_univ ℓ)
  have h1 : ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ ≤ ∑ ℓ, S.h ℓ * S.μ ℓ * scaledWorkload n a B t ℓ +
      ∑ ℓ, S.h ℓ * |scaledQueue n a B t ℓ - S.μ ℓ * scaledWorkload n a B t ℓ| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ℓ _
    have := le_abs_self (scaledQueue n a B t ℓ - S.μ ℓ * scaledWorkload n a B t ℓ)
    have h5 := (S.h_pos ℓ).le
    nlinarith
  have h2 : ∑ ℓ, S.h ℓ * S.μ ℓ * scaledWorkload n a B t ℓ ≤ ∑ ℓ, scaledWorkload n a B t ℓ +
      K * ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), scaledWorkload n a B t ℓ := by
    have e : ∑ ℓ, S.h ℓ * S.μ ℓ * scaledWorkload n a B t ℓ = ∑ ℓ, scaledWorkload n a B t ℓ +
        ∑ ℓ, (S.h ℓ * S.μ ℓ - 1) * scaledWorkload n a B t ℓ := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ℓ _; ring
    rw [e]
    gcongr
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ => ℓ ≠ S.first), Finset.mul_sum]
    have e2 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ¬ ℓ ≠ S.first),
        (S.h ℓ * S.μ ℓ - 1) * scaledWorkload n a B t ℓ = 0 := by
      apply Finset.sum_eq_zero
      intro ℓ hℓ
      simp only [Finset.mem_filter, ne_eq, not_not] at hℓ
      rw [hℓ.2, hμ_first, sub_self, zero_mul]
    rw [e2, add_zero]
    apply Finset.sum_le_sum
    intro ℓ _
    have := hW t ht ℓ
    have := hK ℓ
    nlinarith
  have h3 := le_abs_self (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), scaledWorkload n a B t ℓ)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun ℓ _ => (mul_pos (S.h_pos ℓ) (S.μ_pos ℓ)).le
  nlinarith

lemma ofReal_three {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (x + y + z) ≤ ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z :=
  ENNReal.ofReal_add_le.trans (by gcongr; exact ENNReal.ofReal_add_le)

/-- pathwise upper bound for the cost (used for `β*`) -/
lemma upper_pathwise (hW : ∀ t, 0 ≤ t → ∀ ℓ, 0 ≤ scaledWorkload n a B t ℓ) (k₀ : ℕ) :
    pathCost S n a B ≤ Gint n a B k₀ +
      (errQW S n a B k₀ + ENNReal.ofReal (∑ ℓ, S.h ℓ * S.μ ℓ) * errW1 S n a B k₀) + tailQ S n a B k₀ := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ) with hf
  set K := ∑ ℓ, S.h ℓ * S.μ ℓ
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun ℓ _ => (mul_pos (S.h_pos ℓ) (S.μ_pos ℓ)).le
  have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  unfold pathCost
  rw [← Set.Ioc_union_Ioi_eq_Ioi hk0, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  gcongr
  · -- the part on `(0, k₀]`
    unfold Gint
    calc ∫⁻ t in Set.Ioc 0 (k₀ : ℝ), f t
        ≤ ∫⁻ t in Set.Ioc 0 (k₀ : ℝ), (ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, scaledWorkload n a B t ℓ) +
            ENNReal.ofReal (Real.exp (-t)) *
              (errQW S n a B k₀ + ENNReal.ofReal K * errW1 S n a B k₀)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          have ht' : t ∈ Set.Icc 0 (k₀ : ℝ) := ⟨ht.1.le, ht.2⟩
          have hr := upper_real S n a B hW ht.1.le
          have hE := Real.exp_pos (-t)
          simp only [hf]
          calc ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ)
              ≤ ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, scaledWorkload n a B t ℓ +
                  Real.exp (-t) * ∑ ℓ, S.h ℓ * |scaledQueue n a B t ℓ - S.μ ℓ * scaledWorkload n a B t ℓ| +
                  Real.exp (-t) * (K * |∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
                    scaledWorkload n a B t ℓ|)) := by
                apply ENNReal.ofReal_le_ofReal
                rw [← mul_add, ← mul_add]
                exact mul_le_mul_of_nonneg_left hr hE.le
            _ ≤ _ := ofReal_three (mul_nonneg hE.le (Finset.sum_nonneg fun ℓ _ =>
                  mul_nonneg (S.h_pos ℓ).le (abs_nonneg _)))
                  (mul_nonneg hE.le (mul_nonneg hK0 (abs_nonneg _)))
            _ ≤ _ := by
                rw [add_assoc, mul_add]
                gcongr
                · exact sum_abs_le S n a B k₀ t ht'
                · rw [ENNReal.ofReal_mul hE.le, ENNReal.ofReal_mul hK0]
                  gcongr
                  exact le_supNorm _ ht'
      _ = (∫⁻ t in Set.Ioc 0 (k₀ : ℝ), ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, scaledWorkload n a B t ℓ)) +
            ∫⁻ t in Set.Ioc 0 (k₀ : ℝ), ENNReal.ofReal (Real.exp (-t)) *
              (errQW S n a B k₀ + ENNReal.ofReal K * errW1 S n a B k₀) :=
          lintegral_add_right' (fun t => ENNReal.ofReal (Real.exp (-t) * ∑ ℓ, scaledWorkload n a B t ℓ))
            (Measurable.aemeasurable (μ := volume.restrict (Set.Ioc 0 (k₀ : ℝ))) (by fun_prop :
              Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t)) *
                (errQW S n a B k₀ + ENNReal.ofReal K * errW1 S n a B k₀)))
      _ ≤ _ := by
          gcongr
          rw [lintegral_mul_const _ (by fun_prop)]
          calc _ ≤ 1 * (errQW S n a B k₀ + ENNReal.ofReal K * errW1 S n a B k₀) := by
                gcongr; exact lintegral_exp_neg_le Set.Ioc_subset_Ioi_self
            _ = _ := one_mul _
  · -- the tail on `(k₀, ∞)`
    have hcover : Set.Ioi (k₀ : ℝ) ⊆ ⋃ k : ℕ, Set.Ioc (((k₀ + k : ℕ) : ℝ)) (((k₀ + k : ℕ) : ℝ) + 1) := by
      intro t ht
      simp only [Set.mem_Ioi] at ht
      have hpos : 0 < t := lt_of_le_of_lt hk0 ht
      have hc1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        intro h; rw [Nat.ceil_eq_zero] at h; linarith)
      have hc2 : k₀ < ⌈t⌉₊ := by
        rw [← Nat.cast_lt (α := ℝ)]; exact ht.trans_le (Nat.le_ceil t)
      refine Set.mem_iUnion.2 ⟨⌈t⌉₊ - 1 - k₀, ?_⟩
      have e : k₀ + (⌈t⌉₊ - 1 - k₀) = ⌈t⌉₊ - 1 := by omega
      rw [e, Nat.cast_sub hc1, Nat.cast_one]
      constructor
      · have := Nat.ceil_lt_add_one hpos.le; linarith
      · have := Nat.le_ceil t; linarith
    calc ∫⁻ t in Set.Ioi (k₀ : ℝ), f t
        ≤ ∫⁻ t in ⋃ k : ℕ, Set.Ioc (((k₀ + k : ℕ) : ℝ)) (((k₀ + k : ℕ) : ℝ) + 1), f t :=
          lintegral_mono_set hcover
      _ ≤ ∑' k : ℕ, ∫⁻ t in Set.Ioc (((k₀ + k : ℕ) : ℝ)) (((k₀ + k : ℕ) : ℝ) + 1), f t :=
          lintegral_iUnion_le _ _
      _ ≤ _ := by
          unfold tailQ
          gcongr with k
          set j : ℝ := ((k₀ + k : ℕ) : ℝ) with hj
          have hj0 : 0 ≤ j := Nat.cast_nonneg _
          calc ∫⁻ t in Set.Ioc j (j + 1), f t
              ≤ ∫⁻ t in Set.Ioc j (j + 1), ENNReal.ofReal (Real.exp (-j) * ∑ ℓ, S.h ℓ) *
                  supNorm (fun s => scaledTotalQueue n a B s) (j + 1) := by
                apply setLIntegral_mono' measurableSet_Ioc
                intro t ht
                have ht' : t ∈ Set.Icc 0 (j + 1) := ⟨hj0.trans ht.1.le, ht.2⟩
                simp only [hf]
                refine le_trans ?_ (mul_le_mul_right (le_supNorm _ ht') _)
                rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
                  (Finset.sum_nonneg fun ℓ _ => (S.h_pos ℓ).le))]
                apply ENNReal.ofReal_le_ofReal
                have hq : ∀ ℓ, scaledQueue n a B t ℓ ≤ scaledTotalQueue n a B t := fun ℓ =>
                  Finset.single_le_sum (f := fun ℓ => scaledQueue n a B t ℓ)
                    (fun ℓ _ => queue_nonneg n a B t ℓ) (Finset.mem_univ ℓ)
                have h1 : ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ ≤
                    (∑ ℓ, S.h ℓ) * |scaledTotalQueue n a B t| := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_le_sum
                  intro ℓ _
                  exact mul_le_mul_of_nonneg_left ((hq ℓ).trans (le_abs_self _)) (S.h_pos ℓ).le
                have h2 : Real.exp (-t) ≤ Real.exp (-j) := Real.exp_le_exp.2 (by linarith [ht.1])
                have h3 : 0 ≤ ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ :=
                  Finset.sum_nonneg fun ℓ _ => mul_nonneg (S.h_pos ℓ).le (queue_nonneg n a B t ℓ)
                calc Real.exp (-t) * ∑ ℓ, S.h ℓ * scaledQueue n a B t ℓ
                    ≤ Real.exp (-j) * ((∑ ℓ, S.h ℓ) * |scaledTotalQueue n a B t|) :=
                      mul_le_mul h2 h1 h3 (Real.exp_pos _).le
                  _ = _ := by ring
            _ = _ := by
                rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one,
                  mul_one]


/-! ### Generic integral estimates -/

lemma le_one_add_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
  rcases le_or_gt x 1 with h | h
  · exact h.trans le_self_add
  · calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ 1 + x ^ 2 := le_add_self

lemma sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with ha | ha
  · simp [ha]
  rcases eq_or_ne b ⊤ with hb | hb
  · simp [hb]
  lift a to NNReal using ha
  lift b to NNReal using hb
  rw [← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_add,
    ← ENNReal.coe_two, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- Splitting an expectation into a small part, a second-moment part and a tail probability. -/
lemma err_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ≥0∞) (ε lam : ℝ≥0∞) (hl0 : lam ≠ 0) (hlt : lam ≠ ⊤) :
    ∫⁻ ω, X ω ∂μ ≤ (∫⁻ ω, X ω ^ 2 ∂μ) / lam + ε + lam * μ {ω | ε ≤ X ω} := by
  set A := toMeasurable μ {ω | ε ≤ X ω}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hpt : ∀ ω, X ω ≤ X ω ^ 2 * lam⁻¹ + (ε + A.indicator (fun _ => lam) ω) := by
    intro ω
    by_cases h : ε ≤ X ω
    · have hω : ω ∈ A := subset_toMeasurable _ _ h
      rw [Set.indicator_of_mem hω]
      rcases le_or_gt (X ω) lam with h2 | h2
      · exact h2.trans (le_add_self.trans le_add_self)
      · refine le_trans ?_ le_self_add
        have h3 : 1 ≤ X ω * lam⁻¹ := by
          rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl hlt), one_mul]
          exact h2.le
        calc X ω = X ω * 1 := (mul_one _).symm
          _ ≤ X ω * (X ω * lam⁻¹) := by gcongr
          _ = X ω ^ 2 * lam⁻¹ := by ring
    · push Not at h
      exact h.le.trans (le_self_add.trans le_add_self)
  calc ∫⁻ ω, X ω ∂μ ≤ ∫⁻ ω, (X ω ^ 2 * lam⁻¹ + (ε + A.indicator (fun _ => lam) ω)) ∂μ :=
        lintegral_mono hpt
    _ = ∫⁻ ω, X ω ^ 2 * lam⁻¹ ∂μ + ∫⁻ ω, (ε + A.indicator (fun _ => lam) ω) ∂μ :=
        lintegral_add_right' _ (by fun_prop (disch := exact hA))
    _ = (∫⁻ ω, X ω ^ 2 ∂μ) / lam + (ε + lam * μ {ω | ε ≤ X ω}) := by
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hl0), div_eq_mul_inv,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const hA, measure_toMeasurable]
    _ = _ := (add_assoc _ _ _).symm


lemma err_bound_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ≥0∞) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∫⁻ ω, X ω ^ 2 ∂μ ≤ ENNReal.ofReal B)
    {ε lam : ℝ} (hε : 0 ≤ ε) (hl : 0 < lam) :
    ∫⁻ ω, X ω ∂μ ≤ ENNReal.ofReal (B / lam + ε) +
      ENNReal.ofReal lam * μ {ω | ENNReal.ofReal ε ≤ X ω} := by
  refine (err_bound μ X (ENNReal.ofReal ε) (ENNReal.ofReal lam) (by simpa using hl)
    ENNReal.ofReal_ne_top).trans ?_
  rw [ENNReal.ofReal_add (div_nonneg hB0 hl.le) hε, ENNReal.ofReal_div_of_pos hl]
  gcongr

/-! ### Pathwise comparisons on the path space -/

lemma hW_of {n : ℕ} {β : ControlPath L → EffortPath L} (hβ : β ∈ admissibleStrategies S n)
    {a : ControlPath L} (ha : a ∈ pathSpace S n) :
    ∀ t, 0 ≤ t → ∀ ℓ, 0 ≤ scaledWorkload n a (β a) t ℓ := by
  intro t ht ℓ
  unfold scaledWorkload scale workload
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hβ.2.2.1 a ha t ht ℓ)

lemma errl_le (hW : ∀ t, 0 ≤ t → ∀ ℓ, 0 ≤ scaledWorkload n a B t ℓ) (ℓ : Fin L) (t₀ : ℝ) :
    supNorm (fun s => scaledQueue n a B s ℓ - S.μ ℓ * scaledWorkload n a B s ℓ) t₀ ≤
      supNorm (fun s => scaledTotalQueue n a B s) t₀ +
        ENNReal.ofReal (S.μ ℓ) * supNorm (fun s => scaledTotalWorkload n a B s) t₀ := by
  apply iSup₂_le
  intro s hs
  have hq : scaledQueue n a B s ℓ ≤ scaledTotalQueue n a B s :=
    Finset.single_le_sum (f := fun ℓ => scaledQueue n a B s ℓ)
      (fun ℓ _ => queue_nonneg n a B s ℓ) (Finset.mem_univ ℓ)
  have hw : scaledWorkload n a B s ℓ ≤ scaledTotalWorkload n a B s :=
    Finset.single_le_sum (f := fun ℓ => scaledWorkload n a B s ℓ)
      (fun ℓ _ => hW s hs.1 ℓ) (Finset.mem_univ ℓ)
  have h0 := queue_nonneg n a B s ℓ
  have h1 := hW s hs.1 ℓ
  have hμ := (S.μ_pos ℓ).le
  calc ENNReal.ofReal |scaledQueue n a B s ℓ - S.μ ℓ * scaledWorkload n a B s ℓ|
      ≤ ENNReal.ofReal (|scaledTotalQueue n a B s| + S.μ ℓ * |scaledTotalWorkload n a B s|) := by
        apply ENNReal.ofReal_le_ofReal
        rw [abs_le]
        constructor
        · nlinarith [le_abs_self (scaledTotalQueue n a B s), le_abs_self (scaledTotalWorkload n a B s)]
        · nlinarith [le_abs_self (scaledTotalQueue n a B s), le_abs_self (scaledTotalWorkload n a B s)]
    _ ≤ ENNReal.ofReal |scaledTotalQueue n a B s| +
          ENNReal.ofReal (S.μ ℓ) * ENNReal.ofReal |scaledTotalWorkload n a B s| := by
        rw [← ENNReal.ofReal_mul hμ]; exact ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr <;> exact le_supNorm _ hs

lemma errW1_le (hW : ∀ t, 0 ≤ t → ∀ ℓ, 0 ≤ scaledWorkload n a B t ℓ) (t₀ : ℝ) :
    errW1 S n a B t₀ ≤ supNorm (fun s => scaledTotalWorkload n a B s) t₀ := by
  apply iSup₂_le
  intro s hs
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_supNorm _ hs)
  have h1 : 0 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), scaledWorkload n a B s ℓ :=
    Finset.sum_nonneg fun ℓ _ => hW s hs.1 ℓ
  rw [abs_of_nonneg h1]
  refine le_trans ?_ (le_abs_self _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun ℓ _ _ => hW s hs.1 ℓ)


/-! ### Measurability consequences of `aemeasurable_supNorm` -/

section meas

variable {n : ℕ} (hn : 1 ≤ n) (fn : AdversaryControl S n) {β : ControlPath L → EffortPath L}
  (hβ : β ∈ admissibleStrategies S n)
include hn hβ

lemma aem_errl (ℓ : Fin L) (t : ℝ) : AEMeasurable (fun ω => supNorm (fun s =>
    scaledQueue n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s ℓ -
      S.μ ℓ * scaledWorkload n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s ℓ) t) fn.law := by
  refine (aemeasurable_supNorm S n hn fn β hβ (Pi.single ℓ 1) (Pi.single ℓ (-S.μ ℓ)) t).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  congr 1
  funext s
  simp [Pi.single_apply, Finset.sum_add_distrib, ite_mul, sub_eq_add_neg]

lemma aem_Qtot (t : ℝ) : AEMeasurable (fun ω => supNorm (fun s =>
    scaledTotalQueue n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s) t) fn.law := by
  refine (aemeasurable_supNorm S n hn fn β hβ (fun _ => 1) (fun _ => 0) t).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  congr 1
  funext s
  simp [scaledTotalQueue]

lemma aem_Wtot (t : ℝ) : AEMeasurable (fun ω => supNorm (fun s =>
    scaledTotalWorkload n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s) t) fn.law := by
  refine (aemeasurable_supNorm S n hn fn β hβ (fun _ => 0) (fun _ => 1) t).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  congr 1
  funext s
  simp [scaledTotalWorkload]

lemma aem_errW1 (t : ℝ) : AEMeasurable (fun ω => errW1 S n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) t)
    fn.law := by
  refine (aemeasurable_supNorm S n hn fn β hβ (fun _ => 0)
    (fun ℓ => if ℓ ≠ S.first then 1 else 0) t).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [errW1]
  congr 1
  funext s
  simp [Finset.sum_filter, ite_mul]

lemma aem_errQW (t : ℝ) : AEMeasurable (fun ω => errQW S n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) t)
    fn.law := by
  unfold errQW
  exact Finset.aemeasurable_fun_sum _ fun ℓ _ => (aem_errl S hn fn hβ ℓ t).const_mul _

lemma aem_tailQ (k₀ : ℕ) : AEMeasurable (fun ω => tailQ S n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) k₀)
    fn.law := by
  unfold tailQ
  exact AEMeasurable.ennreal_tsum fun k => (aem_Qtot S hn fn hβ _).const_mul _

end meas


/-! ### Expectation-level bounds -/

section expect

variable {n : ℕ} (hn : 1 ≤ n) (fn : AdversaryControl S n)

instance law_isProb : IsProbabilityMeasure fn.law := by
  unfold AdversaryControl.law; infer_instance

include hn

omit hn in
lemma Gint_congr {a : ControlPath L} {B B' : EffortPath L} {t₀ : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → ∑ ℓ, workload n a B t ℓ = ∑ ℓ, workload n a B' t ℓ) :
    Gint n a B t₀ = Gint n a B' t₀ := by
  unfold Gint
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [scaledWorkload, scale, ← Finset.mul_sum, h t ht.1.le]

lemma lower_cost {β : ControlPath L → EffortPath L} (hβ : β ∈ admissibleStrategies S n) (t₀ : ℝ) :
    ∫⁻ ω, Gint n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) t₀ ∂fn.law ≤
      cost S n β fn + ∫⁻ ω, errQW S n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) t₀ ∂fn.law := by
  have hae := ae_ctrlPath_mem_pathSpace S n fn
  have h2 := lemma_2 S n hn fn β (betaStar S n) hβ (betaStar_admissible S n hn)
  calc ∫⁻ ω, Gint n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) t₀ ∂fn.law
      ≤ ∫⁻ ω, (pathCost S n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) +
          errQW S n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) t₀) ∂fn.law := by
        apply lintegral_mono_ae
        filter_upwards [hae, h2] with ω hω h2ω
        rw [Gint_congr (fun t ht => (h2ω t ht).symm)]
        exact lower_pathwise S n _ _ (hW_of S hβ hω) t₀
    _ = _ := lintegral_add_right' _ (aem_errQW S hn fn hβ t₀)

lemma upper_cost (k₀ : ℕ) :
    cost S n (betaStar S n) fn ≤
      ∫⁻ ω, Gint n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ ∂fn.law +
      (∫⁻ ω, errQW S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ ∂fn.law +
        ENNReal.ofReal (∑ ℓ, S.h ℓ * S.μ ℓ) *
          ∫⁻ ω, errW1 S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ ∂fn.law +
        ∫⁻ ω, tailQ S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ ∂fn.law) := by
  have hae := ae_ctrlPath_mem_pathSpace S n fn
  have hβ := betaStar_admissible S n hn
  set K := ENNReal.ofReal (∑ ℓ, S.h ℓ * S.μ ℓ)
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  calc cost S n (betaStar S n) fn
      ≤ ∫⁻ ω, (Gint n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ +
          ((errQW S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ +
            K * errW1 S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀) +
          tailQ S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀)) ∂fn.law := by
        apply lintegral_mono_ae
        filter_upwards [hae] with ω hω
        rw [← add_assoc]
        exact upper_pathwise S n _ _ (hW_of S hβ hω) k₀
    _ = _ := by
        have hg : AEMeasurable (fun ω =>
            errQW S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ +
            K * errW1 S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ +
            tailQ S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀) fn.law :=
          ((aem_errQW S hn fn hβ _).add ((aem_errW1 S hn fn hβ _).const_mul _)).add
            (aem_tailQ S hn fn hβ _)
        rw [lintegral_add_right' _ hg]
        rw [lintegral_add_right' _ (aem_tailQ S hn fn hβ _),
          lintegral_add_left' (aem_errQW S hn fn hβ _), lintegral_const_mul' _ _ hK]

/-- the expected error `𝔼[Σ h^ℓ ‖Q̂^ℓ - µ^ℓ Ŵ^ℓ‖_{t₀}]` is controlled by Lemmas 3 and 4 -/
lemma errQW_int_le {β : ControlPath L → EffortPath L} (hβ : β ∈ admissibleStrategies S n)
    {t₀ : ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hQ : ∫⁻ ω, supNorm (fun s => scaledTotalQueue n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s) t₀ ^ 2
      ∂fn.law ≤ ENNReal.ofReal C)
    (hWt : ∫⁻ ω, supNorm (fun s => scaledTotalWorkload n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s) t₀ ^ 2
      ∂fn.law ≤ ENNReal.ofReal C)
    {ε lam : ℝ} (hε : 0 ≤ ε) (hl : 0 < lam) :
    ∫⁻ ω, errQW S n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) t₀ ∂fn.law ≤
      ∑ ℓ, ENNReal.ofReal (S.h ℓ) * (ENNReal.ofReal (2 * (C + S.μ ℓ ^ 2 * C) / lam + ε) +
        ENNReal.ofReal lam * fn.law {ω | ENNReal.ofReal ε ≤ supNorm (fun s =>
          scaledQueue n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s ℓ -
            S.μ ℓ * scaledWorkload n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s ℓ) t₀}) := by
  have hae := ae_ctrlPath_mem_pathSpace S n fn
  unfold errQW
  rw [lintegral_finset_sum' _ fun ℓ _ => (aem_errl S hn fn hβ ℓ t₀).const_mul _]
  gcongr with ℓ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  apply err_bound_real _ _ (by have := sq_nonneg (S.μ ℓ); positivity) _ hε hl
  set Qn := fun ω => supNorm (fun s => scaledTotalQueue n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s) t₀
  set Wn := fun ω => supNorm (fun s => scaledTotalWorkload n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s) t₀
  have hm : ENNReal.ofReal (S.μ ℓ) ^ 2 ≠ ⊤ := by simp
  calc ∫⁻ ω, supNorm (fun s => scaledQueue n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s ℓ -
          S.μ ℓ * scaledWorkload n (fn.ctrlPath ω) (β (fn.ctrlPath ω)) s ℓ) t₀ ^ 2 ∂fn.law
      ≤ ∫⁻ ω, 2 * (Qn ω ^ 2 + ENNReal.ofReal (S.μ ℓ) ^ 2 * Wn ω ^ 2) ∂fn.law := by
        apply lintegral_mono_ae
        filter_upwards [hae] with ω hω
        refine le_trans ?_ ((sq_add_le (Qn ω) (ENNReal.ofReal (S.μ ℓ) * Wn ω)).trans_eq (by rw [mul_pow]))
        gcongr
        exact errl_le S n _ _ (hW_of S hβ hω) ℓ t₀
    _ = 2 * (∫⁻ ω, Qn ω ^ 2 ∂fn.law + ENNReal.ofReal (S.μ ℓ) ^ 2 * ∫⁻ ω, Wn ω ^ 2 ∂fn.law) := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_right' _ (((aem_Wtot S hn fn hβ t₀).pow_const 2).const_mul _),
          lintegral_const_mul' _ _ hm]
    _ ≤ 2 * (ENNReal.ofReal C + ENNReal.ofReal (S.μ ℓ) ^ 2 * ENNReal.ofReal C) := by gcongr
    _ = ENNReal.ofReal (2 * (C + S.μ ℓ ^ 2 * C)) := by
        rw [← ENNReal.ofReal_pow (S.μ_pos ℓ).le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add hC0 (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]

lemma errW1_int_le {t₀ : ℝ} {C : ℝ}
    (hWt : ∫⁻ ω, supNorm (fun s => scaledTotalWorkload n (fn.ctrlPath ω)
      (betaStar S n (fn.ctrlPath ω)) s) t₀ ^ 2 ∂fn.law ≤ ENNReal.ofReal C)
    (hC0 : 0 ≤ C) {ε lam : ℝ} (hε : 0 ≤ ε) (hl : 0 < lam) :
    ∫⁻ ω, errW1 S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) t₀ ∂fn.law ≤
      ENNReal.ofReal (C / lam + ε) + ENNReal.ofReal lam *
        fn.law {ω | ENNReal.ofReal ε ≤ errW1 S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) t₀} := by
  have hae := ae_ctrlPath_mem_pathSpace S n fn
  have hβ := betaStar_admissible S n hn
  apply err_bound_real _ _ hC0 _ hε hl
  refine le_trans (lintegral_mono_ae ?_) hWt
  filter_upwards [hae] with ω hω
  gcongr
  exact errW1_le S n _ _ (hW_of S hβ hω) t₀

lemma tailQ_int_le {c : ℝ} (hc0 : 0 ≤ c)
    (hQ : ∀ t : ℝ, 0 ≤ t → ∫⁻ ω, supNorm (fun s => scaledTotalQueue n (fn.ctrlPath ω)
      (betaStar S n (fn.ctrlPath ω)) s) t ^ 2 ∂fn.law ≤ ENNReal.ofReal (c * (t + 1) ^ 2))
    (k₀ : ℕ) :
    ∫⁻ ω, tailQ S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ ∂fn.law ≤
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-((k₀ + k : ℕ) : ℝ)) * ∑ ℓ, S.h ℓ) *
        (1 + ENNReal.ofReal (c * ((((k₀ + k : ℕ) : ℝ) + 1) + 1) ^ 2)) := by
  have hβ := betaStar_admissible S n hn
  unfold tailQ
  rw [lintegral_tsum fun k => (aem_Qtot S hn fn hβ _).const_mul _]
  gcongr with k
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  calc _ ≤ ∫⁻ ω, (1 + supNorm (fun s => scaledTotalQueue n (fn.ctrlPath ω)
          (betaStar S n (fn.ctrlPath ω)) s) (((k₀ + k : ℕ) : ℝ) + 1) ^ 2) ∂fn.law :=
        lintegral_mono fun ω => le_one_add_sq _
    _ = 1 + ∫⁻ ω, supNorm (fun s => scaledTotalQueue n (fn.ctrlPath ω)
          (betaStar S n (fn.ctrlPath ω)) s) (((k₀ + k : ℕ) : ℝ) + 1) ^ 2 ∂fn.law := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr; exact hQ _ (by positivity)

end expect


/-! ### The tail series -/

/-- real summand of the tail bound -/
noncomputable def tailR (c : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(j : ℝ)) * (∑ ℓ, S.h ℓ) * (1 + c * ((j : ℝ) + 1 + 1) ^ 2)

lemma sumH_nonneg : 0 ≤ ∑ ℓ, S.h ℓ := Finset.sum_nonneg fun ℓ _ => (S.h_pos ℓ).le

lemma tailR_nonneg {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ tailR S c j := by
  unfold tailR
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sumH_nonneg S)) (by positivity)

lemma tailR_le {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    tailR S c j ≤ (∑ ℓ, S.h ℓ) * (1 + 24 * c) * Real.exp (-1 / 2) ^ j := by
  have hx := Real.quadratic_le_exp_of_nonneg (x := ((j : ℝ) + 2) / 2) (by positivity)
  have he : Real.exp (((j : ℝ) + 2) / 2) = Real.exp ((j : ℝ) / 2) * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; ring
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hj : 1 ≤ Real.exp ((j : ℝ) / 2) := Real.one_le_exp (by positivity)
  have he3 : Real.exp ((j : ℝ) / 2) * Real.exp 1 ≤ Real.exp ((j : ℝ) / 2) * 3 :=
    mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
  have hpow : Real.exp (-1 / 2) ^ j = Real.exp (-(j : ℝ)) * Real.exp ((j : ℝ) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hsq : ((j : ℝ) + 1 + 1) ^ 2 ≤ 24 * Real.exp ((j : ℝ) / 2) := by
    have : 0 ≤ ((j : ℝ) + 2) / 2 := by positivity
    nlinarith
  have h1 : 1 + c * ((j : ℝ) + 1 + 1) ^ 2 ≤ (1 + 24 * c) * Real.exp ((j : ℝ) / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hc]
  unfold tailR
  rw [hpow]
  calc Real.exp (-(j : ℝ)) * (∑ ℓ, S.h ℓ) * (1 + c * ((j : ℝ) + 1 + 1) ^ 2)
      ≤ Real.exp (-(j : ℝ)) * (∑ ℓ, S.h ℓ) * ((1 + 24 * c) * Real.exp ((j : ℝ) / 2)) := by
        gcongr
        exact mul_nonneg (Real.exp_pos _).le (sumH_nonneg S)
    _ = _ := by ring

lemma tailR_summable {c : ℝ} (hc : 0 ≤ c) : Summable (tailR S c) :=
  Summable.of_nonneg_of_le (tailR_nonneg S hc) (tailR_le S hc)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _)

lemma tail_term {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    ENNReal.ofReal (Real.exp (-(j : ℝ)) * ∑ ℓ, S.h ℓ) *
      (1 + ENNReal.ofReal (c * ((j : ℝ) + 1 + 1) ^ 2)) = ENNReal.ofReal (tailR S c j) := by
  unfold tailR
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (sumH_nonneg S))]

lemma tail_ne_top {c : ℝ} (hc : 0 ≤ c) (k₀ : ℕ) :
    ∑' k : ℕ, ENNReal.ofReal (tailR S c (k₀ + k)) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => tailR_nonneg S hc _)
    ((tailR_summable S hc).comp_injective (add_right_injective k₀))]
  exact ENNReal.ofReal_ne_top

lemma tail_tendsto {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k₀ : ℕ => ∑' k : ℕ, ENNReal.ofReal (tailR S c (k₀ + k))) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_sum_nat_add (fun j => ENNReal.ofReal (tailR S c j))
    (by simpa using tail_ne_top S hc 0)
  convert h using 2 with k₀
  congr 1; funext k; rw [add_comm]

/-! ### Choice of the parameters -/

lemma small_choice {H A δ : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ lam > 0, ∃ ρ > 0, H * (A / lam + ε + lam * ρ) ≤ δ := by
  refine ⟨δ / (3 * (H + 1)), by positivity, 3 * (H * A + 1) / δ, by positivity,
    δ / (3 * (H + 1) * (3 * (H * A + 1) / δ)), by positivity, ?_⟩
  have h1 : H * (A / (3 * (H * A + 1) / δ)) ≤ δ / 3 := by
    rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hH hA]
  have h2 : H * (δ / (3 * (H + 1))) ≤ δ / 3 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : H * (3 * (H * A + 1) / δ * (δ / (3 * (H + 1) * (3 * (H * A + 1) / δ)))) =
      H * (δ / (3 * (H + 1))) := by
    congr 1
    field_simp
  nlinarith [h1, h2, h3]

lemma term_small {h0 H a A lam ε ρ δ : ℝ} {P : ℝ≥0∞} (hh0 : 0 ≤ h0) (hhH : h0 ≤ H)
    (ha : 0 ≤ a) (haA : a ≤ A) (hl : 0 < lam) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hP : P ≤ ENNReal.ofReal ρ) (hsmall : H * (A / lam + ε + lam * ρ) ≤ δ) :
    ENNReal.ofReal h0 * (ENNReal.ofReal (a / lam + ε) + ENNReal.ofReal lam * P) ≤
      ENNReal.ofReal δ := by
  calc ENNReal.ofReal h0 * (ENNReal.ofReal (a / lam + ε) + ENNReal.ofReal lam * P)
      ≤ ENNReal.ofReal H * (ENNReal.ofReal (A / lam + ε) + ENNReal.ofReal lam * ENNReal.ofReal ρ) := by
        gcongr
    _ = ENNReal.ofReal (H * (A / lam + ε + lam * ρ)) := by
        have hA : 0 ≤ A := ha.trans haA
        rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (hh0.trans hhH)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsmall

/-! ### Main estimates -/

section final

variable (f : (n : ℕ) → AdversaryControl S n)

lemma lemma_3' : ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t → ∀ g : AdversaryControl S n,
      ∀ β ∈ admissibleStrategies S n,
        (∫⁻ ω, supNorm (fun s => scaledTotalWorkload n (g.ctrlPath ω) (β (g.ctrlPath ω)) s) t ^ 2
            ∂g.law ≤ ENNReal.ofReal (c * (t + 1) ^ 2)) ∧
        (∫⁻ ω, supNorm (fun s => scaledTotalQueue n (g.ctrlPath ω) (β (g.ctrlPath ω)) s) t ^ 2
            ∂g.law ≤ ENNReal.ofReal (c * (t + 1) ^ 2)) := by
  obtain ⟨c0, hc0⟩ := lemma_3 S
  refine ⟨max c0 0, le_max_right _ _, fun n hn t ht g β hβ => ?_⟩
  have hm : ENNReal.ofReal (c0 * (t + 1) ^ 2) ≤ ENNReal.ofReal (max c0 0 * (t + 1) ^ 2) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact ⟨(hc0 n hn t ht g β hβ).1.trans hm, (hc0 n hn t ht g β hβ).2.trans hm⟩

lemma tailQ_int_le' {n : ℕ} (hn : 1 ≤ n) (fn : AdversaryControl S n) {c : ℝ} (hc0 : 0 ≤ c)
    (hQ : ∀ t : ℝ, 0 ≤ t → ∫⁻ ω, supNorm (fun s => scaledTotalQueue n (fn.ctrlPath ω)
      (betaStar S n (fn.ctrlPath ω)) s) t ^ 2 ∂fn.law ≤ ENNReal.ofReal (c * (t + 1) ^ 2))
    (k₀ : ℕ) :
    ∫⁻ ω, tailQ S n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) k₀ ∂fn.law ≤
      ∑' k : ℕ, ENNReal.ofReal (tailR S c (k₀ + k)) := by
  refine (tailQ_int_le S hn fn hc0 hQ k₀).trans_eq ?_
  congr 1; funext k
  exact_mod_cast tail_term S hc0 (k₀ + k)

/-- Part 1 of Theorem 1: the cost of `β*` is finite. -/
lemma cost_ne_top {n : ℕ} (hn : 1 ≤ n) (fn : AdversaryControl S n) :
    cost S n (betaStar S n) fn ≠ ⊤ := by
  obtain ⟨c, hc, h3⟩ := lemma_3' S
  have hb := betaStar_admissible S n hn
  have U := upper_cost S hn fn 0
  have hG : ∫⁻ ω, Gint n (fn.ctrlPath ω) (betaStar S n (fn.ctrlPath ω)) ((0 : ℕ) : ℝ) ∂fn.law = 0 := by
    simp [Gint]
  rw [hG, zero_add] at U
  refine ne_top_of_le_ne_top ?_ U
  have hQ := (h3 n hn 0 le_rfl fn _ hb).2
  have hW := (h3 n hn 0 le_rfl fn _ hb).1
  have E1 := errQW_int_le S hn fn hb (t₀ := ((0 : ℕ) : ℝ)) (C := c * (((0 : ℕ) : ℝ) + 1) ^ 2) (by positivity)
    (by simpa using hQ) (by simpa using hW) (ε := 1) (lam := 1) zero_le_one one_pos
  have E2 := errW1_int_le S hn fn (C := c * (((0 : ℕ) : ℝ) + 1) ^ 2) (t₀ := ((0 : ℕ) : ℝ))
    (by simpa using hW) (by positivity) (ε := 1) (lam := 1) zero_le_one one_pos
  have E3 := tailQ_int_le' S hn fn hc (fun t ht => (h3 n hn t ht fn _ hb).2) 0
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ?_ E1,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_ E2)⟩,
    ne_top_of_le_ne_top (tail_ne_top S hc 0) E3⟩
  · exact ENNReal.sum_ne_top.2 fun ℓ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩)
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩


/-- Part 2 of Theorem 1: for every `η > 0`, eventually `β*` is `η`-optimal uniformly over
admissible strategies. -/
lemma key (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ β ∈ admissibleStrategies S n,
      cost S n (betaStar S n) (f n) ≤ cost S n β (f n) + ENNReal.ofReal η := by
  obtain ⟨c, hc, h3⟩ := lemma_3' S
  obtain ⟨k₀, hk₀T, hk₀1⟩ := ((ENNReal.tendsto_nhds_zero.1 (tail_tendsto S hc)
    (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.2 (by positivity))).and
    (eventually_ge_atTop 1)).exists
  have hk₀ : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀1
  set C := c * ((k₀ : ℝ) + 1) ^ 2 with hCdef
  have hC : 0 ≤ C := by positivity
  set δ := η / (4 * ((Fintype.card (Fin L) : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set H := ∑ ℓ, S.h ℓ
  have hH : 0 ≤ H := sumH_nonneg S
  set A := ∑ ℓ, 2 * (C + S.μ ℓ ^ 2 * C)
  have hAℓ : ∀ ℓ, 0 ≤ 2 * (C + S.μ ℓ ^ 2 * C) := fun ℓ => by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun ℓ _ => hAℓ ℓ
  set Kr := ∑ ℓ, S.h ℓ * S.μ ℓ
  have hK : 0 ≤ Kr := Finset.sum_nonneg fun ℓ _ => mul_nonneg (S.h_pos ℓ).le (S.μ_pos ℓ).le
  obtain ⟨ε, hε, lam, hlam, ρ, hρ, hs⟩ := small_choice hH hA hδ
  obtain ⟨ε', hε', lam', hlam', ρ', hρ', hs'⟩ := small_choice hK hC hδ
  have e4 := Filter.eventually_all.2 fun ℓ => ENNReal.tendsto_nhds_zero.1
    (lemma_4 S f k₀ hk₀ ℓ ε hε) _ (ENNReal.ofReal_pos.2 hρ)
  have e5 := ENNReal.tendsto_nhds_zero.1 (lemma_5 S f k₀ hk₀ (ε' / 2) (half_pos hε'))
    _ (ENNReal.ofReal_pos.2 hρ')
  filter_upwards [e4, e5, eventually_ge_atTop 1] with n h4 h5 hn β hβ
  have hb := betaStar_admissible S n hn
  have hk₀0 : (0 : ℝ) ≤ k₀ := hk₀.le
  -- the two error sums
  have hsum : ∀ γ ∈ admissibleStrategies S n,
      ∫⁻ ω, errQW S n ((f n).ctrlPath ω) (γ ((f n).ctrlPath ω)) k₀ ∂(f n).law ≤
        ∑ _ℓ : Fin L, ENNReal.ofReal δ := by
    intro γ hγ
    refine (errQW_int_le S hn (f n) hγ hC (by simpa [hCdef] using (h3 n hn k₀ hk₀0 (f n) γ hγ).2)
      (by simpa [hCdef] using (h3 n hn k₀ hk₀0 (f n) γ hγ).1) hε.le hlam).trans ?_
    gcongr with ℓ _
    refine term_small (S.h_pos ℓ).le (Finset.single_le_sum (f := S.h)
      (fun i _ => (S.h_pos i).le) (Finset.mem_univ ℓ)) (hAℓ ℓ)
      (Finset.single_le_sum (f := fun i => 2 * (C + S.μ i ^ 2 * C)) (fun i _ => hAℓ i)
        (Finset.mem_univ ℓ)) hlam hε.le hρ.le ?_ hs
    exact (le_iSup₂ (f := fun γ (_ : γ ∈ admissibleStrategies S n) => (f n).law {ω |
      ENNReal.ofReal ε ≤ supNorm (fun s => scaledQueue n ((f n).ctrlPath ω) (γ ((f n).ctrlPath ω)) s ℓ -
        S.μ ℓ * scaledWorkload n ((f n).ctrlPath ω) (γ ((f n).ctrlPath ω)) s ℓ) k₀}) γ hγ).trans (h4 ℓ)
  have hLδ : ∑ _ℓ : Fin L, ENNReal.ofReal δ = ENNReal.ofReal ((Fintype.card (Fin L) : ℝ) * δ) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hδ.le)]
    simp
  -- the `Σ_{ℓ ≥ 2} Ŵ` error
  have hW1 : ENNReal.ofReal Kr *
      ∫⁻ ω, errW1 S n ((f n).ctrlPath ω) (betaStar S n ((f n).ctrlPath ω)) k₀ ∂(f n).law ≤
        ENNReal.ofReal δ := by
    refine (mul_le_mul' le_rfl (errW1_int_le S hn (f n)
      (by simpa [hCdef] using (h3 n hn k₀ hk₀0 (f n) _ hb).1) hC hε'.le hlam')).trans ?_
    refine term_small hK le_rfl hC le_rfl hlam' hε'.le hρ'.le ?_ hs'
    refine le_trans (measure_mono ?_) h5
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hε').2 (half_lt_self hε')) ?_
    exact hω
  have hT := (tailQ_int_le' S hn (f n) hc (fun t ht => (h3 n hn t ht (f n) _ hb).2) k₀).trans hk₀T
  have U := upper_cost S hn (f n) k₀
  have Lo := lower_cost S hn (f n) hβ k₀
  have hfin : ((Fintype.card (Fin L) : ℝ) * δ + ((Fintype.card (Fin L) : ℝ) * δ + δ + η / 4)) ≤ η := by
    have hL : (0 : ℝ) ≤ Fintype.card (Fin L) := by positivity
    rw [hδdef]
    rw [show (Fintype.card (Fin L) : ℝ) * (η / (4 * ((Fintype.card (Fin L) : ℝ) + 1))) +
        ((Fintype.card (Fin L) : ℝ) * (η / (4 * ((Fintype.card (Fin L) : ℝ) + 1))) +
          η / (4 * ((Fintype.card (Fin L) : ℝ) + 1)) + η / 4) =
        η * ((2 * (Fintype.card (Fin L) : ℝ) + 1) / (4 * ((Fintype.card (Fin L) : ℝ) + 1)) + 1 / 4) by
      field_simp; ring]
    have : (2 * (Fintype.card (Fin L) : ℝ) + 1) / (4 * ((Fintype.card (Fin L) : ℝ) + 1)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  calc cost S n (betaStar S n) (f n)
      ≤ (cost S n β (f n) + ∫⁻ ω, errQW S n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) k₀ ∂(f n).law) +
        (∫⁻ ω, errQW S n ((f n).ctrlPath ω) (betaStar S n ((f n).ctrlPath ω)) k₀ ∂(f n).law +
          ENNReal.ofReal Kr *
            ∫⁻ ω, errW1 S n ((f n).ctrlPath ω) (betaStar S n ((f n).ctrlPath ω)) k₀ ∂(f n).law +
          ∫⁻ ω, tailQ S n ((f n).ctrlPath ω) (betaStar S n ((f n).ctrlPath ω)) k₀ ∂(f n).law) := by
        refine U.trans ?_
        gcongr
    _ ≤ (cost S n β (f n) + ENNReal.ofReal ((Fintype.card (Fin L) : ℝ) * δ)) +
        (ENNReal.ofReal ((Fintype.card (Fin L) : ℝ) * δ) + ENNReal.ofReal δ +
          ENNReal.ofReal (η / 4)) := by
        rw [← hLδ]
        gcongr
        · exact hsum β hβ
        · exact hsum _ hb
    _ = cost S n β (f n) + ENNReal.ofReal ((Fintype.card (Fin L) : ℝ) * δ +
          ((Fintype.card (Fin L) : ℝ) * δ + δ + η / 4)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        ring
    _ ≤ _ := by gcongr

end final

end T1Red
end HighUncertHT.Game

open HighUncertHT.Game in
theorem solution {L : ℕ} (S : Setting L) (f : (n : ℕ) → AdversaryControl S n) :
    (∀ n : ℕ, 1 ≤ n → cost S n (betaStar S n) (f n) ≠ ⊤) ∧
    Filter.Tendsto (fun n => (⨅ β ∈ admissibleStrategies S n, cost S n β (f n)).toReal -
        (cost S n (betaStar S n) (f n)).toReal) Filter.atTop (nhds 0) := by
  refine ⟨fun n hn => T1Red.cost_ne_top S hn (f n), ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [T1Red.key S f (ε / 2) (half_pos hε), Filter.eventually_ge_atTop 1] with n hk hn
  have hcs := T1Red.cost_ne_top S hn (f n)
  have hb := betaStar_admissible S n hn
  have hV : (⨅ β ∈ admissibleStrategies S n, cost S n β (f n)) ≤ cost S n (betaStar S n) (f n) :=
    iInf₂_le _ hb
  have hV' : cost S n (betaStar S n) (f n) ≤
      (⨅ β ∈ admissibleStrategies S n, cost S n β (f n)) + ENNReal.ofReal (ε / 2) := by
    have : cost S n (betaStar S n) (f n) - ENNReal.ofReal (ε / 2) ≤
        ⨅ β ∈ admissibleStrategies S n, cost S n β (f n) :=
      le_iInf₂ fun β hβ => tsub_le_iff_right.2 (hk β hβ)
    exact tsub_le_iff_right.1 this
  have hVt := ne_top_of_le_ne_top hcs hV
  have a1 := ENNReal.toReal_mono hcs hV
  have a2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hVt, ENNReal.ofReal_ne_top⟩) hV'
  rw [ENNReal.toReal_add hVt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at a2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith
