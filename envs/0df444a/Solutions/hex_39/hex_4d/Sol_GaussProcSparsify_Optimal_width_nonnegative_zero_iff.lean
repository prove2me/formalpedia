-- Prove2me | solution 1 for GaussProcSparsify.Optimal.width_nonnegative_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:38:43.641804+00:00
-- url     : https://prove2.me/submissions/545b8c30-c249-40fc-99b2-b5790a803a81

import Mathlib
import Definitions.hex_87.hex_de.Def_GaussProcSparsify_Optimal_Gaussian

open MeasureTheory ProbabilityTheory GaussProcSparsify.Optimal

namespace F7_Width

lemma integrable_inner {n : ℕ} (t : Vec n) :
    Integrable (fun g : Vec n => inner ℝ g t) (gaussian n) := by
  unfold gaussian
  exact (IsGaussian.integrable_id (μ := stdGaussian (Vec n))).inner_const t

lemma integral_inner_zero {n : ℕ} (t : Vec n) :
    ∫ g, inner ℝ g t ∂gaussian n = 0 := by
  have h := integral_strongDual_stdGaussian (E := Vec n) (innerSL ℝ t)
  unfold gaussian
  simpa [innerSL_apply_apply, real_inner_comm] using h

lemma integral_abs_pos {n : ℕ} (d : Vec n) (hd : d ≠ 0) :
    0 < ∫ g, |inner ℝ g d| ∂gaussian n := by
  have hint : Integrable (fun g : Vec n => |inner ℝ g d|) (gaussian n) := (integrable_inner d).abs
  rcases (integral_nonneg (fun g => abs_nonneg (inner ℝ g d)) : (0:ℝ) ≤ _).lt_or_eq with h | h
  · exact h
  exfalso
  have hz : (fun g : Vec n => |inner ℝ g d|) =ᵐ[gaussian n] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun g => abs_nonneg _) hint).1 h.symm
  have hz' : (innerSL ℝ d : Vec n → ℝ) =ᵐ[stdGaussian (Vec n)] (fun _ => (0:ℝ)) := by
    filter_upwards [hz] with g hg
    simp only [Pi.zero_apply, abs_eq_zero] at hg
    rw [innerSL_apply_apply, real_inner_comm]; exact hg
  have hv := variance_dual_stdGaussian (E := Vec n) (innerSL ℝ d)
  rw [variance_congr hz', innerSL_apply_norm] at hv
  have h0 := variance_zero (stdGaussian (Vec n))
  rw [show (0 : Vec n → ℝ) = fun _ => (0:ℝ) from rfl] at h0
  rw [h0] at hv
  have : ‖d‖ ^ 2 ≠ 0 := by positivity
  exact this hv.symm

lemma integral_max_pos {n : ℕ} (s t : Vec n) (hst : s ≠ t) :
    0 < ∫ g, max (inner ℝ g s) (inner ℝ g t) ∂gaussian n := by
  have hpt : ∀ g : Vec n, max (inner ℝ g s) (inner ℝ g t) =
      (inner ℝ g s + inner ℝ g t) / 2 + |inner ℝ g (s - t)| / 2 := by
    intro g
    rw [inner_sub_right]
    rcases le_total (inner ℝ g s) (inner ℝ g t) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  simp_rw [hpt]
  have h1 := integrable_inner s
  have h2 := integrable_inner t
  have h3 := (integrable_inner (s - t)).abs
  rw [integral_add (f := fun g => (inner ℝ g s + inner ℝ g t) / 2)
    (g := fun g => |inner ℝ g (s - t)| / 2) ((h1.add h2).div_const 2) (h3.div_const 2),
    integral_div, integral_div, integral_add h1 h2, integral_inner_zero, integral_inner_zero]
  have := integral_abs_pos (s - t) (sub_ne_zero.2 hst)
  simp only [add_zero, zero_div, zero_add]
  positivity

end F7_Width

open F7_Width in
theorem solution {n : ℕ} (T : Set (Vec n)) (hT : T.Nonempty) :
    0 ≤ gaussianWidth T ∧ (gaussianWidth T = 0 ↔ ∃ t : Vec n, T = {t}) := by
  obtain ⟨t0, ht0⟩ := hT
  have hnn : 0 ≤ gaussianWidth T := by
    unfold gaussianWidth HighDimProb.RandomProcesses.processESup
    refine le_iSup_of_le ⟨{⟨t0, ht0⟩}, Finset.singleton_nonempty _⟩ ?_
    simp only [Finset.sup'_singleton]
    rw [integral_inner_zero]; simp
  refine ⟨hnn, ⟨fun h => ?_, fun ⟨t, ht⟩ => ?_⟩⟩
  · by_contra hne
    have hsub : ¬ T.Subsingleton := fun hs =>
      hne (Set.exists_eq_singleton_iff_nonempty_subsingleton.2 ⟨⟨t0, ht0⟩, hs⟩)
    obtain ⟨s, hs, t, ht, hst⟩ := Set.not_subsingleton_iff.1 hsub
    have hle : ((∫ g, max (inner ℝ g s) (inner ℝ g t) ∂gaussian n : ℝ) : EReal) ≤
        gaussianWidth T := by
      unfold gaussianWidth HighDimProb.RandomProcesses.processESup
      classical
      refine le_iSup_of_le ⟨{⟨s, hs⟩, ⟨t, ht⟩}, Finset.insert_nonempty _ _⟩ ?_
      apply le_of_eq; congr 1; congr 1; funext g
      apply le_antisymm
      · exact max_le (Finset.le_sup' (b := (⟨s, hs⟩ : T)) (fun x : T => inner ℝ g (x : Vec n)) (by simp))
          (Finset.le_sup' (b := (⟨t, ht⟩ : T)) (fun x : T => inner ℝ g (x : Vec n)) (by simp))
      · refine Finset.sup'_le _ _ fun x hx => ?_
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact le_max_left _ _
        · rw [Finset.mem_singleton.1 hx]; exact le_max_right _ _
    rw [h] at hle
    have := integral_max_pos s t hst
    have : ((∫ g, max (inner ℝ g s) (inner ℝ g t) ∂gaussian n : ℝ) : EReal) ≤ ((0:ℝ) : EReal) := hle
    rw [EReal.coe_le_coe_iff] at this
    linarith
  · subst ht
    refine le_antisymm ?_ hnn
    unfold gaussianWidth HighDimProb.RandomProcesses.processESup
    refine iSup_le fun T0 => ?_
    have hc : (fun g : Vec n => T0.1.sup' T0.2 (fun x : ({t} : Set (Vec n)) => inner ℝ g (x : Vec n))) =
        fun g => inner ℝ g t := by
      funext g
      have : (fun x : ({t} : Set (Vec n)) => inner ℝ g (x : Vec n)) = fun _ => inner ℝ g t := by
        funext x; rw [Set.mem_singleton_iff.1 x.2]
      rw [this, Finset.sup'_const]
    rw [hc, integral_inner_zero]; simp
