-- Prove2me | solution 1 for FoundationsML.MultiClass.empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:15:50.451455+00:00
-- url     : https://prove2.me/submissions/9f5d776f-bacb-4ef7-9a05-3dfb0a984ed9

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Theorems.hex_cf.hex_39.Thm_FoundationsML_MultiClass_empirical_rademacher_le_sqrt_pi_div_two_gaussian

open MeasureTheory ProbabilityTheory Real FoundationsML.MultiClass Finset

theorem solution {Z : Type*} (m : ℕ) (hm : 0 < m) (S : Fin m → Z) (G : Set (Z → ℝ))
    (hG : G.Nonempty) (hb : ∃ B : ℝ, ∀ f ∈ G, ∀ i, |f (S i)| ≤ B) :
    EmpiricalRademacherComplexity G S ≤
      Real.sqrt (π / 2) * ∫ g : Fin m → ℝ,
        (⨆ f : G, (1 / (m : ℝ)) * ∑ i, g i * (f : Z → ℝ) (S i))
          ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  classical
  obtain ⟨B, hB⟩ := hb
  have : Nonempty G := hG.to_subtype
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ hG.some_mem ⟨0, hm⟩)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set γ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1 with hγ
  let L : (Z → ℝ) → (Fin m → ℝ) → ℝ := fun f g => (1 / (m : ℝ)) * ∑ i, g i * f (S i)
  let A : (Fin m → ℝ) → ℝ := fun d => (1 / (m : ℝ)) * ∑ i, |d i| * B
  have hLA : ∀ f ∈ G, ∀ g, |L f g| ≤ A g := by
    intro f hf g
    simp only [L, A, abs_mul, abs_of_pos (one_div_pos.2 hm')]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => ?_)) (by positivity)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB f hf i) (abs_nonneg _)
  have hLsub : ∀ f ∈ G, ∀ g g', L f g ≤ L f g' + A (g - g') := by
    intro f hf g g'
    have h := (le_abs_self _).trans (hLA f hf (g - g'))
    have e : L f (g - g') = L f g - L f g' := by
      simp only [L, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub]
    linarith
  have hAle : ∀ d : Fin m → ℝ, A d ≤ B * ‖d‖ := by
    intro d
    calc A d ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, ‖d‖ * B :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs (d i)) ▸ norm_le_pi_norm d i) hB0) (by positivity)
      _ = B * ‖d‖ := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hAint : Integrable A γ := by
    refine Integrable.const_mul (integrable_finsetSum _ fun i _ => ?_) _
    refine Integrable.mul_const ?_ _
    exact ((memLp_id_gaussianReal 1).comp_measurePreserving
      (measurePreserving_eval _ i)).integrable le_rfl |>.abs
  have hbdd : ∀ g, BddAbove (Set.range fun f : G => L f g) := by
    intro g; refine ⟨A g, ?_⟩; rintro _ ⟨f, rfl⟩; exact (le_abs_self _).trans (hLA f f.2 g)
  let Sg : (Fin m → ℝ) → ℝ := fun g => ⨆ f : G, L f g
  have hSle : ∀ g g', Sg g ≤ Sg g' + A (g - g') := by
    intro g g'
    exact ciSup_le fun f => (hLsub f f.2 g g').trans
      (add_le_add (le_ciSup (hbdd g') f) le_rfl)
  have hSlip : LipschitzWith B.toNNReal Sg := by
    refine LipschitzWith.of_le_add_mul' _ fun g g' => ?_
    rw [dist_eq_norm]
    exact (hSle g g').trans (add_le_add le_rfl (hAle _))
  have hSabs : ∀ g, |Sg g| ≤ A g := by
    intro g; rw [abs_le]; constructor
    · have := (neg_abs_le _).trans (le_ciSup (hbdd g) ⟨_, hG.some_mem⟩)
      exact (neg_le_neg (hLA _ hG.some_mem g)).trans this
    · exact ciSup_le fun f => (le_abs_self _).trans (hLA f f.2 g)
  have hSint : Integrable Sg γ :=
    hAint.mono' hSlip.continuous.aestronglyMeasurable (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]; exact hSabs g)
  -- signs
  let R : (Fin m → Bool) → (Z → ℝ) → ℝ := fun σ f =>
    (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * f (S i)
  have hRb : ∀ σ, BddAbove (R σ '' G) := by
    intro σ; refine ⟨(1 / (m : ℝ)) * ∑ _i : Fin m, B, ?_⟩; rintro _ ⟨f, hf, rfl⟩
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => ?_)) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; split_ifs <;> simp [hB f hf i]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hex : ∀ σ, ∃ f ∈ G, sSup (R σ '' G) - δ < R σ f := by
    intro σ
    obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hG.image _) (show sSup (R σ '' G) - δ < sSup (R σ '' G) by linarith)
    exact ⟨f, hf, h⟩
  choose fσ hfσG hfσ using hex
  let F : Finset (Z → ℝ) := univ.image fσ
  have hFG : ∀ f ∈ F, f ∈ G := by
    intro f hf; simp only [F, mem_image, mem_univ, true_and] at hf
    obtain ⟨σ, rfl⟩ := hf; exact hfσG σ
  have hFne : F.Nonempty := ⟨_, mem_image_of_mem fσ (mem_univ (fun _ => true))⟩
  have h1 := empirical_rademacher_le_sqrt_pi_div_two_gaussian m hm S F hFne
  have hkey : ∀ σ, sSup (R σ '' G) - δ ≤ sSup (R σ '' (F : Set (Z → ℝ))) := fun σ =>
    (hfσ σ).le.trans (le_csSup ((F.finite_toSet.image _).bddAbove)
      ⟨fσ σ, mem_image_of_mem fσ (mem_univ σ), rfl⟩)
  have hE : EmpiricalRademacherComplexity G S - δ ≤ EmpiricalRademacherComplexity (↑F) S := by
    simp only [EmpiricalRademacherComplexity]
    have := mul_le_mul_of_nonneg_left (sum_le_sum fun σ (_ : σ ∈ univ) => hkey σ)
      (show (0 : ℝ) ≤ 1 / 2 ^ m by positivity)
    rw [sum_sub_distrib, mul_sub] at this
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul] at this
    push_cast at this
    have e : (1 : ℝ) / 2 ^ m * (2 ^ m * δ) = δ := by field_simp
    rw [e] at this; exact this
  have hFint : Integrable (fun g => F.sup' hFne (fun f => L f g)) γ := by
    refine hAint.mono' ?_ (ae_of_all _ fun g => ?_)
    · refine (Continuous.finset_sup'_apply hFne fun f _ => ?_).aestronglyMeasurable
      exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul continuous_const)
    · obtain ⟨f, hf, hfe⟩ := exists_mem_eq_sup' hFne (fun f => L f g)
      rw [Real.norm_eq_abs, hfe]; exact hLA f (hFG f hf) g
  have hI : ∫ g, F.sup' hFne (fun f => L f g) ∂γ ≤ ∫ g, Sg g ∂γ :=
    integral_mono hFint hSint fun g => sup'_le _ _ fun f hf => le_ciSup (hbdd g) ⟨f, hFG f hf⟩
  have := h1.trans (mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _))
  linarith
