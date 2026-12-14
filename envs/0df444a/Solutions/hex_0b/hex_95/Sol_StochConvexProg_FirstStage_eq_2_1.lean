-- Prove2me | solution 1 for StochConvexProg.FirstStage.eq_2_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:55.561611+00:00
-- url     : https://prove2.me/submissions/52e03a1a-a1e5-41e0-b919-21722e4764be

import Mathlib
import Definitions.hex_e4.hex_ff.Def_StochConvexProg_FirstStage_Problem
import Definitions.hex_0a.hex_fd.Def_DupacovaWets_Consistency_expect
import Definitions.hex_45.hex_6c.Def_StochConvexProg_FirstStage_FirstStage

open MeasureTheory StochConvexProg.FirstStage
open scoped ENNReal

private lemma measurable_eval_convex {S : Type*} [MeasurableSpace S] {σ : Measure S}
    {n : ℕ} (z : Lp (Fin n → ℝ) ⊤ σ) (g : S → (Fin n → ℝ) → ℝ)
    (hconv : ∀ s, ConvexOn ℝ Set.univ (g s))
    (hm : ∀ y, Measurable fun s => g s y) :
    Measurable fun s => g s (z s) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun y s => g s y)
    (fun s => continuousOn_univ.mp ((hconv s).continuousOn isOpen_univ)) hm
  exact h.comp ((Lp.stronglyMeasurable z).measurable.prodMk measurable_id)

private lemma integrable_eval_convex {S : Type*} [MeasurableSpace S] {σ : Measure S}
    {n : ℕ} (z : Lp (Fin n → ℝ) ⊤ σ) (g : S → (Fin n → ℝ) → ℝ)
    (hconv : ∀ s, ConvexOn ℝ Set.univ (g s))
    (hm : Measurable fun s => g s (z s))
    (hi : ∀ y, Integrable (fun s => g s y) σ) :
    Integrable (fun s => g s (z s)) σ := by
  classical
  let R := lpNorm z ∞ σ
  let V := Set.univ.pi (fun _ : Fin n => ({-R, R} : Set ℝ))
  have hV : V.Finite := Set.Finite.pi fun _ => (Set.finite_singleton R).insert (-R)
  let B := fun s => ∑ v ∈ hV.toFinset, |g s v|
  have hB : Integrable B σ :=
    integrable_finsetSum hV.toFinset (f := fun v s => |g s v|) fun v _ => (hi v).abs
  have upper (s : S) (y : Fin n → ℝ) (hy : ‖y‖ ≤ R) : g s y ≤ B s := by
    have hyV : y ∈ convexHull ℝ V := by
      apply mem_convexHull_pi
      intro i _
      rw [convexHull_pair, segment_eq_uIcc]
      apply Set.Icc_subset_uIcc
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y i).trans hy)
    obtain ⟨v, hv, hvy⟩ := (hconv s).exists_ge_of_mem_convexHull (Set.subset_univ V) hyV
    exact hvy.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun v => |g s v|) (fun _ _ => abs_nonneg _) (hV.mem_toFinset.mpr hv)))
  have hz : ∀ᵐ s ∂σ, ‖z s‖ ≤ R := ae_le_lpNorm_exponent_top (Lp.memLp z)
  refine integrable_of_le_of_le hm.aestronglyMeasurable ?_ ?_
    (((hi 0).add (hi 0)).sub hB) hB
  · filter_upwards [hz] with s hs
    have hn := upper s (-(z s)) (by rwa [norm_neg])
    have hmid := (hconv s).2 (Set.mem_univ (z s)) (Set.mem_univ (-(z s)))
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_neg, add_neg_cancel, smul_eq_mul] at hmid
    change g s 0 + g s 0 - B s ≤ g s (z s)
    linarith
  · filter_upwards [hz] with s hs using upper s (z s) hs

private lemma expect_if_feasible {S : Type*} [MeasurableSpace S] {σ : Measure S}
    (P : S → Prop) [DecidablePred P] (hP : MeasurableSet {s | P s})
    (g : S → ℝ) (hm : Measurable g) (hi : Integrable g σ)
    [Decidable (∀ᵐ s ∂σ, P s)] :
    DupacovaWets.Consistency.expect σ (fun s => if P s then (g s : EReal) else ⊤) =
      if (∀ᵐ s ∂σ, P s) then ((∫ s, g s ∂σ : ℝ) : EReal) else ⊤ := by
  let G := fun s => if P s then (g s : EReal) else ⊤
  unfold DupacovaWets.Consistency.expect
  by_cases hp : ∀ᵐ s ∂σ, P s
  · have hpos : (∫⁻ s, (G s).toENNReal ∂σ) = ∫⁻ s, ENNReal.ofReal (g s) ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [hp] with s hs
      simp [G, hs]
    have hneg : (∫⁻ s, (-G s).toENNReal ∂σ) = ∫⁻ s, ENNReal.ofReal (-g s) ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [hp] with s hs
      simp only [G, if_pos hs, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    have finite (f : S → ℝ) (hf : Integrable f σ) :
        (∫⁻ s, ENNReal.ofReal (f s) ∂σ) ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono ?_) hf.hasFiniteIntegral)
      intro s
      change ENNReal.ofReal (f s) ≤ ‖f s‖ₑ
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [hpos, hneg, if_neg (finite g hi), if_pos hp,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
      EReal.coe_ennreal_toReal (finite g hi),
      EReal.coe_ennreal_toReal (finite (fun s => -g s) hi.neg)]
  · have hmeas : Measurable fun s => (G s).toENNReal := by
      simp only [G, apply_ite EReal.toENNReal, EReal.real_coe_toENNReal, EReal.toENNReal_top]
      exact Measurable.ite hP hm.ennreal_ofReal measurable_const
    have hinf : (∫⁻ s, (G s).toENNReal ∂σ) = ∞ := by
      by_contra h
      apply hp
      filter_upwards [ae_lt_top hmeas h] with s hs
      by_contra hn
      simp [G, hn, EReal.toENNReal_top] at hs
    rw [if_pos hinf, if_neg hp]

theorem solution {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ]
    {n₁ n₂ m₁ m₂ : ℕ} (pr : Problem S σ n₁ n₂ m₁ m₂) :
    ∀ (x : StochConvexProg.Duality.XSpace σ n₁ n₂) (u : StochConvexProg.Duality.USpace σ m₁ m₂),
      pr.F x u = pr.F₁ x.1 u.1 + DupacovaWets.Consistency.expect σ (fun s => pr.F₂ s x.1 (x.2 s) (u.2 s)) := by
  classical
  intro x u
  let A := (AffineMap.const ℝ (Fin n₂ → ℝ) x.1).prod (AffineMap.id ℝ (Fin n₂ → ℝ))
  let g := fun s y => pr.f₂₀ s x.1 y
  have hc (s : S) : ConvexOn ℝ Set.univ (g s) :=
    (pr.f₂₀_convex s).comp_affineMap A
  have hm := measurable_eval_convex x.2 g hc (pr.f₂₀_measurable x.1)
  have hi := integrable_eval_convex x.2 g hc hm (pr.f₂₀_integrable x.1)
  let P := fun s => x.2 s ∈ pr.C₂ ∧ ∀ i, pr.f₂ i s x.1 (x.2 s) ≤ u.2 s i
  have hP : MeasurableSet {s | P s} := by
    refine (pr.C₂_closed.measurableSet.preimage (Lp.stronglyMeasurable x.2).measurable).inter ?_
    change MeasurableSet {s | ∀ i, pr.f₂ i s x.1 (x.2 s) ≤ u.2 s i}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hm' := measurable_eval_convex x.2 (fun s y => pr.f₂ i s x.1 y)
      (fun s => (pr.f₂_convex i s).comp_affineMap A) (pr.f₂_measurable i x.1)
    exact measurableSet_le hm' ((measurable_pi_apply i).comp (Lp.stronglyMeasurable u.2).measurable)
  have he := expect_if_feasible P hP _ hm hi
  unfold Problem.F Problem.Feasible Problem.F₁ Problem.F₂
  rw [he, ← and_assoc]
  by_cases h₁ : x.1 ∈ pr.C₁ ∧ ∀ i, pr.f₁ i x.1 ≤ u.1 i <;>
    by_cases h₂ : ∀ᵐ s ∂σ, P s <;>
    unfold P at h₂ ⊢ <;> simp [h₁, h₂, g, EReal.coe_add]
