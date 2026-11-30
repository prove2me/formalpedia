-- Prove2me | solution 1 for FoundationsRL.E2DStructured.dec_le_decHull_of_finite_space
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:39.584161+00:00
-- url     : https://prove2.me/submissions/fae18655-a091-414c-a747-bdde69f01502

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull
import Theorems.hex_4f.hex_92.Thm_FoundationsRL_E2DStructured_finite_measure_eq_sum_dirac
import Theorems.hex_ac.hex_f6.Thm_FoundationsRL_E2DStructured_dec_le_decHull_of_finite_class

open MeasureTheory
open scoped ENNReal
open FoundationsRL.E2DStructured

namespace FspaceAux

noncomputable def muW {D : Type*} [MeasurableSpace D] [Fintype D] (w : D → ℝ) : Measure D :=
  ∑ e, ENNReal.ofReal (w e) • Measure.dirac e

theorem lintegral_muW {D : Type*} [MeasurableSpace D] [Fintype D] (w : D → ℝ)
    (h : D → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, h x ∂(muW w) = ∑ e, ENNReal.ofReal (w e) * h e := by
  unfold muW
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' e hh, smul_eq_mul]

theorem muW_univ {D : Type*} [MeasurableSpace D] [Fintype D] (w : D → ℝ)
    (hw : w ∈ stdSimplex ℝ D) : muW w Set.univ = 1 := by
  have := lintegral_muW w (fun _ => 1) measurable_const
  rw [lintegral_const, one_mul] at this
  simp only [mul_one] at this
  rw [this, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw.1 i), hw.2, ENNReal.ofReal_one]

noncomputable def pW {D : Type*} [MeasurableSpace D] [Fintype D] (w : D → ℝ)
    (hw : w ∈ stdSimplex ℝ D) : ProbabilityMeasure D :=
  ⟨muW w, ⟨muW_univ w hw⟩⟩

noncomputable def psi {D : Type*} [Fintype D] (γ : ℝ) (fhat f w : D → ℝ) : ℝ :=
  ∑ e, w e * (maxValue f - f e - γ * (f e - fhat e) ^ 2)

theorem objective_eq {D : Type*} [MeasurableSpace D] [Fintype D] (γ : ℝ) (fhat f : D → ℝ)
    (hfhat : Measurable fhat) (hf : Measurable f) (w : D → ℝ) (hw : w ∈ stdSimplex ℝ D)
    (p : ProbabilityMeasure D) (hp : (p : Measure D) = muW w) :
    decObjective γ f fhat p = ((psi γ fhat f w : ℝ) : EReal) := by
  have hM : ∀ e, f e ≤ maxValue f := fun e => le_ciSup (Set.finite_range f).bddAbove e
  have hA : expectedGap f p = ENNReal.ofReal (∑ e, w e * (maxValue f - f e)) := by
    unfold expectedGap
    rw [hp, lintegral_muW w _ (by fun_prop), ENNReal.ofReal_sum_of_nonneg
      (fun e _ => mul_nonneg (hw.1 e) (sub_nonneg.2 (hM e)))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (hw.1 e)]
  have hB : sqError p f fhat = ENNReal.ofReal (∑ e, w e * (f e - fhat e) ^ 2) := by
    unfold sqError
    rw [hp, lintegral_muW w _ (by fun_prop), ENNReal.ofReal_sum_of_nonneg
      (fun e _ => mul_nonneg (hw.1 e) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (hw.1 e)]
  unfold decObjective
  rw [hA, hB, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun e _ => mul_nonneg (hw.1 e) (sub_nonneg.2 (hM e))),
    max_eq_left (Finset.sum_nonneg fun e _ => mul_nonneg (hw.1 e) (sq_nonneg _)),
    ← EReal.coe_mul, ← EReal.coe_sub]
  congr 1
  unfold psi
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem dec_mono {D : Type*} [MeasurableSpace D] (γ : ℝ) {G F : Set (D → ℝ)} (h : G ⊆ F)
    (g : D → ℝ) : dec γ G g ≤ dec γ F g := by
  unfold dec decGame
  exact iInf_mono fun p => biSup_mono fun f hf => h hf

theorem decHull_mono {D : Type*} [MeasurableSpace D] (γ : ℝ) {G F : Set (D → ℝ)} (h : G ⊆ F) :
    decHull γ G ≤ decHull γ F := by
  unfold decHull
  refine iSup₂_le fun g hg => ?_
  exact (dec_mono γ h g).trans
    (le_iSup₂ (f := fun g (_ : g ∈ convexHull ℝ F) => dec γ F g) g (convexHull_mono h hg))

theorem dec_eq_top_of_isEmpty {D : Type*} [MeasurableSpace D] [IsEmpty D] (γ : ℝ)
    (F : Set (D → ℝ)) (g : D → ℝ) : dec γ F g = ⊤ := by
  haveI : IsEmpty (ProbabilityMeasure D) := ⟨fun p => by
    have h1 := p.prop.measure_univ
    rw [Set.univ_eq_empty_iff.2 inferInstance, measure_empty] at h1
    exact zero_ne_one h1⟩
  unfold dec
  exact iInf_of_empty _

end FspaceAux

open FspaceAux in
theorem solution {D : Type*} [MeasurableSpace D] [Finite D]
    (F : Set (D → ℝ)) (hF : IsRewardClass F) (hne : F.Nonempty)
    (γ : ℝ) (hγ : 0 < γ) (fhat : D → ℝ) (hfhat : Measurable fhat) :
    dec γ F fhat ≤ decHull γ F := by
  classical
  have := Fintype.ofFinite D
  obtain ⟨f0, hf0⟩ := hne
  rcases isEmpty_or_nonempty D with hD | hD
  · have h1 : dec γ F f0 ≤ decHull γ F :=
      le_iSup₂ (f := fun g (_ : g ∈ convexHull ℝ F) => dec γ F g) f0 (subset_convexHull ℝ F hf0)
    rw [dec_eq_top_of_isEmpty γ F f0] at h1
    exact le_top.trans h1
  obtain ⟨e0⟩ := hD
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  induction c using EReal.rec with
  | bot => exact absurd hc (not_lt_bot)
  | top => exact le_top
  | coe c =>
  -- finite subfamilies
  have step : ∀ u : Finset ↥F, (stdSimplex ℝ D ∩
      ⋂ i ∈ u, {w : D → ℝ | psi γ fhat (i : D → ℝ) w ≤ c}).Nonempty := by
    intro u
    rcases u.eq_empty_or_nonempty with hu | hu
    · refine ⟨Pi.single e0 1, single_mem_stdSimplex ℝ e0, ?_⟩
      simp [hu]
    set G : Set (D → ℝ) := (↑) '' (u : Set ↥F) with hGdef
    have hGF : G ⊆ F := by
      rintro _ ⟨i, _, rfl⟩; exact i.2
    have hGne : G.Nonempty := by
      obtain ⟨i, hi⟩ := hu; exact ⟨i, i, hi, rfl⟩
    have hGfin : G.Finite := (u.finite_toSet).image _
    have hGbdd : ∀ f ∈ G, ∃ C : ℝ, ∀ π, |f π| ≤ C := by
      intro f _
      obtain ⟨C, hC⟩ := (Set.finite_range fun π => |f π|).bddAbove
      exact ⟨C, fun π => hC ⟨π, rfl⟩⟩
    have hGR : IsRewardClass G := fun f hf => hF f (hGF hf)
    have hlt : dec γ G fhat < (c : EReal) :=
      lt_of_le_of_lt ((dec_le_decHull_of_finite_class G hGR hGne hGfin hGbdd γ hγ fhat hfhat).trans
        (decHull_mono γ hGF)) hc
    unfold dec at hlt
    obtain ⟨p, hp⟩ := iInf_lt_iff.1 hlt
    obtain ⟨w, hw⟩ := finite_measure_eq_sum_dirac (p : Measure D)
    have hsum : ∑ e, w e = 1 := by
      have h1 : (p : Measure D) Set.univ = 1 := measure_univ
      rw [hw] at h1
      simpa [Measure.coe_finset_sum, Finset.sum_apply] using h1
    have hwfin : ∀ e, w e ≠ ∞ := fun e =>
      ne_top_of_le_ne_top (by rw [hsum]; exact ENNReal.one_ne_top)
        (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ e))
    set w' : D → ℝ := fun e => (w e).toReal with hw'
    have hw'S : w' ∈ stdSimplex ℝ D := by
      refine ⟨fun e => ENNReal.toReal_nonneg, ?_⟩
      rw [hw', ← ENNReal.toReal_sum (fun e _ => hwfin e), hsum, ENNReal.toReal_one]
    have hpw : (p : Measure D) = muW w' := by
      rw [hw]; unfold muW
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hw', ENNReal.ofReal_toReal (hwfin e)]
    refine ⟨w', hw'S, ?_⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro i hi
    have hiG : (i : D → ℝ) ∈ G := ⟨i, hi, rfl⟩
    have h1 : decObjective γ (i : D → ℝ) fhat p ≤ decGame γ G fhat p :=
      le_iSup₂ (f := fun f (_ : f ∈ G) => decObjective γ f fhat p) _ hiG
    rw [objective_eq γ fhat _ hfhat (hF _ i.2).1 w' hw'S p hpw] at h1
    exact EReal.coe_le_coe_iff.1 (le_of_lt (lt_of_le_of_lt h1 hp))
  have hclosed : ∀ i : ↥F, IsClosed {w : D → ℝ | psi γ fhat (i : D → ℝ) w ≤ c} := by
    intro i
    refine isClosed_le ?_ continuous_const
    unfold psi
    fun_prop
  obtain ⟨w, hwS, hwI⟩ := (isCompact_stdSimplex ℝ D).inter_iInter_nonempty _ hclosed step
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hwI
  calc dec γ F fhat ≤ decGame γ F fhat (pW w hwS) := iInf_le _ _
    _ ≤ (c : EReal) := by
      refine iSup₂_le fun f hf => ?_
      rw [objective_eq γ fhat f hfhat (hF f hf).1 w hwS (pW w hwS) rfl]
      exact EReal.coe_le_coe_iff.2 (hwI ⟨f, hf⟩)
