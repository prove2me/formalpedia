-- Prove2me | solution 1 for RandomIsetThreshold.Degree.eq_75
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:42.842125+00:00
-- url     : https://prove2.me/submissions/5dc7a187-7b7b-4f50-b2b9-6e0c191a285a

import Mathlib
import Definitions.hex_cc.hex_d7.Def_RandomIsetThreshold_Degree_Hypergraph
import Definitions.hex_0f.hex_fa.Def_TalagrandConc_ConvexHull_Basic
import Theorems.hex_47.hex_3e.Thm_TalagrandConc1995_thm4_1_1_convex_hull_faithful
section
open MeasureTheory
namespace RandomIsetThreshold.Degree
namespace TalAux
theorem indep_empty {n r : ℕ} (hr : 1 ≤ r) (G : Cube n r) : Independent G ∅ := by
  intro e _ hsub
  have : e.val = ∅ := Finset.subset_empty.mp hsub
  have h2 := e.property
  rw [this] at h2
  simp at h2
  omega
theorem indep_mono {n r : ℕ} (G : Cube n r) {I J : Finset (Fin n)} (hJ : J ⊆ I)
    (hI : Independent G I) : Independent G J :=
  fun e he hsub => hI e he (hsub.trans hJ)
theorem alpha_spec {n r : ℕ} (hr : 1 ≤ r) (G : Cube n r) :
    (∃ I, Independent G I ∧ I.card = independenceNumber G) ∧
      ∀ I, Independent G I → I.card ≤ independenceNumber G := by
  classical
  have key : ∀ (S : Finset ℕ), S.Nonempty →
      (S.max.getD 0 ∈ S) ∧ ∀ a ∈ S, a ≤ S.max.getD 0 := by
    intro S hS
    obtain ⟨m, hm⟩ := Finset.max_of_nonempty hS
    rw [hm]
    refine ⟨Finset.mem_of_max hm, fun a ha => ?_⟩
    exact Finset.le_max_of_eq ha hm
  have hne : ((Finset.univ.filter (Independent G)).image Finset.card).Nonempty := by
    refine ⟨(∅ : Finset (Fin n)).card, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
    simpa using indep_empty hr G
  have hdef : independenceNumber G =
      ((Finset.univ.filter (Independent G)).image Finset.card).max.getD 0 := by
    unfold independenceNumber; congr
  obtain ⟨h1, h2⟩ := key _ hne
  rw [hdef]
  refine ⟨?_, fun I hI => h2 _ (Finset.mem_image.mpr ⟨I, by simpa using hI, rfl⟩)⟩
  obtain ⟨I, hI, hc⟩ := Finset.mem_image.mp h1
  exact ⟨I, by simpa using hI, hc⟩
theorem exists_indep_card {n r : ℕ} (hr : 1 ≤ r) (G : Cube n r) (c : ℕ)
    (hc : c ≤ independenceNumber G) : ∃ I, Independent G I ∧ I.card = c := by
  obtain ⟨⟨I, hI, hcard⟩, _⟩ := alpha_spec hr G
  obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq (s := I) (n := c) (by omega)
  exact ⟨J, indep_mono G hJI hI, hJc⟩
noncomputable def owner {n r : ℕ} (hr : 1 ≤ r) (e : Edge n r) : Fin n :=
  e.val.max' (Finset.card_pos.mp (by rw [e.property]; omega))
theorem owner_mem {n r : ℕ} (hr : 1 ≤ r) (e : Edge n r) : owner hr e ∈ e.val :=
  Finset.max'_mem _ _
noncomputable def Phi {n r : ℕ} (hr : 1 ≤ r) (x : Fin n → Cube n r) : Cube n r :=
  fun e => x (owner hr e) e
theorem map_Phi {n r : ℕ} (hr : 1 ≤ r) (p : unitInterval) :
    Measure.map (Phi hr) (Measure.pi fun _ : Fin n => graphLaw n r p) = graphLaw n r p := by
  classical
  have hm : Measurable (Phi hr (n := n)) := Measurable.of_discrete
  symm
  unfold graphLaw
  apply Measure.pi_eq
  intro s _
  rw [Measure.map_apply hm MeasurableSet.of_discrete]
  have hpre : (Phi hr) ⁻¹' (Set.univ.pi s) = Set.univ.pi
      (fun i : Fin n => Set.univ.pi (fun e : Edge n r => if owner hr e = i then s e else Set.univ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Phi]
    constructor
    · intro h i e
      split_ifs with he
      · subst he; exact h e
      · trivial
    · intro h e
      have := h (owner hr e) e
      simpa using this
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  have : ∀ i : Fin n, (ProbabilityTheory.bernoulliMeasure true false p)
      (if owner hr e = i then s e else Set.univ) =
      if owner hr e = i then (ProbabilityTheory.bernoulliMeasure true false p) (s e) else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_eq]
  simp
end TalAux
end RandomIsetThreshold.Degree
end
section
open MeasureTheory
namespace RandomIsetThreshold.Degree
namespace TalAux
theorem sum_ge_of_mem_V {n r : ℕ} (hr : 1 ≤ r) (t : ℝ)
    (A : Set (Fin n → Cube n r)) (hA : ∀ y ∈ A, (independenceNumber (Phi hr y) : ℝ) ≤ t)
    (x : Fin n → Cube n r) (I : Finset (Fin n)) (hI : Independent (Phi hr x) I)
    (v : Fin n → ℝ) (hv : v ∈ TalagrandConc.ConvexHull.V A x) :
    (I.card : ℝ) - t ≤ ∑ i ∈ I, v i := by
  classical
  unfold TalagrandConc.ConvexHull.V at hv
  have hlin : IsLinearMap ℝ (fun w : Fin n → ℝ => ∑ i ∈ I, w i) :=
    { map_add := fun a b => by simp [Finset.sum_add_distrib]
      map_smul := fun c a => by simp [Finset.mul_sum] }
  refine (convexHull_min ?_ (convex_halfSpace_ge hlin ((I.card : ℝ) - t))) hv
  intro w hw
  obtain ⟨h01, y, hyA, hy⟩ := hw
  show (I.card : ℝ) - t ≤ ∑ i ∈ I, w i
  set I' := I.filter (fun i => x i = y i) with hI'
  have hindep : Independent (Phi hr y) I' := by
    intro e he hsub
    have hown : owner hr e ∈ I' := hsub (owner_mem hr e)
    have hxy : x (owner hr e) = y (owner hr e) := (Finset.mem_filter.mp hown).2
    have : Phi hr x e = true := by
      unfold Phi; rw [hxy]; exact he
    exact hI e this (hsub.trans (Finset.filter_subset _ _))
  have hcard : (I'.card : ℝ) ≤ t := by
    have := (alpha_spec hr (Phi hr y)).2 I' hindep
    exact le_trans (by exact_mod_cast this) (hA y hyA)
  have hsplit : (I.card : ℝ) = I'.card + (I.filter (fun i => ¬ x i = y i)).card := by
    have := Finset.card_filter_add_card_filter_not (s := I) (fun i => x i = y i)
    exact_mod_cast this.symm
  have hge : ((I.filter (fun i => ¬ x i = y i)).card : ℝ) ≤ ∑ i ∈ I, w i := by
    calc ((I.filter (fun i => ¬ x i = y i)).card : ℝ)
        = ∑ i ∈ I, (if ¬ x i = y i then (1 : ℝ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ I, w i := by
          apply Finset.sum_le_sum
          intro i _
          rcases h01 i with h0 | h1
          · have := hy i h0
            simp [this, h0]
          · split_ifs <;> linarith
  linarith
theorem sumsq_ge {n r : ℕ} (hr : 1 ≤ r) (t : ℝ)
    (A : Set (Fin n → Cube n r)) (hA : ∀ y ∈ A, (independenceNumber (Phi hr y) : ℝ) ≤ t)
    (x : Fin n → Cube n r) (I : Finset (Fin n)) (hI : Independent (Phi hr x) I)
    (hpos : 0 < I.card) (ht : t < I.card)
    (v : Fin n → ℝ) (hv : v ∈ TalagrandConc.ConvexHull.V A x) :
    ((I.card : ℝ) - t) ^ 2 / I.card ≤ ∑ i, v i ^ 2 := by
  have h1 := sum_ge_of_mem_V hr t A hA x I hI v hv
  have h2 : (∑ i ∈ I, v i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, v i ^ 2 := sq_sum_le_card_mul_sum_sq
  have h3 : ∑ i ∈ I, v i ^ 2 ≤ ∑ i, v i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have hc : (0 : ℝ) < I.card := by exact_mod_cast hpos
  rw [div_le_iff₀ hc]
  have : ((I.card : ℝ) - t) ^ 2 ≤ (∑ i ∈ I, v i) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) h1
  nlinarith
end TalAux
end RandomIsetThreshold.Degree
end
section
open MeasureTheory
open scoped ENNReal
namespace RandomIsetThreshold.Degree
namespace TalAux
theorem eq75_main (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (s u : ℝ) (hs : 0 < s) (hu : 0 < u)
    (hTal : ∀ (A : Set (Fin n → Cube n r)), MeasurableSet A →
      Measurable (fun x => TalagrandConc.ConvexHull.fc A x) →
      (∫⁻ x, ENNReal.ofReal (Real.exp ((TalagrandConc.ConvexHull.fc A x).toReal ^ 2 / 4))
        ∂(Measure.pi fun _ : Fin n => graphLaw n r p)) ≤
          ((Measure.pi fun _ : Fin n => graphLaw n r p) A)⁻¹) :
    (graphLaw n r p).real {G | (independenceNumber G : ℝ) ≤ s - u} *
      (graphLaw n r p).real {G | s ≤ (independenceNumber G : ℝ)} ≤
        Real.exp (-u ^ 2 / (4 * s)) := by
  have hr1 : 1 ≤ r := by omega
  have hexp : 0 ≤ Real.exp (-u ^ 2 / (4 * s)) := (Real.exp_pos _).le
  by_cases hus : s < u
  · have : {G : Cube n r | (independenceNumber G : ℝ) ≤ s - u} = ∅ := by
      ext G; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have : (0 : ℝ) ≤ independenceNumber G := Nat.cast_nonneg _
      linarith
    rw [this]; simpa using hexp
  push Not at hus
  set P := Measure.pi fun _ : Fin n => graphLaw n r p with hP
  set A : Set (Fin n → Cube n r) := {x | (independenceNumber (Phi hr1 x) : ℝ) ≤ s - u} with hAdef
  set B : Set (Fin n → Cube n r) := {x | s ≤ (independenceNumber (Phi hr1 x) : ℝ)} with hBdef
  have hm : Measurable (Phi hr1 (n := n)) := Measurable.of_discrete
  have htrans : ∀ X : Set (Cube n r), (graphLaw n r p).real X = P.real (Phi hr1 ⁻¹' X) := by
    intro X
    rw [← map_Phi hr1 p, map_measureReal_apply hm MeasurableSet.of_discrete]
  rw [htrans, htrans]
  change P.real A * P.real B ≤ _
  by_cases hA0 : P A = 0
  · simp [Measure.real, hA0]; exact hexp
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hA0 (by rw [h]; simp)
  have hATop : P A ≠ ⊤ := measure_ne_top _ _
  set c0 := ENNReal.ofReal (Real.exp (u ^ 2 / (4 * s))) with hc0
  have hpt : ∀ x ∈ B, c0 ≤
      ENNReal.ofReal (Real.exp ((TalagrandConc.ConvexHull.fc A x).toReal ^ 2 / 4)) := by
    intro x hx
    have hx' : s ≤ (independenceNumber (Phi hr1 x) : ℝ) := hx
    set c := ⌈s⌉₊ with hcdef
    have hcα : c ≤ independenceNumber (Phi hr1 x) := Nat.ceil_le.mpr hx'
    obtain ⟨I, hI, hIc⟩ := exists_indep_card hr1 (Phi hr1 x) c hcα
    have hcpos : 0 < c := Nat.ceil_pos.mpr hs
    have hsc : s ≤ (c : ℝ) := Nat.le_ceil s
    have hkey : ∀ v ∈ TalagrandConc.ConvexHull.V A x, u ^ 2 / s ≤ ∑ i, v i ^ 2 := by
      intro v hv
      have := sumsq_ge hr1 (s - u) A (fun y hy => hy) x I hI (by omega)
        (by rw [hIc]; linarith) v hv
      rw [hIc] at this
      refine le_trans ?_ this
      have hcR : (0 : ℝ) < c := by exact_mod_cast hcpos
      rw [div_le_div_iff₀ hs hcR]
      have ha : 0 ≤ (c : ℝ) - s := sub_nonneg.mpr hsc
      have h1 := mul_nonneg (mul_nonneg ha ha) hs.le
      have h2 := mul_nonneg ha (mul_nonneg hu.le (by linarith : (0:ℝ) ≤ 2 * s - u))
      nlinarith [h1, h2]
    have hlow : ENNReal.ofReal (Real.sqrt (u ^ 2 / s)) ≤ TalagrandConc.ConvexHull.fc A x := by
      unfold TalagrandConc.ConvexHull.fc
      refine le_iInf₂ (fun v hv => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hkey v hv)))
    have hfin : TalagrandConc.ConvexHull.fc A x ≠ ⊤ := by
      obtain ⟨y, hy⟩ := hAne
      have hmem : (fun _ : Fin n => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.V A x := by
        apply subset_convexHull
        exact ⟨fun i => Or.inr rfl, y, hy, fun i h => absurd h one_ne_zero⟩
      apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      unfold TalagrandConc.ConvexHull.fc
      exact iInf₂_le _ hmem
    have hreal : Real.sqrt (u ^ 2 / s) ≤ (TalagrandConc.ConvexHull.fc A x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlow
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ Real.sqrt (u ^ 2 / s) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (u ^ 2 / s) ^ 2 = u ^ 2 / s := Real.sq_sqrt (by positivity)
    have : Real.sqrt (u ^ 2 / s) ^ 2 ≤ (TalagrandConc.ConvexHull.fc A x).toReal ^ 2 :=
      pow_le_pow_left₀ h0 hreal 2
    rw [hsq] at this
    have : u ^ 2 / (4 * s) = (u ^ 2 / s) / 4 := by field_simp
    rw [this]; linarith
  have hint : c0 * P B ≤ (P A)⁻¹ := by
    rw [← lintegral_indicator_const MeasurableSet.of_discrete]
    refine le_trans (lintegral_mono (fun x => ?_)) (hTal A MeasurableSet.of_discrete Measurable.of_discrete)
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; exact hpt x hx
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have h1 : c0 * (P A * P B) ≤ 1 := by
    calc c0 * (P A * P B) = P A * (c0 * P B) := by ring
      _ ≤ P A * (P A)⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel hA0 hATop
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  simp only [ENNReal.toReal_one] at h2
  change Real.exp (u ^ 2 / (4 * s)) * (P.real A * P.real B) ≤ 1 at h2
  have he : Real.exp (-u ^ 2 / (4 * s)) = (Real.exp (u ^ 2 / (4 * s)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hE := Real.exp_pos (u ^ 2 / (4 * s))
  rw [he]
  calc P.real A * P.real B = (Real.exp (u ^ 2 / (4 * s)))⁻¹ *
        (Real.exp (u ^ 2 / (4 * s)) * (P.real A * P.real B)) := by field_simp
    _ ≤ (Real.exp (u ^ 2 / (4 * s)))⁻¹ * 1 := by gcongr
    _ = _ := mul_one _
end TalAux
end RandomIsetThreshold.Degree
end
open MeasureTheory
open scoped ENNReal BigOperators
theorem solution
(n r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1) (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    (RandomIsetThreshold.Degree.graphLaw n r p).real {G | (RandomIsetThreshold.Degree.independenceNumber G : ℝ) ≤ s - u} *
      (RandomIsetThreshold.Degree.graphLaw n r p).real {G | s ≤ (RandomIsetThreshold.Degree.independenceNumber G : ℝ)} ≤
        Real.exp (-u ^ 2 / (4 * s)) :=
  RandomIsetThreshold.Degree.TalAux.eq75_main n r hr p s u hs hu
    (fun A hA hfc => (TalagrandConc1995.thm4_1_1_convex_hull_faithful
      (RandomIsetThreshold.Degree.graphLaw n r p) A hA hfc).1)
