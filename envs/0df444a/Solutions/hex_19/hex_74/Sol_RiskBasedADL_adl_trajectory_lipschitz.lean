-- Prove2me | solution 1 for RiskBasedADL.adl_trajectory_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:29:01.22755+00:00
-- url     : https://prove2.me/submissions/dff77f18-a016-4d93-b4b4-11f59a06a3db

import Mathlib
import Definitions.hex_55.hex_7c.Def_RiskBasedADL_Mechanism

open Filter Topology

namespace RBADL_MECH
open RiskBasedADL

variable {n : ℕ}

lemma totalQ_eq (F : Mechanism n) (h9 : AssumptionA9 F) (s : State n) (Q : ℝ) (h0 : 0 ≤ Q)
    (hT : Q ≤ s.totalQ) : (F Q s).totalQ = s.totalQ - Q := by
  have h := (h9 s Q h0 hT).2.2
  simp only [Mechanism.x, Finset.sum_sub_distrib] at h
  unfold State.totalQ; linarith

lemma F_zero_q (F : Mechanism n) (h9 : AssumptionA9 F) (s : State n) (i : Fin n) :
    (F 0 s).q i = s.q i := by
  have hT : (0:ℝ) ≤ s.totalQ := Finset.sum_nonneg (fun j _ => s.property.1 j)
  obtain ⟨_, hb, hsum⟩ := h9 s 0 le_rfl hT
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hb j).1)).1 hsum i (Finset.mem_univ i)
  simp only [Mechanism.x] at this; linarith

lemma step_bounds (F : Mechanism n) (h9 : AssumptionA9 F) (h10 : AssumptionA10 F) (s : State n)
    (u h : ℝ) (hu : 0 ≤ u) (hh : 0 ≤ h) (huh : u + h ≤ s.totalQ) (i : Fin n) :
    (F (u + h) s).q i ≤ (F u s).q i ∧ (F u s).q i - h ≤ (F (u + h) s).q i := by
  have hpi := h10 s u h hu hh huh
  have hT := totalQ_eq F h9 s u hu (by linarith)
  have hA := h9 (F u s) h hh (by rw [hT]; linarith)
  rw [hpi]
  obtain ⟨_, hb, hsum⟩ := hA
  have hxi := (hb i).1
  have hle : F.x (F u s) h i ≤ h := by
    have := Finset.single_le_sum (f := fun j => F.x (F u s) h j) (fun j _ => (hb j).1)
      (Finset.mem_univ i)
    rwa [hsum] at this
  simp only [Mechanism.x] at hxi hle
  constructor <;> linarith

lemma traj_anti (F : Mechanism n) (h9 : AssumptionA9 F) (h10 : AssumptionA10 F) (s : State n)
    (i : Fin n) {w w' : ℝ} (hw : 0 ≤ w) (hww' : w ≤ w') (hw' : w' ≤ s.totalQ) :
    (F w' s).q i ≤ (F w s).q i ∧ (F w s).q i - (w' - w) ≤ (F w' s).q i := by
  have := step_bounds F h9 h10 s w (w' - w) hw (by linarith) (by linarith) i
  rwa [show w + (w' - w) = w' by ring] at this

lemma traj_cont (F : Mechanism n) (h9 : AssumptionA9 F) (h10 : AssumptionA10 F) (s : State n)
    (i : Fin n) : ContinuousOn (fun w => (F w s).q i) (Set.Icc 0 s.totalQ) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  rcases le_total a b with h | h
  · have := traj_anti F h9 h10 s i ha.1 h hb.2
    rw [abs_lt] at hab ⊢; constructor <;> linarith
  · have := traj_anti F h9 h10 s i hb.1 h ha.2
    rw [abs_lt] at hab ⊢; constructor <;> linarith

lemma lam_lt_iff (pτ : ℝ) (hpτ : 0 < pτ) (s : State n) (i j : Fin n) :
    s.lam pτ i < s.lam pτ j ↔ s.q i * s.E j < s.q j * s.E i := by
  have hEi : 0 < s.E i := s.property.2 i
  have hEj : 0 < s.E j := s.property.2 j
  unfold State.lam
  rw [div_lt_div_iff₀ hEi hEj]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Key lemma: an account strictly below some other account's leverage at the end of the
trajectory was never touched. -/
lemma below_untouched (pτ : ℝ) (hpτ : 0 < pτ) (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (h11 : AssumptionA11 pτ F) (s : State n) (u : ℝ) (hu : 0 ≤ u)
    (huT : u ≤ s.totalQ) (i j : Fin n) (hij : (F u s).lam pτ i < (F u s).lam pτ j) :
    (F u s).q i = s.q i := by
  set g : Fin n → ℝ → ℝ := fun k w => (F w s).q k with hg
  have hE : ∀ w, 0 ≤ w → w ≤ s.totalQ → (F w s).E = s.E := fun w h0 h1 => (h9 s w h0 h1).1
  have Ei : 0 < s.E i := s.property.2 i
  have Ej : 0 < s.E j := s.property.2 j
  -- leverage comparison along the trajectory in multiplied-out form
  have lamiff : ∀ w, 0 ≤ w → w ≤ s.totalQ →
      ((F w s).lam pτ i < (F w s).lam pτ j ↔ g i w * s.E j < g j w * s.E i) := by
    intro w h0 h1
    rw [lam_lt_iff pτ hpτ, hE w h0 h1]
  have hcont : ∀ k, ContinuousOn (g k) (Set.Icc 0 u) :=
    fun k => (traj_cont F h9 h10 s k).mono (Set.Icc_subset_Icc le_rfl huT)
  set K : Set ℝ := Set.Icc 0 u ∩ g i ⁻¹' {g i u} with hK
  have Kc : IsClosed K := (hcont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have Kne : K.Nonempty := ⟨u, ⟨hu, le_rfl⟩, rfl⟩
  have Kbdd : BddBelow K := ⟨0, fun w hw => hw.1.1⟩
  set b := sInf K with hb
  have bK : b ∈ K := Kc.csInf_mem Kne Kbdd
  have hbu : b ≤ u := bK.1.2
  have hb0 : 0 ≤ b := bK.1.1
  have gbu : g i b = g i u := bK.2
  -- on [b,u] the account i is constant
  by_cases hb0' : b = 0
  · have : g i 0 = g i u := by rw [← hb0']; exact gbu
    have h0 := F_zero_q F h9 s i
    simp only [hg] at this h0
    rw [← this, h0]
  have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb0')
  have hDu : g i u * s.E j < g j u * s.E i := (lamiff u hu huT).1 hij
  have gjbu : g j u ≤ g j b := (traj_anti F h9 h10 s j hb0 hbu huT).1
  set D := g j b * s.E i - g i b * s.E j with hD
  have hDpos : 0 < D := by
    have : g j u * s.E i ≤ g j b * s.E i := mul_le_mul_of_nonneg_right gjbu Ei.le
    rw [hD, gbu]; linarith
  set w0 := max 0 (b - D / (2 * s.E j)) with hw0
  have hc : 0 < D / (2 * s.E j) := by positivity
  have w0b : w0 < b := max_lt hbpos (by linarith)
  have w00 : 0 ≤ w0 := le_max_left _ _
  have w0ge : b - D / (2 * s.E j) ≤ w0 := le_max_right _ _
  -- below-max on [w0, b]
  have below : ∀ w, w0 ≤ w → w ≤ b → g i w * s.E j < g j w * s.E i := by
    intro w hw1 hw2
    have h0 : 0 ≤ w := le_trans w00 hw1
    obtain ⟨a1, _⟩ := traj_anti F h9 h10 s j h0 hw2 (le_trans hbu huT)
    obtain ⟨_, a2⟩ := traj_anti F h9 h10 s i h0 hw2 (le_trans hbu huT)
    simp only [hg] at a1 a2 ⊢
    have e1 : (F b s).q j * s.E i ≤ (F w s).q j * s.E i := mul_le_mul_of_nonneg_right a1 Ei.le
    have e2 : (F w s).q i * s.E j ≤ ((F b s).q i + (b - w)) * s.E j :=
      mul_le_mul_of_nonneg_right (by linarith) Ej.le
    have e3 : (b - w) * s.E j ≤ D / 2 := by
      have : b - w ≤ D / (2 * s.E j) := by linarith
      calc (b - w) * s.E j ≤ D / (2 * s.E j) * s.E j := mul_le_mul_of_nonneg_right this Ej.le
        _ = D / 2 := by field_simp
    simp only [hD, hg] at e3 hDpos
    nlinarith
  -- i is constant on [w0, b]
  set S0 : Set ℝ := g i ⁻¹' {g i w0} with hS0
  have hsub : Set.Icc w0 b ⊆ S0 := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · have hc' : ContinuousOn (g i) (Set.Icc w0 b) :=
        (hcont i).mono (Set.Icc_subset_Icc w00 hbu)
      have := hc'.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := g i w0))
      rwa [Set.inter_comm] at this
    · rfl
    · intro x ⟨hxS, hx1, hx2⟩
      have hx0 : 0 ≤ x := le_trans w00 hx1
      have hxT : x ≤ s.totalQ := by linarith
      have hbel := below x hx1 hx2.le
      have hnot : i ∉ (F x s).maxSet pτ := by
        intro hm
        have h1 := hm j
        have h2 := (lam_lt_iff pτ hpτ (F x s) i j).2
        rw [hE x hx0 hxT] at h2
        exact absurd h1 (not_le.2 (h2 hbel))
      obtain ⟨δ, hδ, hδx⟩ := h11 (F x s)
      rw [mem_nhdsGT_iff_exists_Ioo_subset]
      refine ⟨x + min δ (b - x), by simp only [Set.mem_Ioi]; have := lt_min hδ (sub_pos.2 hx2); linarith, ?_⟩
      intro y ⟨hy1, hy2⟩
      have hyδ : y - x < δ := by have := min_le_left δ (b - x); linarith
      have hyb : y - x < b - x := by have := min_le_right δ (b - x); linarith
      have hz := hδx (y - x) (by linarith) hyδ i hnot
      have hpi := h10 s x (y - x) hx0 (by linarith) (by linarith)
      rw [show x + (y - x) = y by ring] at hpi
      simp only [Mechanism.x] at hz
      have hxS' : (F x s).q i = (F w0 s).q i := hxS
      show (F y s).q i = (F w0 s).q i
      rw [hpi]; linarith
  have : g i b = g i w0 := hsub ⟨w0b.le, le_rfl⟩
  have w0K : w0 ∈ K := ⟨⟨w00, le_trans w0b.le hbu⟩, by
    show g i w0 = g i u; rw [← this, gbu]⟩
  have := csInf_le Kbdd w0K
  linarith

lemma lam_le_init (pτ : ℝ) (hpτ : 0 < pτ) (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (s : State n) (u : ℝ) (hu : 0 ≤ u) (huT : u ≤ s.totalQ) (i : Fin n) :
    (F u s).lam pτ i ≤ s.lam pτ i := by
  have hq : (F u s).q i ≤ s.q i := by
    have := (traj_anti F h9 h10 s i le_rfl hu huT).1
    rwa [F_zero_q F h9 s i] at this
  have hE : (F u s).E = s.E := (h9 s u hu huT).1
  have hEi : 0 < s.E i := s.property.2 i
  unfold State.lam; rw [hE]; gcongr

lemma lam_eq_of_q (pτ : ℝ) (F : Mechanism n) (h9 : AssumptionA9 F) (s : State n) (u : ℝ)
    (hu : 0 ≤ u) (huT : u ≤ s.totalQ) (i : Fin n) (hq : (F u s).q i = s.q i) :
    (F u s).lam pτ i = s.lam pτ i := by
  have hE : (F u s).E = s.E := (h9 s u hu huT).1
  unfold State.lam; rw [hE, hq]

lemma claim1 (pτ : ℝ) (hpτ : 0 < pτ) (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (h11 : AssumptionA11 pτ F)
    (s : State n) (Q₁ : ℝ) (hQ₁ : 0 < Q₁) (hQ₁' : Q₁ < s.totalQ) (i : Fin n)
    (hi : s.lam pτ i < (F Q₁ s).maxLam pτ) :
    F.x s Q₁ i = 0 := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun k => (F Q₁ s).lam pτ k)
  have h1 := lam_le_init pτ hpτ F h9 h10 s Q₁ hQ₁.le hQ₁'.le i
  have hlt : (F Q₁ s).lam pτ i < (F Q₁ s).lam pτ j := by
    have : (F Q₁ s).lam pτ j = (F Q₁ s).maxLam pτ := hj
    linarith
  have := below_untouched pτ hpτ F h9 h10 h11 s Q₁ hQ₁.le hQ₁'.le i j hlt
  simp only [Mechanism.x]; linarith

lemma claim2 (pτ : ℝ) (hpτ : 0 < pτ) (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (h11 : AssumptionA11 pτ F)
    (s : State n) (Q₁ : ℝ) (hQ₁ : 0 ≤ Q₁) (hQ₁' : Q₁ ≤ s.totalQ) (i : Fin n)
    (hi : (F Q₁ s).maxLam pτ ≤ s.lam pτ i) :
    (F Q₁ s).lam pτ i = (F Q₁ s).maxLam pτ := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  have hle : (F Q₁ s).lam pτ i ≤ (F Q₁ s).maxLam pτ :=
    le_ciSup (f := fun k => (F Q₁ s).lam pτ k) (Finite.bddAbove_range _) i
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun k => (F Q₁ s).lam pτ k)
    have hlt' : (F Q₁ s).lam pτ i < (F Q₁ s).lam pτ j := by
      have : (F Q₁ s).lam pτ j = (F Q₁ s).maxLam pτ := hj
      linarith
    have hq := below_untouched pτ hpτ F h9 h10 h11 s Q₁ hQ₁ hQ₁' i j hlt'
    have := lam_eq_of_q pτ F h9 s Q₁ hQ₁ hQ₁' i hq
    linarith
  · exact heq


open MeasureTheory

lemma x_props (F : Mechanism n) (h9 : AssumptionA9 F) (h10 : AssumptionA10 F) (s : State n)
    (i : Fin n) :
    (∀ Q ∈ Set.Icc 0 s.totalQ, 0 ≤ F.x s Q i) ∧
    MonotoneOn (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) ∧
    ∀ a ∈ Set.Icc 0 s.totalQ, ∀ b ∈ Set.Icc 0 s.totalQ, |F.x s a i - F.x s b i| ≤ |a - b| := by
  refine ⟨fun Q hQ => (h9 s Q hQ.1 hQ.2).2.1 i |>.1, fun a ha b hb hab => ?_, fun a ha b hb => ?_⟩
  · have := (traj_anti F h9 h10 s i ha.1 hab hb.2).1
    simp only [Mechanism.x]; linarith
  · simp only [Mechanism.x]
    rcases le_total a b with h | h
    · have := traj_anti F h9 h10 s i ha.1 h hb.2
      rw [abs_le, abs_of_nonpos (by linarith)]; constructor <;> linarith
    · have := traj_anti F h9 h10 s i hb.1 h ha.2
      rw [abs_le, abs_of_nonneg (by linarith)]; constructor <;> linarith

theorem A12 (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (s : State n) :
    (∀ i, (∀ Q ∈ Set.Icc 0 s.totalQ, 0 ≤ F.x s Q i) ∧
      MonotoneOn (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) ∧
      LipschitzOnWith 1 (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) ∧
      AbsolutelyContinuousOnInterval (fun Q => F.x s Q i) 0 s.totalQ) ∧
    ∀ᵐ Q ∂(volume.restrict (Set.Icc 0 s.totalQ)),
      (∀ i, DifferentiableAt ℝ (fun Q => F.x s Q i) Q ∧
        0 ≤ deriv (fun Q => F.x s Q i) Q ∧ deriv (fun Q => F.x s Q i) Q ≤ 1) ∧
      ∑ i, deriv (fun Q => F.x s Q i) Q = 1 := by
  have hT0 : (0:ℝ) ≤ s.totalQ := Finset.sum_nonneg (fun j _ => s.property.1 j)
  have hlip : ∀ i, LipschitzOnWith 1 (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) := by
    intro i
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact (x_props F h9 h10 s i).2.2 a ha b hb
  refine ⟨fun i => ⟨(x_props F h9 h10 s i).1, (x_props F h9 h10 s i).2.1, hlip i, ?_⟩, ?_⟩
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
    rw [Set.uIcc_of_le hT0]; exact hlip i
  -- global extensions
  set G : Fin n → ℝ → ℝ := fun i Q => F.x s (Set.projIcc 0 s.totalQ hT0 Q : ℝ) i with hG
  have Glip : ∀ i, LipschitzWith 1 (G i) := by
    intro i
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, hG]
    have h1 := (x_props F h9 h10 s i).2.2 _ (Set.projIcc 0 s.totalQ hT0 a).2 _
      (Set.projIcc 0 s.totalQ hT0 b).2
    have h2 := (LipschitzWith.projIcc hT0).dist_le_mul a b
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at h2
    linarith
  have Gmono : ∀ i, Monotone (G i) := by
    intro i a b hab
    exact (x_props F h9 h10 s i).2.1 (Set.projIcc 0 s.totalQ hT0 a).2
      (Set.projIcc 0 s.totalQ hT0 b).2 (Set.monotone_projIcc hT0 hab)
  have heq : ∀ i, ∀ Q ∈ Set.Ioo 0 s.totalQ, (fun Q => F.x s Q i) =ᶠ[𝓝 Q] G i := by
    intro i Q hQ
    filter_upwards [isOpen_Ioo.mem_nhds hQ] with y hy
    simp only [hG, Set.projIcc_of_mem hT0 (Set.Ioo_subset_Icc_self hy)]
  have hdiff : ∀ᵐ Q ∂(volume : Measure ℝ), ∀ i, DifferentiableAt ℝ (G i) Q :=
    ae_all_iff.2 (fun i => (Glip i).ae_differentiableAt)
  have hrest : volume.restrict (Set.Icc 0 s.totalQ) = volume.restrict (Set.Ioo 0 s.totalQ) :=
    (Measure.restrict_congr_set (Ioo_ae_eq_Icc' (measure_singleton _) (measure_singleton _))).symm
  rw [hrest]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hdiff] with Q hQ hd
  have hdi : ∀ i, DifferentiableAt ℝ (fun Q => F.x s Q i) Q :=
    fun i => ((heq i Q hQ).differentiableAt_iff).2 (hd i)
  have hder : ∀ i, deriv (fun Q => F.x s Q i) Q = deriv (G i) Q := fun i => (heq i Q hQ).deriv_eq
  refine ⟨fun i => ⟨hdi i, ?_, ?_⟩, ?_⟩
  · rw [hder]; exact (Gmono i).deriv_nonneg
  · rw [hder]
    have := norm_deriv_le_of_lipschitz (x₀ := Q) (Glip i)
    rw [Real.norm_eq_abs] at this
    simp only [NNReal.coe_one] at this
    exact le_trans (le_abs_self _) this
  · rw [← deriv_fun_sum (fun i _ => hdi i)]
    have hid : (fun y => ∑ i, F.x s y i) =ᶠ[𝓝 Q] fun y => y := by
      filter_upwards [isOpen_Ioo.mem_nhds hQ] with y hy
      exact (h9 s y hy.1.le hy.2.le).2.2
    rw [hid.deriv_eq, deriv_id'']

end RBADL_MECH

open RiskBasedADL MeasureTheory in
theorem solution {n : ℕ} (F : Mechanism n) (h9 : AssumptionA9 F)
    (h10 : AssumptionA10 F) (s : State n) :
    (∀ i, (∀ Q ∈ Set.Icc 0 s.totalQ, 0 ≤ F.x s Q i) ∧
      MonotoneOn (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) ∧
      LipschitzOnWith 1 (fun Q => F.x s Q i) (Set.Icc 0 s.totalQ) ∧
      AbsolutelyContinuousOnInterval (fun Q => F.x s Q i) 0 s.totalQ) ∧
    ∀ᵐ Q ∂(volume.restrict (Set.Icc 0 s.totalQ)),
      (∀ i, DifferentiableAt ℝ (fun Q => F.x s Q i) Q ∧
        0 ≤ deriv (fun Q => F.x s Q i) Q ∧ deriv (fun Q => F.x s Q i) Q ≤ 1) ∧
      ∑ i, deriv (fun Q => F.x s Q i) Q = 1 :=
  RBADL_MECH.A12 F h9 h10 s
