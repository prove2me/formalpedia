-- Prove2me | solution 1 for QSpeedupDepth.corollary_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:33:03.317418+00:00
-- url     : https://prove2.me/submissions/fb839457-78c2-4ef0-829e-d69f3b780e2d

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
import Theorems.hex_47.hex_3e.Thm_TalagrandConc1995_thm4_1_1_convex_hull_faithful

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open QSpeedupDepth

namespace C64

open MeasureTheory

/-- the uniform probability measure on `Bool` -/
noncomputable def μB : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure μB := by unfold μB; infer_instance

lemma μB_singleton (b : Bool) : μB {b} = 2⁻¹ := by
  unfold μB
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma P_singleton (N : ℕ) (x : Cube N) :
    Measure.pi (fun _ : Fin N => μB) {x} = (2⁻¹ : ENNReal) ^ N := by
  have : ({x} : Set (Cube N)) = Set.pi Set.univ (fun i => {x i}) := by
    ext y; simp [funext_iff]
  rw [this, Measure.pi_pi]
  simp [μB_singleton]

lemma P_set (N : ℕ) (S : Set (Cube N)) :
    (Measure.pi (fun _ : Fin N => μB) S).toReal = prX (fun x => x ∈ S) := by
  classical
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by ext; simp
  rw [hS, ← sum_measure_singleton]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [P_singleton]
  unfold prX
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.setOf_mem_eq]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

lemma cs_sqrt {N : ℕ} (w s : Fin N → ℝ) :
    ∑ i, w i * s i ≤ Real.sqrt (∑ i, w i ^ 2) * Real.sqrt (∑ i, s i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w s
  have h1 : ∑ i, w i * s i ≤ |∑ i, w i * s i| := le_abs_self _
  rw [← Real.sqrt_sq_eq_abs] at h1
  refine h1.trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  exact Real.sqrt_le_sqrt h

/-- the all-ones vector lies in `U_A(x)` -/
lemma ones_mem_U {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (x : Cube N) :
    (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.U A x := by
  obtain ⟨y, hy⟩ := hA
  exact ⟨fun i => Or.inr rfl, y, hy, fun i h => absurd h one_ne_zero⟩

lemma fc_ne_top {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (x : Cube N) :
    TalagrandConc.ConvexHull.fc A x ≠ ⊤ := by
  have hmem : (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.V A x :=
    subset_convexHull ℝ _ (ones_mem_U A hA x)
  have : TalagrandConc.ConvexHull.fc A x ≤ ENNReal.ofReal (Real.sqrt (∑ i : Fin N, (1 : ℝ) ^ 2)) := by
    unfold TalagrandConc.ConvexHull.fc
    exact iInf₂_le _ hmem
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

lemma dist_le_fc {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (w : Fin N → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (x : Cube N) :
    distWSet w x A ≤ Real.sqrt (∑ i, w i ^ 2) * (TalagrandConc.ConvexHull.fc A x).toReal := by
  set d := distWSet w x A with hd
  set K := Real.sqrt (∑ i, w i ^ 2) with hK
  -- d is below the linear functional on V
  have hbdd : BddBelow ((fun y => distW w x y) '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => hw0 i)
  have hU : TalagrandConc.ConvexHull.U A x ⊆ {s | d ≤ ∑ i, w i * s i} := by
    rintro u ⟨hu01, y, hy, hu⟩
    show d ≤ ∑ i, w i * u i
    have h1 : d ≤ distW w x y := csInf_le hbdd ⟨y, hy, rfl⟩
    refine h1.trans ?_
    unfold distW delta
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hne
    · have : u i = 1 := by
        rcases hu01 i with h | h
        · exact absurd (hu i h) hne
        · exact h
      rw [this, mul_one]
    · rcases hu01 i with h | h <;> rw [h] <;> simp [hw0 i]
  have hconv : Convex ℝ {s : Fin N → ℝ | d ≤ ∑ i, w i * s i} := by
    intro a ha b hb α β hα hβ hαβ
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, w i * (α * a i + β * b i) = α * ∑ i, w i * a i + β * ∑ i, w i * b i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this]
    have e : α * d + β * d = d := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hb hβ]
  have hV : ∀ s ∈ TalagrandConc.ConvexHull.V A x, d ≤ K * Real.sqrt (∑ i, s i ^ 2) := by
    intro s hs
    have h1 : d ≤ ∑ i, w i * s i := convexHull_min hU hconv hs
    exact h1.trans (cs_sqrt w s)
  have hfin := fc_ne_top A hA x
  rcases (Real.sqrt_nonneg (∑ i, w i ^ 2)).lt_or_eq with hKpos | hK0
  · have h2 : ENNReal.ofReal (d / K) ≤ TalagrandConc.ConvexHull.fc A x := by
      unfold TalagrandConc.ConvexHull.fc
      apply le_iInf₂
      intro s hs
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hKpos]
      have := hV s hs
      linarith
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2
    rw [div_le_iff₀ hKpos] at h3
    linarith
  · have hmem : (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.V A x :=
      subset_convexHull ℝ _ (ones_mem_U A hA x)
    have := hV _ hmem
    have hK0' : K = 0 := by rw [hK]; exact hK0.symm
    rw [hK0'] at this ⊢
    simp only [zero_mul] at this ⊢
    exact this

end C64

namespace C64

lemma prX_eq_zero {N : ℕ} (P : Cube N → Prop) (h : ∀ x, ¬ P x) : prX P = 0 := by
  unfold prX; simp [h]

lemma prX_mul_le {N : ℕ} (P : Cube N → Prop) (g : Cube N → ℝ) (a : ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hP : ∀ x, P x → a ≤ g x) : prX P * a ≤ ∑ x, g x / 2 ^ N := by
  classical
  unfold prX
  calc ((Finset.univ.filter P).card : ℝ) / 2 ^ N * a = ∑ x ∈ Finset.univ.filter P, a / 2 ^ N := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ Finset.univ.filter P, g x / 2 ^ N := by
        apply Finset.sum_le_sum
        intro x hx
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact hP x (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, g x / 2 ^ N := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x _ _; exact div_nonneg (hg0 x) (by positivity)

end C64

open MeasureTheory C64 in
theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (A : Set (Cube N)) (W : Cube N → Fin N → ℝ),
    (∀ x i, 0 ≤ W x i) → ∀ t : ℕ, (∀ x, ∑ i, W x i ≤ t) → ∀ γ ε : ℝ, 0 < γ → 0 < ε →
      prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤
        Real.exp (-(c * ε ^ 2 / (γ * t))) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro N A W hW0 t ht γ ε hγ hε
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have : prSet A = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have hE : prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) = 0 := by
      apply prX_eq_zero
      rintro x ⟨_, hdist⟩
      have hz : ∀ i, W x i = 0 := by
        intro i
        have h1 := ht x
        rw [ht0] at h1; push_cast at h1
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hW0 x i)).mp
          (le_antisymm h1 (Finset.sum_nonneg (fun i _ => hW0 x i))) i (Finset.mem_univ _)
      have : distWSet (W x) x A = 0 := by
        unfold distWSet distW
        have hf : (fun y => ∑ i ∈ delta x y, W x i) = fun _ => (0 : ℝ) := by
          funext y; simp [hz]
        rw [hf, hA.image_const, csInf_singleton]
      linarith
    rw [hE, mul_zero]; exact (Real.exp_pos _).le
  -- main case
  set P := Measure.pi (fun _ : Fin N => μB) with hP
  have hT := (TalagrandConc1995.thm4_1_1_convex_hull_faithful μB A (MeasurableSet.of_discrete)
    (Measurable.of_discrete)).1
  rw [← hP, lintegral_fintype] at hT
  simp only [hP, P_singleton] at hT
  set g : Cube N → ℝ := fun x => Real.exp ((TalagrandConc.ConvexHull.fc A x).toReal ^ 2 / 4) with hg
  have hg0 : ∀ x, 0 < g x := fun x => Real.exp_pos _
  -- prSet A is positive
  have hPA : (P A).toReal = prSet A := P_set N A
  have hprA : 0 < prSet A := by
    obtain ⟨y, hy⟩ := hA
    unfold prSet prX
    apply div_pos _ (by positivity)
    exact_mod_cast Finset.card_pos.mpr ⟨y, by simp [hy]⟩
  have hPA0 : P A ≠ 0 := by
    intro h; rw [h] at hPA; simp at hPA; linarith
  have hreal : ∑ x, g x / 2 ^ N ≤ 1 / prSet A := by
    have h1 := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hPA0) hT
    rw [ENNReal.toReal_inv, hPA, ENNReal.toReal_sum (fun x _ => by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top; simp)] at h1
    rw [one_div]
    refine le_trans (le_of_eq ?_) h1
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 x).le, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp [hg, div_eq_mul_inv]
  -- the event forces a large value of g
  set a := Real.exp (ε ^ 2 / (4 * (γ * t))) with ha
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hgt : 0 < γ * t := mul_pos hγ htR
  have hev : ∀ x, ((∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) → a ≤ g x := by
    rintro x ⟨hle, hdist⟩
    have h1 := dist_le_fc A hA (W x) (hW0 x) x
    set F := (TalagrandConc.ConvexHull.fc A x).toReal with hF
    have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
    have hS : ∑ i, W x i ^ 2 ≤ γ * t := by
      calc ∑ i, W x i ^ 2 = ∑ i, W x i * W x i := by congr 1; ext i; ring
        _ ≤ ∑ i, γ * W x i := Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (hle i) (hW0 x i))
        _ = γ * ∑ i, W x i := by rw [Finset.mul_sum]
        _ ≤ γ * t := mul_le_mul_of_nonneg_left (ht x) hγ.le
    have h2 : Real.sqrt (∑ i, W x i ^ 2) ≤ Real.sqrt (γ * t) := Real.sqrt_le_sqrt hS
    have h3 : ε ≤ Real.sqrt (γ * t) * F := by
      calc ε ≤ distWSet (W x) x A := hdist
        _ ≤ Real.sqrt (∑ i, W x i ^ 2) * F := h1
        _ ≤ Real.sqrt (γ * t) * F := mul_le_mul_of_nonneg_right h2 hF0
    have h4 : ε ^ 2 ≤ (γ * t) * F ^ 2 := by
      have h5 : ε ^ 2 ≤ (Real.sqrt (γ * t) * F) ^ 2 := by
        exact pow_le_pow_left₀ hε.le h3 2
      rw [mul_pow, Real.sq_sqrt hgt.le] at h5
      exact h5
    show Real.exp (ε ^ 2 / (4 * (γ * t))) ≤ Real.exp (F ^ 2 / 4)
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- counting
  have hcount : prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) * a ≤ 1 / prSet A :=
    (prX_mul_le _ g a (fun x => (hg0 x).le) hev).trans hreal
  have ha0 : 0 < a := Real.exp_pos _
  have hfinal : prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤ 1 / a := by
    rw [le_div_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left hcount hprA.le
    rw [mul_one_div_cancel hprA.ne'] at this
    linarith
  refine hfinal.trans (le_of_eq ?_)
  rw [ha, one_div, ← Real.exp_neg]
  congr 1
  field_simp
