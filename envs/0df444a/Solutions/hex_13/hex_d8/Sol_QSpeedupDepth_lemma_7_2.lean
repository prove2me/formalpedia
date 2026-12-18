-- Prove2me | solution 1 for QSpeedupDepth.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:08:09.702709+00:00
-- url     : https://prove2.me/submissions/cfc9f96c-3ffa-455e-a61e-272816623509

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
import Theorems.hex_47.hex_3e.Thm_TalagrandConc1995_thm4_1_1_convex_hull_faithful
import Theorems.hex_50.hex_8c.Thm_QSpeedupDepth_proposition_B_1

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
theorem C64.talagrand_cor : ∀ (N : ℕ) (A : Set (Cube N)) (W : Cube N → Fin N → ℝ),
    (∀ x i, 0 ≤ W x i) → ∀ t : ℕ, (∀ x, ∑ i, W x i ≤ t) → ∀ γ ε : ℝ, 0 < γ → 0 < ε →
      prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤
        Real.exp (-(1 / 4 * ε ^ 2 / (γ * t))) := by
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

namespace L72

open C64

variable {N : ℕ}

/-- marginal probability `Pr_{S ∼ D}[i ∈ S]` -/
noncomputable def pm (D : SetDist N) (i : Fin N) : ℝ := prS D (fun S => i ∈ S)

lemma prS_eq (D : SetDist N) (P : Finset (Fin N) → Prop) [DecidablePred P] :
    prS D P = ∑ S, if P S then D S else 0 := by
  unfold prS; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  congr

lemma prS_nonneg (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P : Finset (Fin N) → Prop) : 0 ≤ prS D P := by
  classical
  rw [prS_eq]; exact Finset.sum_nonneg (fun S _ => by split_ifs <;> simp [hD S])

lemma prS_mono (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P Q : Finset (Fin N) → Prop)
    (h : ∀ S, P S → Q S) : prS D P ≤ prS D Q := by
  classical
  rw [prS_eq, prS_eq]
  apply Finset.sum_le_sum
  intro S _
  by_cases hP : P S
  · rw [if_pos hP, if_pos (h S hP)]
  · rw [if_neg hP]; split_ifs <;> simp [hD S]

lemma prS_or (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P Q : Finset (Fin N) → Prop) :
    prS D (fun S => P S ∨ Q S) ≤ prS D P + prS D Q := by
  classical
  rw [prS_eq, prS_eq, prS_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ, hD S]

lemma prS_union_bound (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (B : Finset (Fin N)) :
    prS D (fun S => (S ∩ B).Nonempty) ≤ ∑ i ∈ B, pm D i := by
  classical
  unfold pm
  simp only [prS_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : (S ∩ B).Nonempty
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    rw [Finset.mem_inter] at hi
    have := Finset.single_le_sum (f := fun i => if i ∈ S then D S else 0)
      (fun i _ => by split_ifs <;> simp [hD S]) hi.2
    simpa [hi.1] using this
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hD S])

lemma sum_pm_le (D : SetDist N) (hD : IsSetDist D) (t : ℕ) (hsupp : SupportedLE D t) :
    ∑ i, pm D i ≤ t := by
  classical
  unfold pm
  simp only [prS_eq]
  rw [Finset.sum_comm]
  calc ∑ S, ∑ i : Fin N, (if i ∈ S then D S else 0) = ∑ S, (S.card : ℝ) * D S := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        simp
    _ ≤ ∑ S, (t : ℝ) * D S := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS : t < S.card
        · rw [hsupp S hS]; simp
        · rw [not_lt] at hS
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (hD.1 S)
    _ = t := by rw [← Finset.mul_sum, hD.2, mul_one]

lemma chunk (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (γ : ℝ)
    (hsp : IsSpread D m γ) :
    ∀ k : ℕ, ∀ B : Finset (Fin N), B.card ≤ k →
      prS D (fun S => (S ∩ B).Nonempty) ≤ γ + γ * B.card / m := by
  have hγ_of : ∀ T : Finset (Fin N), T.card = m → prS D (fun S => (S ∩ T).Nonempty) < γ := by
    intro T hT
    by_contra h
    exact hsp ⟨T, hT, not_lt.mp h⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  intro k
  induction k with
  | zero =>
    intro B hB
    have : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    have : prS D (fun S => (S ∩ ∅).Nonempty) = 0 := by
      classical
      rw [prS_eq]; simp
    rw [this]
    have hγ0 : 0 ≤ γ := by
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
        (by simpa using hmN)
      have := hγ_of T hT
      have := prS_nonneg D hD (fun S => (S ∩ T).Nonempty)
      linarith
    simp; linarith
  | succ k ih =>
    intro B hB
    by_cases hBm : B.card ≤ m
    · obtain ⟨T, hBT, hT⟩ := Finset.exists_superset_card_eq hBm (by simpa using hmN)
      have h1 : prS D (fun S => (S ∩ B).Nonempty) ≤ prS D (fun S => (S ∩ T).Nonempty) := by
        apply prS_mono D hD
        intro S hS
        obtain ⟨i, hi⟩ := hS
        rw [Finset.mem_inter] at hi
        exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, hBT hi.2⟩⟩
      have h2 := hγ_of T hT
      have h3 : 0 ≤ γ * B.card / m := by
        have := prS_nonneg D hD (fun S => (S ∩ T).Nonempty)
        have hγ0 : 0 ≤ γ := by linarith
        positivity
      linarith
    · rw [not_le] at hBm
      obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq (show m ≤ B.card by omega)
      have hsplit : prS D (fun S => (S ∩ B).Nonempty) ≤
          prS D (fun S => (S ∩ C).Nonempty) + prS D (fun S => (S ∩ (B \ C)).Nonempty) := by
        refine le_trans (prS_mono D hD _ (fun S => (S ∩ C).Nonempty ∨ (S ∩ (B \ C)).Nonempty) ?_)
          (prS_or D hD _ _)
        intro S hS
        obtain ⟨i, hi⟩ := hS
        rw [Finset.mem_inter] at hi
        by_cases hiC : i ∈ C
        · left; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, hiC⟩⟩
        · right; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_sdiff.mpr ⟨hi.2, hiC⟩⟩⟩
      have hcard : (B \ C).card = B.card - m := by rw [Finset.card_sdiff_of_subset hCB, hC]
      have hih := ih (B \ C) (by omega)
      have hC1 : prS D (fun S => (S ∩ C).Nonempty) ≤ γ := (hγ_of C hC).le
      rw [hcard, Nat.cast_sub (by omega)] at hih
      have : γ + γ * ((B.card : ℝ) - m) / m = γ * B.card / m := by
        field_simp; ring
      linarith

lemma distD_le (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (γ : ℝ)
    (hγ : 0 < γ) (hsp : IsSpread D m γ) (x y : Cube N) :
    distD D x y ≤ γ + distW (fun i => min (pm D i) (γ / m)) x y := by
  classical
  unfold distD distW
  set Δ := delta x y
  set H := Δ.filter (fun i => γ / m < pm D i) with hH
  set L := Δ.filter (fun i => ¬ (γ / m < pm D i)) with hLdef
  have h1 : prS D (fun S => (S ∩ Δ).Nonempty) ≤
      prS D (fun S => (S ∩ H).Nonempty) + prS D (fun S => (S ∩ L).Nonempty) := by
    refine le_trans (prS_mono D hD _ (fun S => (S ∩ H).Nonempty ∨ (S ∩ L).Nonempty) ?_)
      (prS_or D hD _ _)
    intro S hS
    obtain ⟨i, hi⟩ := hS
    rw [Finset.mem_inter] at hi
    by_cases hiH : γ / m < pm D i
    · left; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_filter.mpr ⟨hi.2, hiH⟩⟩⟩
    · right; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_filter.mpr ⟨hi.2, hiH⟩⟩⟩
  have h2 := chunk D hD m hm1 hmN γ hsp H.card H le_rfl
  have h3 := prS_union_bound D hD L
  have hsum : ∑ i ∈ Δ, min (pm D i) (γ / m) =
      ∑ i ∈ H, min (pm D i) (γ / m) + ∑ i ∈ L, min (pm D i) (γ / m) :=
    (Finset.sum_filter_add_sum_filter_not Δ _ _).symm
  have hHsum : ∑ i ∈ H, min (pm D i) (γ / m) = γ * H.card / m := by
    rw [Finset.sum_congr rfl (fun i hi => min_eq_right (Finset.mem_filter.mp hi).2.le)]
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hLsum : ∑ i ∈ L, min (pm D i) (γ / m) = ∑ i ∈ L, pm D i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact min_eq_left (not_lt.mp (Finset.mem_filter.mp hi).2)
  rw [hsum, hHsum, hLsum]
  linarith

end L72

namespace L62

lemma prX_mono' {N : ℕ} (P Q : Cube N → Prop) (h : ∀ x, P x → Q x) : prX P ≤ prX Q := by
  classical
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx)

end L62

open C64 L62 L72 in
theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ (N t : ℕ) (A : Set (Cube N)) (D : Cube N → SetDist N),
    (∀ x, IsSetDist (D x) ∧ SupportedLE (D x) t) → ∀ m : ℕ, 1 ≤ m → m ≤ N →
    ∀ γ τ : ℝ, 0 < γ → γ < τ →
      prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
        Real.exp (-(c * (τ - γ) ^ 2 * m / (γ * t))) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro N t A D hD m hm1 hmN γ τ hγ hγτ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have : prSet A = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  set W : Cube N → Fin N → ℝ := fun x i => min (pm (D x) i) (γ / m) with hW
  have hW0 : ∀ x i, 0 ≤ W x i := fun x i =>
    le_min (prS_nonneg (D x) (hD x).1.1 _) (by positivity)
  have hWt : ∀ x, ∑ i, W x i ≤ t := by
    intro x
    exact (Finset.sum_le_sum (fun i _ => min_le_left _ _)).trans (sum_pm_le (D x) (hD x).1 t (hD x).2)
  have hT := talagrand_cor N A W hW0 t hWt (γ / m) (τ - γ) (by positivity) (by linarith)
  have hincl : prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
      prX (fun x => (∀ i, W x i ≤ γ / m) ∧ τ - γ ≤ distWSet (W x) x A) := by
    apply prX_mono'
    rintro x ⟨hdist, hsp⟩
    refine ⟨fun i => min_le_right _ _, ?_⟩
    unfold distWSet
    apply le_csInf (hA.image _)
    rintro _ ⟨y, hy, rfl⟩
    have h1 := distD_le (D x) (hD x).1.1 m hm1 hmN γ hγ hsp x y
    have hbdd : BddBelow ((fun y => distD (D x) x y) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      exact prS_nonneg (D x) (hD x).1.1 _
    have h2 : distDSet (D x) x A ≤ distD (D x) x y := csInf_le hbdd ⟨y, hy, rfl⟩
    show τ - γ ≤ distW (W x) x y
    have : distW (W x) x y = distW (fun i => min (pm (D x) i) (γ / m)) x y := rfl
    linarith
  have hprA0 : 0 ≤ prSet A := by unfold prSet prX; positivity
  have hexp : -(1 / 4 * (τ - γ) ^ 2 / (γ / m * t)) = -(1 / 4 * (τ - γ) ^ 2 * m / (γ * t)) := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0]; simp
    · have htR : (0 : ℝ) < t := by exact_mod_cast htpos
      field_simp
  rw [hexp] at hT
  calc prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ)
      ≤ prSet A * prX (fun x => (∀ i, W x i ≤ γ / m) ∧ τ - γ ≤ distWSet (W x) x A) :=
        mul_le_mul_of_nonneg_left hincl hprA0
    _ ≤ _ := hT

