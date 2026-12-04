-- Prove2me | solution 1 for SteinerNav.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:22:00.816879+00:00
-- url     : https://prove2.me/submissions/bfc9e1ce-66b2-4871-af53-7608d14c5eb3

import Definitions.hex_f0.hex_23.Def_SteinerNav_aspectRatio
import Theorems.hex_6c.hex_23.Thm_SteinerNav_Supplement_theorem_4

open SteinerNav SteinerNav.Supplement RegretBandits.Nonlinear
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Pointwise

namespace SteinerNav.TheoremTwoReduction

private theorem sphereMass (d : ℕ) :
    sphereMeasure d univ = (d : ℝ≥0∞) * volume (ball (0 : Pt d) 1) := by
  rw [sphereMeasure, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]

private theorem sphereProbability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (uniformSphere d) := by
  have hne : sphereMeasure d univ ≠ 0 := by
    rw [sphereMass]
    exact mul_ne_zero (by exact_mod_cast hd.ne') (isOpen_ball.measure_ne_zero (μ := volume) ⟨0, mem_ball_self (by norm_num)⟩)
  have hfin : sphereMeasure d univ ≠ ∞ := by
    rw [sphereMass]
    exact ENNReal.mul_ne_top (by simp) (measure_ball_lt_top (μ := volume) (x := (0 : Pt d)) (r := 1)).ne
  refine ⟨?_⟩
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne hfin]

private theorem sphereSupport (d : ℕ) :
    ∀ᵐ u ∂uniformSphere d, ‖u‖ = 1 := by
  rw [ae_iff]
  simp only [uniformSphere, Measure.smul_apply, smul_eq_mul]
  have hmeas : MeasurableSet {u : Pt d | ¬ ‖u‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.compl
  have hempty : (Subtype.val : sphere (0 : Pt d) 1 → Pt d) ⁻¹' {u | ¬ ‖u‖ = 1} = ∅ := by
    ext u
    simp
  rw [show sphereMeasure d {u | ¬ ‖u‖ = 1} = 0 by
    unfold sphereMeasure
    rw [Measure.map_apply measurable_subtype_coe hmeas, hempty, measure_empty], mul_zero]

-- The cone over a small spherical ball fits in a translated ambient ball.
private theorem sphereBallBound {d : ℕ} {u : Pt d} (hu : ‖u‖ = 1) :
    uniformSphere d (ball u (1 / 4)) ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ d) := by
  let μ : Measure (Pt d) := volume
  let S : Set (sphere (0 : Pt d) 1) := Subtype.val ⁻¹' ball u (1 / 4)
  have hS : MeasurableSet S := measurable_subtype_coe measurableSet_ball
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆ ball ((1 / 2 : ℝ) • u) (3 / 4) := by
    rintro z ⟨t, ht, w, ⟨v, hv, rfl⟩, rfl⟩
    have hv' : ‖(v : Pt d) - u‖ < 1 / 4 := by
      simpa [S, dist_eq_norm_sub] using hv
    have hnorm : ‖t • ((v : Pt d) - u) + (t - 1 / 2) • u‖ < 3 / 4 := calc
      _ ≤ ‖t • ((v : Pt d) - u)‖ + ‖(t - 1 / 2) • u‖ := norm_add_le _ _
      _ = t * ‖(v : Pt d) - u‖ + |t - 1 / 2| := by simp [norm_smul, abs_of_pos ht.1, hu]
      _ < t * (1 / 4) + |t - 1 / 2| :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv' ht.1) le_rfl
      _ ≤ 3 / 4 := by
        -- Bound the absolute value by one half on the unit interval.
        have ha : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [ht.2]
    rw [mem_ball, dist_eq_norm_sub]
    convert hnorm using 1
    rw [smul_sub, sub_smul]
    abel_nf
  have hmeasure : sphereMeasure d (ball u (1 / 4)) ≤
      (d : ℝ≥0∞) * (ENNReal.ofReal (3 / 4)) ^ d * μ (ball 0 1) := by
    rw [sphereMeasure, Measure.map_apply measurable_subtype_coe measurableSet_ball]
    change μ.toSphere S ≤ _
    rw [Measure.toSphere_apply' _ hS, finrank_euclideanSpace_fin]
    calc
      _ ≤ (d : ℝ≥0∞) * μ (ball ((1 / 2 : ℝ) • u) (3 / 4)) :=
        by gcongr
      _ = _ := by
        rw [Measure.addHaar_ball_of_pos _ _ (by norm_num), finrank_euclideanSpace_fin,
          ENNReal.ofReal_pow (by norm_num)]
        ac_rfl
  have hcount : sphereMeasure d (ball u (1 / 4)) ≤
      sphereMeasure d univ * (ENNReal.ofReal (3 / 4)) ^ d := by
    rw [sphereMass]
    convert hmeasure using 1
    ac_rfl
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_pow (by norm_num)]
  calc
    _ ≤ (sphereMeasure d univ)⁻¹ *
        (sphereMeasure d univ * (ENNReal.ofReal (3 / 4)) ^ d) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      have hinv := ENNReal.inv_mul_le_one (sphereMeasure d univ)
      calc
        _ ≤ 1 * (ENNReal.ofReal (3 / 4)) ^ d := by gcongr
        _ = _ := one_mul _

private theorem closePairMeasurable (d : ℕ) :
    MeasurableSet {p : Pt d × Pt d | ‖p.1‖ = 1 ∧ dist p.2 p.1 < 1 / 4} :=
  (measurableSet_eq_fun (by fun_prop : Measurable fun p : Pt d × Pt d => ‖p.1‖)
    (measurable_const : Measurable fun _ : Pt d × Pt d => (1 : ℝ))).inter
    (measurableSet_lt (by fun_prop : Measurable fun p : Pt d × Pt d => dist p.2 p.1)
      (measurable_const : Measurable fun _ : Pt d × Pt d => (1 / 4 : ℝ)))

private theorem closePairBound {d : ℕ} (hd : 0 < d) :
    (uniformSphere d).prod (uniformSphere d) {p | ‖p.1‖ = 1 ∧ dist p.2 p.1 < 1 / 4} ≤
      ENNReal.ofReal ((3 / 4 : ℝ) ^ d) := by
  let := sphereProbability hd
  rw [Measure.prod_apply (closePairMeasurable d)]
  calc
    _ ≤ ∫⁻ _ : Pt d, ENNReal.ofReal ((3 / 4 : ℝ) ^ d) ∂uniformSphere d := by
      apply lintegral_mono
      intro u
      by_cases hu : ‖u‖ = 1
      · simpa [hu, ball] using sphereBallBound hu
      · simp [hu]
    _ = _ := by simp

private theorem shellBadBound {N d m : ℕ} (hN : 4 ≤ N) (hm : m ≤ N)
    (hd : 256 * Real.log N ≤ (d : ℝ)) :
    ∃ bad : Set (Fin m → Pt d), MeasurableSet bad ∧
      (Measure.pi fun _ : Fin m => uniformSphere d) bad ≤ ENNReal.ofReal (1 / 4) ∧
      ∀ u ∉ bad, (∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → 1 / 4 ≤ dist (u i) (u j) := by
  classical
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  let := sphereProbability hd0
  let μ := uniformSphere d
  let ν := Measure.pi fun _ : Fin m => μ
  let nonunit : Set (Fin m → Pt d) := {u | ¬ ∀ i, ‖u i‖ = 1}
  let close : Fin m × Fin m → Set (Fin m → Pt d) := fun p =>
    {u | p.1 ≠ p.2 ∧ ‖u p.1‖ = 1 ∧ dist (u p.2) (u p.1) < 1 / 4}
  have hnonunit : ν nonunit = 0 := by
    change ν {u | ¬ ∀ i, ‖u i‖ = 1} = 0
    rw [← ae_iff, ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin m => μ) i).quasiMeasurePreserving.ae (sphereSupport d)
  have hnonunit_meas : MeasurableSet nonunit := by
    change MeasurableSet {u : Fin m → Pt d | ¬ ∀ i, ‖u i‖ = 1}
    convert (MeasurableSet.iInter fun i : Fin m =>
      (measurableSet_eq_fun (by fun_prop : Measurable fun u : Fin m → Pt d => ‖u i‖)
        (measurable_const : Measurable fun _ : Fin m → Pt d => (1 : ℝ)))).compl using 1
    ext u
    simp
  let A : Set (Pt d × Pt d) := {v | ‖v.1‖ = 1 ∧ dist v.2 v.1 < 1 / 4}
  have hA : MeasurableSet A := closePairMeasurable d
  have hclose_eq (p : Fin m × Fin m) (hp : p.1 ≠ p.2) :
      close p = (fun u : Fin m → Pt d => (u p.1, u p.2)) ⁻¹' A := by
    ext u
    simp [close, hp, A]
  have hclose_meas (p : Fin m × Fin m) : MeasurableSet (close p) := by
    by_cases hp : p.1 = p.2
    · simp [close, hp]
    · rw [hclose_eq p hp]
      exact hA.preimage (by fun_prop)
  have hclose (p : Fin m × Fin m) : ν (close p) ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ d) := by
    by_cases hp : p.1 = p.2
    · simp [close, hp]
    have hpair : Measurable fun u : Fin m → Pt d => (u p.1, u p.2) := by fun_prop
    have heval (i : Fin m) := measurePreserving_eval (fun _ : Fin m => μ) i
    have hIndep : iIndepFun (fun i (u : Fin m → Pt d) => u i) ν := by
      simpa only [id] using
        (iIndepFun_pi (μ := fun _ : Fin m => μ) (X := fun _ => id) fun _ => aemeasurable_id)
    have hmap := (hIndep.indepFun hp).map_prod_eq_prod_map_map
      (heval p.1).measurable.aemeasurable (heval p.2).measurable.aemeasurable
    rw [(heval p.1).map_eq, (heval p.2).map_eq] at hmap
    rw [hclose_eq p hp, ← Measure.map_apply hpair hA, hmap]
    exact closePairBound hd0
  -- Take a union bound over ordered pairs of coordinate indices.
  let bad := nonunit ∪ ⋃ p, close p
  refine ⟨bad, hnonunit_meas.union (MeasurableSet.iUnion hclose_meas), ?_, ?_⟩
  · have hsum : ν bad ≤ (m : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((3 / 4 : ℝ) ^ d) := calc
      ν bad ≤ ν nonunit + ν (⋃ p, close p) := measure_union_le _ _
      _ ≤ ∑ p, ENNReal.ofReal ((3 / 4 : ℝ) ^ d) := by
        rw [hnonunit, zero_add]
        exact (measure_iUnion_fintype_le ν close).trans (Finset.sum_le_sum fun p _ => hclose p)
      _ = _ := by simp [pow_two, nsmul_eq_mul]
    have hdecay : (3 / 4 : ℝ) ^ d ≤ ((N : ℝ) ^ 4)⁻¹ := by
      rw [← Real.exp_log (show (0 : ℝ) < 3 / 4 by norm_num), ← Real.exp_nat_mul]
      have hlogBound : Real.log (3 / 4) ≤ -(1 / 4) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
      calc
        _ ≤ Real.exp (-4 * Real.log N) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hlogBound (Nat.cast_nonneg d)]
        _ = _ := by
          have hexp : Real.exp (4 * Real.log (N : ℝ)) = (N : ℝ) ^ 4 := by
            simpa only [Nat.cast_ofNat, Real.exp_log (show (0 : ℝ) < N by linarith)]
              using Real.exp_nat_mul (Real.log (N : ℝ)) 4
          rw [neg_mul, Real.exp_neg, hexp]
    apply hsum.trans
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg m),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
    calc
      (m : ℝ) ^ 2 * (3 / 4 : ℝ) ^ d ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 4)⁻¹ := by gcongr
      _ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((N : ℝ) ^ 2 - 2), pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hN' 2]
  · intro u hu
    have hunit : ∀ i, ‖u i‖ = 1 := by
      by_contra h
      exact hu (Or.inl h)
    refine ⟨hunit, ?_⟩
    intro i j hij
    by_contra! hlt
    exact hu (Or.inr (Set.mem_iUnion.mpr ⟨(j, i), hij.symm, hunit j, hlt⟩))

private theorem goodOutcome {N m d : ℕ} (hN : 4 ≤ N) (hm : m ≤ N)
    (hd : 256 * Real.log N ≤ (d : ℝ)) {G : Set (TwoShellSpace m d)}
    (hG : ENNReal.ofReal (1 - 1 / (N : ℝ)) ≤ twoShellLaw m d G) :
    ∃ ω ∈ G, (∀ i, ‖ω.1 i‖ = 1) ∧ (∀ i, ‖ω.2 i‖ = 1) ∧
      (∀ i j, i ≠ j → 1 / 4 ≤ dist (ω.1 i) (ω.1 j)) ∧
      (∀ i j, i ≠ j → 1 / 4 ≤ dist (ω.2 i) (ω.2 j)) := by
  obtain ⟨bad, hbad_meas, hbad, hgood⟩ := shellBadBound hN hm hd
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hd0 : 0 < d := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  let := sphereProbability hd0
  let ν := Measure.pi fun _ : Fin m => uniformSphere d
  have hbad₁ : twoShellLaw m d (Prod.fst ⁻¹' bad) ≤ ENNReal.ofReal (1 / 4) := by
    change (ν.prod ν) (Prod.fst ⁻¹' bad) ≤ _
    rwa [measurePreserving_fst.measure_preimage hbad_meas.nullMeasurableSet]
  have hbad₂ : twoShellLaw m d (Prod.snd ⁻¹' bad) ≤ ENNReal.ofReal (1 / 4) := by
    change (ν.prod ν) (Prod.snd ⁻¹' bad) ≤ _
    rwa [measurePreserving_snd.measure_preimage hbad_meas.nullMeasurableSet]
  have hmissing : ∃ ω ∈ G, ω.1 ∉ bad ∧ ω.2 ∉ bad := by
    by_contra! h
    have hsub : G ⊆ (Prod.fst ⁻¹' bad) ∪ (Prod.snd ⁻¹' bad) := by
      intro ω hω
      by_cases h₁ : ω.1 ∈ bad
      · exact Or.inl h₁
      · exact Or.inr (h ω hω h₁)
    have hle := hG.trans ((measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add hbad₁ hbad₂)))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hle
    have hsmall := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1 / 4)).mp hle
    have hquarter : 1 / (N : ℝ) ≤ 1 / 4 := by gcongr
    linarith
  obtain ⟨ω, hω, h₁, h₂⟩ := hmissing
  exact ⟨ω, hω, (hgood _ h₁).1, (hgood _ h₂).1, (hgood _ h₁).2, (hgood _ h₂).2⟩

private theorem aspectBound {d : ℕ} {P : Finset (Pt d)} (hn : 2 ≤ P.card)
    {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hpairs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → s ≤ dist x y ∧ dist x y ≤ D) :
    aspectRatio P ≤ D / s := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < P.card from hn)
  have hne : {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ r = dist x y}.Nonempty :=
    ⟨dist a b, a, ha, b, hb, hab, rfl⟩
  have hmin : s ≤ minDist P := by
    apply le_csInf hne
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    exact (hpairs x hx y hy hxy).1
  have hmax : maxDist P ≤ D := by
    apply csSup_le hne
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    exact (hpairs x hx y hy hxy).2
  unfold aspectRatio
  exact (div_le_div_of_nonneg_right hmax (hs.le.trans hmin)).trans
    (div_le_div_of_nonneg_left hD hs hmin)

private theorem shellGeometry {m d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    {ω : TwoShellSpace m d}
    (ht : ∀ i, ‖ω.1 i‖ = 1) (hs : ∀ i, ‖ω.2 i‖ = 1)
    (htt : ∀ i j, i ≠ j → 1 / 4 ≤ dist (ω.1 i) (ω.1 j))
    (hss : ∀ i j, i ≠ j → 1 / 4 ≤ dist (ω.2 i) (ω.2 j)) :
    (twoShell γ ω).card = 2 * m ∧
      (∀ x ∈ twoShell γ ω, γ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1) ∧
      ∀ x ∈ twoShell γ ω, ∀ y ∈ twoShell γ ω, x ≠ y → γ / 8 ≤ dist x y := by
  classical
  let s (i : Fin m) := (γ / 2) • ω.2 i
  have hs_norm (i : Fin m) : ‖s i‖ = γ / 2 := by
    simp [s, norm_smul, abs_of_nonneg hγ.le, hs i]
  have hs_sep (i j : Fin m) (hne : i ≠ j) : γ / 8 ≤ dist (s i) (s j) := by
    have hscaled := mul_le_mul_of_nonneg_left (hss i j hne) (show 0 ≤ γ / 2 by positivity)
    rw [dist_eq_norm_sub, show s i - s j = (γ / 2) • (ω.2 i - ω.2 j) by rw [smul_sub],
      norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < γ / 2 by positivity), ← dist_eq_norm_sub]
    linarith
  have hs_inj : Function.Injective s := by
    intro i j heq
    by_contra hij
    have H := hs_sep i j hij
    rw [heq, dist_self] at H
    linarith
  have ht_inj : Function.Injective ω.1 := by
    intro i j heq
    by_contra hij
    have H := htt i j hij
    rw [heq, dist_self] at H
    linarith
  have hcross (i j : Fin m) : γ / 8 ≤ dist (ω.1 i) (s j) := by
    have H := norm_sub_norm_le (ω.1 i) (s j)
    rw [ht i, hs_norm j, ← dist_eq_norm_sub] at H
    linarith
  change (Finset.univ.image s ∪ Finset.univ.image ω.1).card = 2 * m ∧ _ ∧ _
  have hdisj : Disjoint (Finset.univ.image s) (Finset.univ.image ω.1) := by
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvS
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hvT
    have H := hcross j i
    rw [heq, dist_self] at H
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hs_inj,
      Finset.card_image_of_injective _ ht_inj]
    simp [two_mul]
  · intro v hv
    change v ∈ Finset.univ.image s ∪ Finset.univ.image ω.1 at hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      rw [hs_norm]
      exact ⟨le_rfl, by linarith⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      rw [ht]
      exact ⟨by linarith, le_rfl⟩
  · intro x hx y hy hne
    change x ∈ Finset.univ.image s ∪ Finset.univ.image ω.1 at hx
    change y ∈ Finset.univ.image s ∪ Finset.univ.image ω.1 at hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy <;>
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx <;>
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    · exact hs_sep i j (ne_of_apply_ne s hne)
    · rw [dist_comm]
      exact hcross j i
    · exact hcross i j
    · exact (show γ / 8 ≤ 1 / 4 by linarith).trans (htt i j (ne_of_apply_ne ω.1 hne))

private theorem aspectPadded {d : ℕ} {P Q : Finset (Pt d)} {γ : ℝ} (hγ : 0 < γ)
    (hcard : 2 ≤ Q.card) (hQ : Q ⊆ insert 0 P)
    (hnorm : ∀ x ∈ P, γ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → γ / 8 ≤ dist x y) :
    aspectRatio Q ≤ 16 / γ := by
  classical
  have hball (x : Pt d) (hx : x ∈ Q) : ‖x‖ ≤ 1 := by
    rcases Finset.mem_insert.mp (hQ hx) with rfl | hxP
    · simp
    · exact (hnorm x hxP).2
  have hdist : aspectRatio Q ≤ 2 / (γ / 8) := by
    apply aspectBound hcard (by positivity) (by norm_num)
    intro x hx y hy hxy
    have hupper : dist x y ≤ 2 := by
      have H := dist_triangle x 0 y
      rw [dist_zero_right, dist_zero_left] at H
      linarith [hball x hx, hball y hy]
    refine ⟨?_, hupper⟩
    rcases Finset.mem_insert.mp (hQ hx) with rfl | hxP
    · have hyP : y ∈ P := (Finset.mem_insert.mp (hQ hy)).resolve_left (Ne.symm hxy)
      rw [dist_zero_left]
      linarith [(hnorm y hyP).1]
    · rcases Finset.mem_insert.mp (hQ hy) with rfl | hyP
      · rw [dist_zero_right]
        linarith [(hnorm x hxP).1]
      · exact hsep x hxP y hyP hxy
  convert hdist using 1
  ring

private theorem navigableRestrict {d : ℕ} {P Q R : Finset (Pt d)} {E : Finset (Pt d × Pt d)}
    {α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hPQ : P ⊆ Q)
    (hG : IsSteinerNavigable α Q R E) :
    IsSteinerNavigable β P (R ∪ (Q \ P)) E := by
  classical
  have hvertices : P ∪ (R ∪ (Q \ P)) = Q ∪ R := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hsub : v ∈ P → v ∈ Q := fun hv => hPQ hv
    tauto
  refine ⟨Finset.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro v hv hvP
    rcases Finset.mem_union.mp hv with hvR | hvD
    · exact Finset.disjoint_left.mp hG.1 hvR (hPQ hvP)
    · exact (Finset.mem_sdiff.mp hvD).2 hvP
  · rw [hvertices]
    exact hG.2.1
  · rw [hvertices]
    intro s hs t ht hts
    obtain ⟨v, hv, hcov⟩ := hG.2.2 s hs t (hPQ ht) hts
    exact ⟨v, hv, (show dist v t < dist s t / α from hcov).trans_le
      (div_le_div_of_nonneg_left dist_nonneg hβ hβα)⟩

private theorem smallInstance {n d : ℕ} (hn : 2 ≤ n) (hn₃ : n ≤ 3) (hd : 0 < d) :
    ∃ P : Finset (Pt d), P.card = n ∧ aspectRatio P ≤ 2 ∧
      ∀ (R : Finset (Pt d)) (E : Finset (Pt d × Pt d)) (α : ℝ),
        IsSteinerNavigable α P R E → 1 ≤ E.card := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let f (k : ℕ) : Pt d := EuclideanSpace.single i (k : ℝ)
  have hdist (a b : ℕ) : dist (f a) (f b) = |(a : ℝ) - (b : ℝ)| := by
    simp [f, Real.dist_eq]
  have hf : Function.Injective f := by
    intro a b hab
    have H := hdist a b
    rw [hab, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at H
    exact_mod_cast H
  let P := (Finset.range n).image f
  have hcard : P.card = n := by rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  refine ⟨P, hcard, ?_, ?_⟩
  · have h := aspectBound (P := P) (hcard ▸ hn) (s := 1) (D := 2)
        (by norm_num) (by norm_num)
    rw [div_one] at h
    apply h
    intro a ha b hb hab
    obtain ⟨a, har, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbr, rfl⟩ := Finset.mem_image.mp hb
    have hane : a ≠ b := ne_of_apply_ne f hab
    have ha₂ : a ≤ 2 := by have := Finset.mem_range.mp har; omega
    have hb₂ : b ≤ 2 := by have := Finset.mem_range.mp hbr; omega
    rw [hdist]
    constructor
    · rcases lt_or_gt_of_ne hane with hl | hg
      · have hle : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hle : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
    · have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have ha₂' : (a : ℝ) ≤ 2 := by exact_mod_cast ha₂
      have hb₂' : (b : ℝ) ≤ 2 := by exact_mod_cast hb₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro R E α hG
    have hzero : f 0 ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hone : f 1 ∈ P := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
    obtain ⟨v, hv, _⟩ := hG.2.2 (f 0) (Finset.mem_union_left R hzero)
      (f 1) hone (fun h => by have := hf h; omega)
    exact Finset.card_pos.mpr ⟨_, hv⟩

end SteinerNav.TheoremTwoReduction

open SteinerNav.TheoremTwoReduction

theorem solution : ∃ c A B : ℝ, 0 < c ∧ 0 < A ∧ 0 < B ∧
    ∀ n d : ℕ, 2 ≤ n → c * Real.log n ≤ (d : ℝ) →
    ∀ α : ℝ, 1 + c * Real.log n / (d : ℝ) ≤ α →
    ∃ P : Finset (Pt d), P.card = n ∧
      aspectRatio P ≤ A * (d : ℝ) / Real.log n ∧
      ∀ (R : Finset (Pt d)) (E : Finset (Pt d × Pt d)), IsSteinerNavigable α P R E →
        B * (n : ℝ) ^ 2 * Real.log n / ((d : ℝ) * Real.log d) ≤ (E.card : ℝ) := by
  classical
  refine ⟨256, 1, 1 / 64, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n d hn hd α hα
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog₂.trans (Real.log_le_log (by norm_num) hn₂)
  have hlogn0 : 0 < Real.log (n : ℝ) := by linarith
  have hd₂ : (2 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) :=
    hlog₂.trans (Real.log_le_log (by norm_num) hd₂)
  have hlogd0 : 0 < Real.log (d : ℝ) := by linarith
  by_cases hsmall : n ≤ 3
  · obtain ⟨P, hcard, hratio, hedge⟩ := smallInstance hn hsmall (by exact_mod_cast hd0)
    refine ⟨P, hcard, hratio.trans ?_, ?_⟩
    · rw [one_mul, le_div_iff₀ hlogn0]
      linarith
    · intro R E hG
      have hedgeOne : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hedge R E α hG
      refine le_trans ?_ hedgeOne
      rw [div_le_iff₀ (mul_pos hd0 hlogd0), one_mul]
      have hn₃ : (n : ℝ) ≤ 3 := by exact_mod_cast hsmall
      have hnSq : (n : ℝ) ^ 2 ≤ 9 := by
        have H := pow_le_pow_left₀ (Nat.cast_nonneg n) hn₃ 2
        norm_num at H
        exact H
      calc
        1 / 64 * (n : ℝ) ^ 2 * Real.log n ≤ 1 * Real.log n :=
          mul_le_mul_of_nonneg_right (by linarith) hlogn0.le
        _ ≤ (d : ℝ) * Real.log d := by
          nlinarith [mul_le_mul_of_nonneg_left hlogd hd0.le]
  -- Sample the largest even number of points at most n, then pad with the origin if needed.
  let N := 2 * (n / 2)
  have hN₄ : 4 ≤ N := by dsimp [N]; omega
  have hNn : N ≤ n := by dsimp [N]; omega
  have hnN : n ≤ 2 * N := by dsimp [N]; omega
  have hN_even : Even N := even_iff_two_dvd.mpr ⟨n / 2, rfl⟩
  have hNlog : Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hNn)
  have hdN : 256 * Real.log N ≤ (d : ℝ) := by linarith
  let γ := 256 * Real.log n / (d : ℝ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ₁ : γ ≤ 1 := (div_le_iff₀ hd0).mpr (by simpa using hd)
  have hγd : (d : ℝ) * γ = 256 * Real.log n := by
    dsimp [γ]
    field_simp
  have hα4 : 128 * Real.log N ≤ ((d : ℝ) - 1) * ((1 + γ) - 1) := by
    rw [add_sub_cancel_left]
    have H := mul_le_mul_of_nonneg_right (show (d : ℝ) / 2 ≤ (d : ℝ) - 1 by linarith) hγ.le
    nlinarith [hγd]
  obtain ⟨G, _, hGmeasure, hGedge⟩ := theorem_4 d N hN₄ hN_even (1 + γ) (by linarith)
    (by linarith) hα4
  obtain ⟨ω, hω, ht, hs, htt, hss⟩ := goodOutcome hN₄ (show N / 2 ≤ N by omega) hdN hGmeasure
  let P := twoShell γ ω
  obtain ⟨hPcard, hPnorm, hPsep⟩ := shellGeometry hγ hγ₁ ht hs htt hss
  have hcard : P.card = N := by change P.card = 2 * (N / 2) at hPcard; dsimp [N] at *; omega
  let Q := if N = n then P else insert 0 P
  have hPQ : P ⊆ Q := by
    intro v hv
    by_cases heq : N = n
    · simpa [Q, heq] using hv
    · exact (by simpa [Q, heq] using (Finset.mem_insert_of_mem hv : v ∈ insert 0 P))
  have hQ : Q ⊆ insert 0 P := by
    intro v hv
    by_cases heq : N = n
    · exact Finset.mem_insert_of_mem (by simpa [Q, heq] using hv)
    · simpa [Q, heq] using hv
  have hQcard : Q.card = n := by
    by_cases heq : N = n
    · simpa [Q, heq] using hcard
    · have hzero : (0 : Pt d) ∉ P := by
        intro h
        have H := (hPnorm 0 h).1
        rw [norm_zero] at H
        linarith
      simp only [Q, if_neg heq, Finset.card_insert_of_notMem hzero, hcard]
      dsimp [N] at *
      omega
  refine ⟨Q, hQcard, ?_, ?_⟩
  · have hratio := aspectPadded hγ (show 2 ≤ Q.card by rwa [hQcard]) hQ hPnorm hPsep
    apply hratio.trans
    rw [one_mul, div_le_div_iff₀ hγ hlogn0]
    linarith [hγd]
  · intro R E hGE
    have hGE' := navigableRestrict (show 0 < 1 + γ by linarith) hα hPQ hGE
    have hedge := hGedge ω hω (R ∪ (Q \ P)) E (by simpa [P] using hGE')
    rw [add_sub_cancel_left] at hedge
    have hlogArg : 1 < 2 / γ := (lt_div_iff₀ hγ).mpr (by linarith)
    have hlogArgD : 2 / γ ≤ (d : ℝ) := (div_le_iff₀ hγ).mpr (by linarith [hγd])
    have hlogComp := Real.log_le_log (show 0 < 2 / γ by positivity) hlogArgD
    have hnNr : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hnN
    have hsq : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) ^ 2 := by
      have H := pow_le_pow_left₀ (Nat.cast_nonneg n) hnNr 2
      nlinarith
    apply le_trans _ hedge
    calc
      1 / 64 * (n : ℝ) ^ 2 * Real.log n / ((d : ℝ) * Real.log d) =
          ((n : ℝ) ^ 2 / 4) * γ / (4096 * Real.log d) := by
        dsimp [γ]
        field_simp
        ring
      _ ≤ (N : ℝ) ^ 2 * γ / (4096 * Real.log d) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hγ.le) (by positivity)
      _ ≤ (N : ℝ) ^ 2 * γ / (4096 * Real.log (2 / γ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) (Real.log_pos hlogArg))
          (mul_le_mul_of_nonneg_left hlogComp (by norm_num))
