-- Prove2me | solution 1 for CorreaThreshold.Tight.bound_K0
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T12:10:10.062034+00:00
-- url     : https://prove2.me/submissions/b7e0a5cc-b75f-45b5-8ad3-070cedc75e56

import Definitions.hex_05.hex_a7.Def_CorreaThreshold_Tight_Setting

open CorreaThreshold.Tight SamuelCahnProphet.IID MeasureTheory
open scoped ENNReal

noncomputable section

private theorem high_gt_one (n : ℕ) (hn : 2 ≤ n) : 1 < hi n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (lt_div_iff₀ (sub_pos.mpr Real.exp_one_gt_two)).2 (by
    linarith [Real.exp_one_lt_three])


private theorem weighted_geom_bound (p q : ℝ) (m k : ℕ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ 1 - q - p)
    (hr : 0 < 1 - q) (hk : k ≤ m) (hm : 0 < m)
    (hexp : p / 2 ≤ (m - 1 : ℕ) * q) :
    (1 - q) ^ m - (1 - q - p) ^ k * (1 - q) ^ (m - k) ≤
      1 - Real.exp (-(k : ℝ) * p) := by
  let r := 1 - q
  let t := (r - p) / r
  let v := Real.exp (-p)
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have ht0 : 0 ≤ t := div_nonneg ha hr.le
  have ht : t ≤ v := by
    have hpr : p ≤ p / r := (le_div_iff₀ hr).2 (by nlinarith [mul_le_mul_of_nonneg_left hr1 hp])
    have ht' : t = 1 - p / r := by dsimp [t]; rw [sub_div, div_self hr.ne']
    rw [ht']
    exact (by linarith : 1 - p / r ≤ 1 - p).trans (Real.one_sub_le_exp_neg p)
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  have ht1 := ht.trans hv1
  have hnorm : (r - p) ^ k * r ^ (m - k) = t ^ k * r ^ m := by
    rw [show r - p = t * r by exact (div_mul_cancel₀ _ hr.ne').symm, mul_pow, mul_assoc,
      ← pow_add, Nat.add_sub_of_le hk]
  have hcoeff : p * r ^ (m - 1) ≤ 1 - v := by
    have hrpow : r ^ (m - 1) ≤ Real.exp (-(p / 2)) := by
      calc
        r ^ (m - 1) ≤ Real.exp (-q) ^ (m - 1) :=
          pow_le_pow_left₀ hr.le (Real.one_sub_le_exp_neg q) _
        _ = Real.exp (-(↑(m - 1) * q)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(p / 2)) := Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left hrpow hp).trans ?_
    have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ p / 2 by positivity)
    rw [Real.sinh_eq] at hs
    have hs' := mul_le_mul_of_nonneg_right (show p ≤ Real.exp (p / 2) - Real.exp (-(p / 2)) by linarith [hs])
      (Real.exp_pos (-(p / 2))).le
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add] at hs'
    simpa [show p / 2 + -(p / 2) = 0 by ring, show -(p / 2) + -(p / 2) = -p by ring] using hs'
  change r ^ m - (r - p) ^ k * r ^ (m - k) ≤ _
  rw [hnorm, ← one_sub_mul, ← geom_sum_mul_of_le_one ht1,
    show Real.exp (-(k : ℝ) * p) = v ^ k by dsimp [v]; rw [← Real.exp_nat_mul]; ring_nf,
    ← geom_sum_mul_of_le_one hv1]
  have hrewrite : (1 - t) * r ^ m = p * r ^ (m - 1) := by
    have hm' : (m - 1) + 1 = m := by omega
    rw [← hm', pow_succ]
    dsimp [t]
    field_simp [show r ≠ 0 from hr.ne'] <;> ring
  rw [mul_assoc, hrewrite]
  exact mul_le_mul (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ ht0 ht i))
    hcoeff (by positivity) (by positivity)

theorem solution (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n ^ 2) :
    (∫⁻ x in {x | Kcount n x = 0}, ENNReal.ofReal (ratioS (kRule n k) x)
      ∂(iidLaw (lawN n) (n ^ 2))) ≤
      ENNReal.ofReal (1 - Real.exp (-(k : ℝ) / n)) := by
  classical
  let m := n ^ 2
  let p : ℝ := 1 / (n : ℝ)
  let q : ℝ := 1 / (n : ℝ) ^ 3
  let r := 1 - q
  let a := r - p
  let μ := lawN n
  let ν := iidLaw μ m
  let s : Finset (Fin m) := Finset.univ.filter (fun i => i.val < k)
  let B : Set ℝ := {0, 1}
  let C : Set ℝ := insert (hi n) B
  let D : Set (Fin m → ℝ) := Set.univ.pi (fun _ => B)
  let Z : Set (Fin m → ℝ) := Set.univ.pi (fun i => if i ∈ s then {0} else B)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hp' : p ≤ 1 / 2 := by dsimp [p]; gcongr
  have hqp : q = p ^ 3 := by dsimp [q, p]; ring
  have hq' : q ≤ 1 / 8 := by rw [hqp]; nlinarith [pow_le_pow_left₀ hp hp' 3]
  have ha : 0 ≤ a := by dsimp [a, r]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have H1 := high_gt_one n hn
  have H0 : hi n ≠ 0 := by linarith
  have hB : MeasurableSet B := by dsimp [B]; measurability
  have hC : MeasurableSet C := by dsimp [C]; measurability
  have hD : MeasurableSet D := MeasurableSet.univ_pi (fun _ => hB)
  have hZ : MeasurableSet Z := MeasurableSet.univ_pi fun i => by
    split_ifs <;> simp [hB]
  have hsub : Z ⊆ D := by
    intro x hx i hi
    have hxi := hx i hi
    by_cases hh : i ∈ s
    · simp [Z, hh] at hxi
      simp [B, hxi]
    · simpa [Z, hh] using hxi
  have hμform : μ = ENNReal.ofReal q • Measure.dirac (hi n) +
      ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal a • Measure.dirac 0 := by
    change lawN n = _
    rw [show a = 1 - 1 / (n : ℝ) - 1 / (n : ℝ) ^ 3 by dsimp [a, r, p, q]; ring]
    rfl
  have hμ0 : μ {0} = ENNReal.ofReal a := by
    rw [hμform]
    simp [Measure.dirac_apply, Set.indicator, H0, H1.ne']
  have hμB : μ B = ENNReal.ofReal r := by
    rw [hμform]
    simp [B, Measure.dirac_apply, Set.indicator, H0, H1.ne', ← ENNReal.ofReal_add hp ha]
    congr 1
    dsimp [a]
    ring
  have hμC : ∀ᵐ x ∂μ, x ∈ C := by
    apply ae_iff.2
    rw [hμform]
    simp [C, B, Measure.dirac_apply, Set.indicator]
  haveI : IsFiniteMeasure μ := ⟨by rw [hμform]; simp [ENNReal.add_lt_top]⟩
  have hsupp : ∀ᵐ x ∂ν, ∀ i, x i ∈ C := by
    apply ae_all_iff.2
    intro i
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => μ) (i := i) hμC
  have hK : MeasurableSet {x : Fin m → ℝ | Kcount n x = 0} := by
    have heq : {x : Fin m → ℝ | Kcount n x = 0} =
        Set.univ.pi (fun _ : Fin m => ({hi n} : Set ℝ)ᶜ) := by
      ext x
      simp [Kcount, Finset.filter_eq_empty_iff, Set.mem_pi] <;> tauto
    rw [heq]
    exact MeasurableSet.univ_pi (fun _ => (measurableSet_singleton _).compl)
  have hInt : (∫⁻ x in {x : Fin m → ℝ | Kcount n x = 0},
      ENNReal.ofReal (ratioS (kRule n k) x) ∂ν) = ν (D \ Z) := by
    rw [← lintegral_indicator hK, ← lintegral_indicator_one (hD.diff hZ)]
    apply lintegral_congr_ae
    filter_upwards [hsupp] with x hx
    have hDk : x ∈ D ↔ Kcount n x = 0 := by
      simp only [D, Set.mem_univ_pi, Kcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, true_implies]
      constructor
      · intro h i hi
        have hh := h i
        simp [B, hi, H0, H1.ne'] at hh
      · intro h i
        simpa [C, @h i] using hx i
    by_cases hd : x ∈ D
    · have h0 := hDk.mp hd
      have hb : ∀ i, x i = 0 ∨ x i = 1 := fun i => by
        simpa [B] using hd i (Set.mem_univ i)
      let S : Finset (Fin m) := Finset.univ.filter (fun i => i ∈ s ∧ x i = 1)
      have hacc : (Finset.univ.filter (fun i => kRule n k i < ENNReal.ofReal (x i))) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hb i with h | h <;> by_cases hi : i.val < k <;>
          simp [kRule, S, s, h, hi]
      have hzero : x ∈ Z ↔ S = ∅ := by
        simp only [Z, Set.mem_univ_pi, S, Finset.filter_eq_empty_iff, Finset.mem_univ,
          true_implies, not_and]
        constructor
        · intro h i hi
          have hxi := h i
          simp [hi] at hxi
          simp [hxi]
        · intro h i
          by_cases hi : i ∈ s
          · rcases hb i with hxi | hxi
            · simp [hxi, hi]
            · exact (@h i hi hxi).elim
          · simpa [hi] using hd i (Set.mem_univ i)
      have hsum : (∑ i ∈ S, x i) = (S.card : ℝ) := by
        trans ∑ _i ∈ S, (1 : ℝ)
        · exact Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2.2)
        · simp
      change Set.indicator {x : Fin m → ℝ | Kcount n x = 0}
          (fun x => ENNReal.ofReal (ratioS (kRule n k) x)) x =
        Set.indicator (D \ Z) 1 x
      rw [Set.indicator_of_mem (s := {x : Fin m → ℝ | Kcount n x = 0}) (a := x) h0]
      unfold ratioS
      dsimp only
      rw [hacc, hsum]
      by_cases hz : x ∈ Z
      · simp [hz, hzero.mp hz]
      · have hs : S.card ≠ 0 := fun hh => hz (hzero.mpr (Finset.card_eq_zero.mp hh))
        rw [div_self (by exact_mod_cast hs)]
        simp [hd, hz]
    · have h0 : x ∉ {x : Fin m → ℝ | Kcount n x = 0} := fun hh => hd (hDk.mpr hh)
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem (fun hh => hd hh.1)]
  have hcard : s.card = k := by
    have himage : s = (Finset.range k).attach.image (fun i =>
        (⟨i.val, (Finset.mem_range.mp i.property).trans_le hk⟩ : Fin m)) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and]
      constructor
      · intro hi
        exact ⟨⟨i.val, Finset.mem_range.2 hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact Finset.mem_range.mp j.property
    rw [himage, Finset.card_image_of_injective _ (fun i j h => Subtype.ext (congrArg Fin.val h))]
    simp
  have hmassD : ν D = ENNReal.ofReal (r ^ m) := by
    change Measure.pi (fun _ : Fin m => μ) _ = _
    rw [Measure.pi_pi]
    simp [hμB, ENNReal.ofReal_pow hr.le]
  have hmassZ : ν Z = ENNReal.ofReal (a ^ k * r ^ (m - k)) := by
    change Measure.pi (fun _ : Fin m => μ) _ = _
    rw [Measure.pi_pi]
    simp only [apply_ite μ, hμ0, hμB, Finset.prod_ite, Finset.prod_const]
    have hcs : (Finset.univ.filter fun i : Fin m => i ∉ s).card = m - k := by
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ s), hcard]
      simp
    simp [Finset.filter_mem_eq_inter, hcard, hcs, ENNReal.ofReal_mul (pow_nonneg ha _),
      ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hr.le]
  have hdiff : ν (D \ Z) = ENNReal.ofReal (r ^ m - a ^ k * r ^ (m - k)) := by
    rw [measure_sdiff hsub hZ.nullMeasurableSet (by rw [hmassZ]; simp), hmassD, hmassZ,
      ENNReal.ofReal_sub _ (by positivity)]
  have hexp : p / 2 ≤ (m - 1 : ℕ) * q := by
    have hmn : 1 ≤ m := by omega
    rw [Nat.cast_sub hmn, Nat.cast_one]
    dsimp [m, p, q]
    push_cast
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 3)).2
    field_simp [hn0.ne']
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  rw [hInt, hdiff]
  apply ENNReal.ofReal_le_ofReal
  convert weighted_geom_bound p q m k hp hq ha hr hk hm hexp using 2 <;>
    simp [p, q, a, r] <;> ring
