-- Prove2me | solution 1 for SteinerNav.Supplement.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:32:09.406514+00:00
-- url     : https://prove2.me/submissions/fb39f498-5719-4d9f-bd5d-dce0adb86210

import Definitions.hex_de.hex_37.Def_SteinerNav_Supplement_twoShell
import Theorems.hex_79.hex_2e.Thm_HighDimProb_RandomMatrices_covering_numbers_of_euclidean_ball_and_sphere

open SteinerNav SteinerNav.Supplement RegretBandits.Nonlinear HighDimProb.RandomMatrices
open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace Pointwise ENNReal BigOperators

namespace SteinerNav.CapOccupancy

private theorem sphere_mass (d : ℕ) :
    sphereMeasure d univ = (d : ℝ≥0∞) * volume (ball (0 : Pt d) 1) := by
  rw [sphereMeasure, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]

private theorem sphere_probability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (uniformSphere d) := by
  have hne : sphereMeasure d univ ≠ 0 := by
    rw [sphere_mass]
    exact mul_ne_zero (by exact_mod_cast hd.ne')
      (isOpen_ball.measure_ne_zero (μ := volume) ⟨0, mem_ball_self (by norm_num)⟩)
  have hfin : sphereMeasure d univ ≠ ∞ := by
    rw [sphere_mass]
    exact ENNReal.mul_ne_top (by simp)
      (measure_ball_lt_top (μ := volume) (x := (0 : Pt d)) (r := 1)).ne
  refine ⟨?_⟩
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne hfin]

private theorem sphere_support (d : ℕ) :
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

private theorem sphere_singleton {d : ℕ} (hd : 2 ≤ d) (x : Pt d) :
    uniformSphere d {x} = 0 := by
  let W : Submodule ℝ (Pt d) := ℝ ∙ x
  have hW : W ≠ ⊤ := by
    by_cases hx : x = 0
    · intro htop
      have H : Module.finrank ℝ W = 0 := by simp [W, hx]
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at H
      omega
    · intro htop
      have H := finrank_span_singleton hx (K := ℝ)
      change Module.finrank ℝ W = 1 at H
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at H
      omega
  let S : Set (sphere (0 : Pt d) 1) := Subtype.val ⁻¹' {x}
  have hS : MeasurableSet S := measurable_subtype_coe (measurableSet_singleton _)
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆ (W : Set (Pt d)) := by
    rintro z ⟨t, _, u, ⟨v, hv, rfl⟩, rfl⟩
    have hvx : (v : Pt d) = x := hv
    rw [hvx]
    exact W.smul_mem t (Submodule.mem_span_singleton_self x)
  have hzero := measure_mono_null hcone (Measure.addHaar_submodule (volume : Measure (Pt d)) W hW)
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul, show sphereMeasure d {x} = 0 by
    rw [sphereMeasure, Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
    change (volume : Measure (Pt d)).toSphere S = 0
    rw [Measure.toSphere_apply' _ hS, hzero, mul_zero], mul_zero]

private theorem cap_measurable {d : ℕ} (w : Pt d) (η : ℝ) :
    MeasurableSet {u : Pt d | ‖u‖ = 1 ∧ η < ⟪u, w⟫} :=
  (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun u : Pt d => ⟪u, w⟫)).measurableSet

-- This cap bound is needed only for thresholds at most one quarter.
private theorem cap_prob {d : ℕ} {w : Pt d} (hw : ‖w‖ = 1)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 4) :
    uniformSphere d {u : Pt d | ‖u‖ = 1 ∧ η < ⟪u, w⟫} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) * η ^ 2 / 2)) := by
  let μ : Measure (Pt d) := volume
  let r := 1 - η ^ 2 / 2
  let U : Set (Pt d) := {u | ‖u‖ = 1 ∧ η < ⟪u, w⟫}
  let S : Set (sphere (0 : Pt d) 1) := Subtype.val ⁻¹' U
  have hU : MeasurableSet U := cap_measurable w η
  have hS : MeasurableSet S := measurable_subtype_coe hU
  have hrη : η ≤ r := by
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_left hη₁ hη.le]
  have hr : 0 < r := hη.trans_le hrη
  have hu_close (u : Pt d) (hu : u ∈ U) : ‖u - η • w‖ < r := by
    have hmul := mul_lt_mul_of_pos_left hu.2 hη
    have hsquare : ‖u - η • w‖ ^ 2 < r ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
        hw, mul_one, hu.1]
      dsimp [r]
      nlinarith [sq_nonneg (η ^ 2 / 2)]
    by_contra! h
    exact (not_le_of_gt hsquare) (pow_le_pow_left₀ hr.le h 2)
  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆ ball (η • w) r := by
    rintro z ⟨t, ht, u, ⟨v, hv, rfl⟩, rfl⟩
    have H := hu_close (v : Pt d) hv
    rw [mem_ball, dist_eq_norm_sub]
    have heq : t • (v : Pt d) - η • w =
        t • ((v : Pt d) - η • w) - (1 - t) • (η • w) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [heq]
    calc
      _ ≤ ‖t • ((v : Pt d) - η • w)‖ + ‖(1 - t) • (η • w)‖ := norm_sub_le _ _
      _ = t * ‖(v : Pt d) - η • w‖ + (1 - t) * η := by
        simp [norm_smul, abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht.2), abs_of_pos hη, hw]
      _ < t * r + (1 - t) * r :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left H ht.1)
          (mul_le_mul_of_nonneg_left hrη (sub_nonneg.mpr ht.2.le))
      _ = r := by ring
  have hvol : sphereMeasure d U ≤ sphereMeasure d univ * ENNReal.ofReal (r ^ d) := by
    rw [sphere_mass, sphereMeasure, Measure.map_apply measurable_subtype_coe hU]
    change μ.toSphere S ≤ _
    rw [Measure.toSphere_apply' _ hS, finrank_euclideanSpace_fin]
    calc
      _ ≤ (d : ℝ≥0∞) * μ (ball (η • w) r) := by gcongr
      _ = _ := by
        rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin]
        ac_rfl
  have hmass : uniformSphere d U ≤ ENNReal.ofReal (r ^ d) := by
    rw [uniformSphere, Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ (sphereMeasure d univ)⁻¹ * (sphereMeasure d univ * ENNReal.ofReal (r ^ d)) := by
        gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        have H := ENNReal.inv_mul_le_one (sphereMeasure d univ)
        calc
          _ ≤ 1 * ENNReal.ofReal (r ^ d) := by gcongr
          _ = _ := one_mul _
  apply hmass.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    r ^ d ≤ Real.exp (r - 1) ^ d :=
      pow_le_pow_left₀ hr.le ((Real.log_le_iff_le_exp hr).mp (Real.log_le_sub_one_of_pos hr)) d
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [r]; ring

private theorem sphere_net {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (Pt d), IsEpsNet (sphere (0 : Pt d) 1) (N : Set (Pt d)) ε ∧
      (N.card : ℝ) ≤ (2 / ε + 1) ^ d := by
  classical
  let S := sphere (0 : Pt d) 1
  let cards : Set ℕ := {k | ∃ N : Finset (Pt d), N.card = k ∧ IsEpsNet S (N : Set (Pt d)) ε}
  have hne : cards.Nonempty := by
    obtain ⟨N, hN, hNf, hcover⟩ :=
      Metric.finite_approx_of_totallyBounded (isCompact_sphere (0 : Pt d) 1).totallyBounded ε hε
    refine ⟨hNf.toFinset.card, hNf.toFinset, rfl, ?_, ?_⟩
    · simpa using hN
    · intro x hx
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover hx)
      obtain ⟨hyN, hyx⟩ := Set.mem_iUnion.mp hy
      exact ⟨y, by simpa using hyN, (mem_ball.mp hyx).le⟩
  obtain ⟨N, hcard, hnet⟩ := Nat.sInf_mem hne
  exact ⟨N, hnet, hcard ▸
    (covering_numbers_of_euclidean_ball_and_sphere d hd ε hε).2.2⟩

private theorem ae_tuple {d m : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin m => uniformSphere d),
      (∀ i, ‖u i‖ = 1) ∧ Function.Injective u := by
  classical
  let μ := uniformSphere d
  let ν := Measure.pi fun _ : Fin m => μ
  let := sphere_probability (show 0 < d by omega)
  have heval (i : Fin m) := measurePreserving_eval (fun _ : Fin m => μ) i
  have hunit : ∀ᵐ u ∂ν, ∀ i, ‖u i‖ = 1 := by
    rw [ae_all_iff]
    intro i
    exact (heval i).quasiMeasurePreserving.ae (sphere_support d)
  have hIndep : iIndepFun (fun i (u : Fin m → Pt d) => u i) ν := by
    simpa only [id] using
      (iIndepFun_pi (μ := fun _ : Fin m => μ) (X := fun _ => id) fun _ => aemeasurable_id)
  have hinj : ∀ᵐ u ∂ν, Function.Injective u := by
    change ∀ᵐ u ∂ν, ∀ i j, u i = u j → i = j
    simp only [ae_all_iff]
    intro i j
    by_cases hij : i = j
    · simp [hij]
    have hdiag : MeasurableSet {p : Pt d × Pt d | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hnull : (μ.prod μ) {p | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hdiag]
      have hslice (x : Pt d) : (Prod.mk x) ⁻¹' {p : Pt d × Pt d | p.1 = p.2} = {x} := by
        ext y
        simp [eq_comm]
      simp only [hslice, show ∀ x : Pt d, μ {x} = 0 from sphere_singleton hd, lintegral_zero]
    have hpair := (hIndep.indepFun hij).map_prod_eq_prod_map_map
      (heval i).measurable.aemeasurable (heval j).measurable.aemeasurable
    rw [(heval i).map_eq, (heval j).map_eq] at hpair
    rw [ae_iff]
    have heq : {u : Fin m → Pt d | ¬ (u i = u j → i = j)} =
        (fun u => (u i, u j)) ⁻¹' {p : Pt d × Pt d | p.1 = p.2} := by
      ext u
      simp [hij]
    rw [heq, ← Measure.map_apply (by fun_prop) hdiag, hpair, hnull]
  exact hunit.and hinj

private theorem tuple_units_measurable (d m : ℕ) :
    MeasurableSet {u : Fin m → Pt d | ∀ i, ‖u i‖ = 1} := by
  convert (MeasurableSet.iInter fun i : Fin m =>
    measurableSet_eq_fun (by fun_prop : Measurable fun u : Fin m → Pt d => ‖u i‖)
      (measurable_const : Measurable fun _ : Fin m → Pt d => (1 : ℝ))) using 1
  ext u
  simp

private theorem tuple_injective_measurable (d m : ℕ) :
    MeasurableSet {u : Fin m → Pt d | Function.Injective u} := by
  have H (i j : Fin m) : MeasurableSet {u : Fin m → Pt d | u i = u j → i = j} := by
    by_cases hij : i = j
    · simp [hij]
    · exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.congr
        (by ext u; simp [hij])
  convert MeasurableSet.iInter (fun i => MeasurableSet.iInter (H i)) using 1
  ext u
  simp [Function.Injective]

open scoped Classical in
private theorem cap_overflow {d m L : ℕ} (hd : 0 < d) {U : Set (Pt d)}
    (hU : MeasurableSet U) {q : ℝ≥0∞} (hq : uniformSphere d U ≤ q) :
    ∃ bad : Set (Fin m → Pt d), MeasurableSet bad ∧
      (Measure.pi fun _ : Fin m => uniformSphere d) bad ≤ ((m : ℝ≥0∞) * q) ^ L ∧
      ∀ u ∉ bad, (Finset.univ.filter fun i : Fin m => u i ∈ U).card < L := by
  classical
  let := sphere_probability hd
  let μ := uniformSphere d
  let ν := Measure.pi fun _ : Fin m => μ
  let choices := (Finset.univ : Finset (Fin m)).powersetCard L
  let A (I : Finset (Fin m)) : Set (Fin m → Pt d) := (I : Set (Fin m)).pi fun _ => U
  let bad := ⋃ I ∈ choices, A I
  have hA (I : Finset (Fin m)) : MeasurableSet (A I) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => hU)
  refine ⟨bad, ?_, ?_, ?_⟩
  · exact MeasurableSet.biUnion choices.finite_toSet.countable (fun I _ => hA I)
  · calc
      ν bad ≤ ∑ I ∈ choices, ν (A I) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _I ∈ choices, q ^ L := by
        apply Finset.sum_le_sum
        intro I hI
        have hcard := (Finset.mem_powersetCard.mp hI).2
        change ν ((I : Set (Fin m)).pi fun _ => U) ≤ _
        rw [Measure.pi_pi_finset]
        exact (Finset.prod_le_prod' fun _ _ => hq).trans_eq (by simp [hcard])
      _ = (Nat.choose m L : ℝ≥0∞) * q ^ L := by
        simp [choices, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ((m : ℝ≥0∞) * q) ^ L := by
        rw [mul_pow]
        have H : (Nat.choose m L : ℝ≥0∞) ≤ (m : ℝ≥0∞) ^ L := by
          exact_mod_cast Nat.choose_le_pow m L
        gcongr
  · intro u hu
    by_contra! h
    obtain ⟨I, hI, hIL⟩ := Finset.exists_subset_card_eq h
    have hchoice : I ∈ choices :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIL⟩
    have huA : u ∈ A I := fun i hi => (Finset.mem_filter.mp (hI hi)).2
    exact hu (Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨hchoice, huA⟩⟩)

end SteinerNav.CapOccupancy

open SteinerNav.CapOccupancy

theorem solution (d n : ℕ) (hn : 4 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hd : 128 * Real.log n ≤ ((d : ℝ) - 1) * γ) :
    ∃ G : Set (TwoShellSpace (n / 2) d), MeasurableSet G ∧
      ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ twoShellLaw (n / 2) d G ∧
      ∀ ω ∈ G, (∀ i, ‖ω.1 i‖ = 1) ∧ (∀ i, ‖ω.2 i‖ = 1) ∧ Function.Injective ω.2 ∧
        ∀ w : Pt d, ‖w‖ = 1 →
          ((Finset.univ.filter fun i : Fin (n / 2) =>
            Real.sqrt γ / 2 < ⟪ω.1 i, w⟫).card : ℕ) ≤
              ⌈512 / γ * Real.log (2 / γ)⌉₊ := by
  classical
  let τ := ((d : ℝ) - 1) * γ
  let ε := Real.sqrt γ / 4
  let A := 512 / γ * Real.log (2 / γ)
  let K : ℕ := ⌈A⌉₊
  let L := K + 1
  let m := n / 2
  let μ := uniformSphere d
  let ν := Measure.pi fun _ : Fin m => μ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hτ : 0 < τ := (by positivity : 0 < 128 * Real.log (n : ℝ)).trans_le hd
  have hdR : 0 < (d : ℝ) - 1 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hγ.le)) hτ
  have hd' : 2 ≤ d := by
    have H : 1 < d := by exact_mod_cast (show (1 : ℝ) < d by linarith)
    omega
  have hd0 : 0 < d := by omega
  let := sphere_probability hd0
  have hε : 0 < ε := div_pos (Real.sqrt_pos.2 hγ) (by norm_num)
  have hε_le : ε ≤ 1 / 4 := by
    have H := Real.sqrt_le_sqrt hγ₁
    rw [Real.sqrt_one] at H
    dsimp [ε]
    linarith
  have hε_sq : ε ^ 2 = γ / 16 := by
    dsimp [ε]
    rw [div_pow, Real.sq_sqrt hγ.le]
    ring
  obtain ⟨N, hnet, hNcard⟩ := sphere_net hd0 hε
  have hNbound : (N.card : ℝ) ≤ (2 / γ) ^ (4 * d) := by
    have hsqrt : γ ≤ Real.sqrt γ := by
      have H : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
      have H' : Real.sqrt γ ≤ 1 := by simpa using Real.sqrt_le_sqrt hγ₁
      nlinarith [mul_le_mul_of_nonneg_left H' (Real.sqrt_nonneg γ)]
    have hγ4 : γ ^ 4 ≤ γ := by
      have H : γ ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hγ.le hγ₁ 3
      simpa only [show (4 : ℕ) = 3 + 1 by decide, pow_succ, one_mul]
        using mul_le_mul_of_nonneg_right H hγ.le
    have hbase : 2 / ε + 1 ≤ (2 / γ) ^ 4 := calc
      2 / ε + 1 = 8 / Real.sqrt γ + 1 := by dsimp [ε]; ring
      _ ≤ 8 / γ + 1 := add_le_add_left
        (div_le_div_of_nonneg_left (by norm_num) hγ hsqrt) _
      _ ≤ 16 / γ := by
        apply (le_div_iff₀ hγ).2
        rw [add_mul, div_mul_cancel₀ _ hγ.ne', one_mul]
        linarith
      _ ≤ (2 / γ) ^ 4 := by
        rw [div_pow]
        norm_num
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hγ 4) hγ4
    exact hNcard.trans (by rw [pow_mul]; gcongr)
  let U (w : Pt d) : Set (Pt d) := {u | ‖u‖ = 1 ∧ ε < ⟪u, w⟫}
  let q := ENNReal.ofReal (Real.exp (-τ / 32))
  have hU (w : N) : μ (U w) ≤ q := by
    have hw : ‖(w : Pt d)‖ = 1 := by simpa using hnet.1 w.property
    apply (cap_prob hw hε hε_le).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hε_sq]
    dsimp [τ]
    linarith
  choose B hBm hBp hBg using fun w : N =>
    cap_overflow (m := m) (L := L) hd0 (cap_measurable (w : Pt d) ε) (hU w)
  let bad : Set (Fin m → Pt d) := ⋃ w : N, B w
  have hbad_meas : MeasurableSet bad := MeasurableSet.iUnion hBm
  have hbad : ν bad ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
    have hsum : ν bad ≤ (N.card : ℝ≥0∞) * ((m : ℝ≥0∞) * q) ^ L := calc
      ν bad ≤ ∑ w : N, ν (B w) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _w : N, ((m : ℝ≥0∞) * q) ^ L := Finset.sum_le_sum fun w _ => hBp w
      _ = _ := by simp [nsmul_eq_mul]
    have hmR : (m : ℝ) ≤ n := by exact_mod_cast (Nat.div_le_self n 2)
    have hbase : (m : ℝ) * Real.exp (-τ / 32) ≤ Real.exp (-τ / 64) := calc
      _ ≤ Real.exp (τ / 64) * Real.exp (-τ / 32) := by
        have H : (m : ℝ) ≤ Real.exp (τ / 64) := by
          rw [← Real.exp_log hn0] at hmR
          exact hmR.trans (Real.exp_le_exp.mpr (by linarith [show 128 * Real.log n ≤ τ from hd]))
        gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hpow : ((m : ℝ≥0∞) * q) ^ L ≤ ENNReal.ofReal (Real.exp (-(τ / 64) * L)) := by
      dsimp only [q]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
        ← ENNReal.ofReal_pow (by positivity)]
      rw [show -(τ / 64) * (L : ℝ) = (L : ℝ) * (-τ / 64) by ring, Real.exp_nat_mul]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hbase L)
    have hlog : 0 ≤ Real.log (2 / γ) :=
      Real.log_nonneg ((le_div_iff₀ hγ).2 (by linarith))
    have hcancel : τ / 64 * A = 8 * ((d : ℝ) - 1) * Real.log (2 / γ) := by
      dsimp [τ, A]
      field_simp
      ring
    have hdom : (4 * (d : ℝ)) * Real.log (2 / γ) ≤ τ / 64 * (K : ℝ) := calc
      _ ≤ 8 * ((d : ℝ) - 1) * Real.log (2 / γ) :=
        mul_le_mul_of_nonneg_right (by
          have H : (2 : ℝ) ≤ d := by exact_mod_cast hd'
          linarith) hlog
      _ = τ / 64 * A := hcancel.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    have hexponent : ((4 * d : ℕ) : ℝ) * Real.log (2 / γ) + -(τ / 64) * (L : ℝ) ≤
        -Real.log n := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, L, Nat.cast_add, Nat.cast_one]
      linarith [show 128 * Real.log n ≤ τ from hd]
    apply hsum.trans
    calc
      _ ≤ ENNReal.ofReal ((2 / γ) ^ (4 * d)) * ENNReal.ofReal (Real.exp (-(τ / 64) * L)) := by
        have H : (N.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 / γ) ^ (4 * d)) := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hNbound
        gcongr
      _ ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_log (show 0 < 2 / γ by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
        calc
          _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr hexponent
          _ = _ := by rw [Real.exp_neg, Real.exp_log hn0, one_div]
  let Ωgood : Set (TwoShellSpace m d) := {ω |
    (∀ i, ‖ω.1 i‖ = 1) ∧ (∀ i, ‖ω.2 i‖ = 1) ∧ Function.Injective ω.2}
  have hΩ_meas : MeasurableSet Ωgood :=
    ((tuple_units_measurable d m).preimage measurable_fst).inter
      (((tuple_units_measurable d m).preimage measurable_snd).inter
        ((tuple_injective_measurable d m).preimage measurable_snd))
  have hfst : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (ν.prod ν) ν := measurePreserving_snd
  have hΩ_ae : ∀ᵐ ω ∂twoShellLaw m d, ω ∈ Ωgood := by
    have ht := hfst.quasiMeasurePreserving.ae (ae_tuple (m := m) hd')
    have hs := hsnd.quasiMeasurePreserving.ae (ae_tuple (m := m) hd')
    filter_upwards [ht, hs] with ω htω hsω
    exact ⟨htω.1, hsω.1, hsω.2⟩
  let G : Set (TwoShellSpace m d) := (Prod.fst ⁻¹' badᶜ) ∩ Ωgood
  refine ⟨G, (hbad_meas.compl.preimage measurable_fst).inter hΩ_meas, ?_, ?_⟩
  · change _ ≤ twoShellLaw m d ((Prod.fst ⁻¹' badᶜ) ∩ Ωgood)
    rw [inter_comm, Measure.measure_inter_eq_of_ae hΩ_ae]
    change _ ≤ (ν.prod ν) (Prod.fst ⁻¹' badᶜ)
    rw [hfst.measure_preimage hbad_meas.compl.nullMeasurableSet, prob_compl_eq_one_sub hbad_meas]
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hbad 1
  · intro ω hω
    refine ⟨hω.2.1, hω.2.2.1, hω.2.2.2, ?_⟩
    intro w hw
    obtain ⟨v, hv, hdist⟩ := hnet.2 w (by simpa using hw)
    let vN : N := ⟨v, hv⟩
    have hgood := hBg vN ω.1 (show ω.1 ∉ B vN from fun hB =>
      hω.1 (Set.mem_iUnion.mpr ⟨vN, hB⟩))
    have hsubset : (Finset.univ.filter fun i : Fin m => Real.sqrt γ / 2 < ⟪ω.1 i, w⟫) ⊆
        (Finset.univ.filter fun i : Fin m => ω.1 i ∈ U v) := by
      intro i hi
      have hiw := (Finset.mem_filter.mp hi).2
      have hunit := hω.2.1 i
      have hinter := real_inner_le_norm (ω.1 i) (w - v)
      rw [hunit, one_mul, ← dist_eq_norm_sub, inner_sub_right] at hinter
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunit,
        by dsimp [ε] at *; linarith⟩
    have hgood' : (Finset.univ.filter fun i : Fin m => ω.1 i ∈ U v).card < L := by
      simpa only [U, vN] using hgood
    have H := (Finset.card_le_card hsubset).trans_lt hgood'
    exact Nat.le_of_lt_succ H
