-- Prove2me | solution 1 for EthierKurtz.SMI.canon_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:53:53.557286+00:00
-- url     : https://prove2.me/submissions/f1aa8cdb-aec9-418d-afd7-9d77e7ae9b9d

import Mathlib
import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
import Theorems.hex_78.hex_78.Thm_EthierKurtz_SMI_canon_approx
import Theorems.hex_e2.hex_fe.Thm_EthierKurtz_SMI_mds_maximal_tail

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.ModulusAux

/-- partial sums `S_j = ∑_{k<j} x(k+1)` -/
noncomputable def Sfun (j : ℕ) (x : ℤ → ℝ) : ℝ := ∑ k ∈ Finset.range j, x ((k : ℤ) + 1)

/-- running maximum `max_{j ≤ L} |S_j|` -/
noncomputable def Mx (L : ℕ) (x : ℤ → ℝ) : ℝ :=
  (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one (fun j => |Sfun j x|)

lemma measurable_Sfun (j : ℕ) : Measurable (Sfun j) := by
  unfold Sfun
  exact Finset.measurable_sum _ fun k _ => measurable_pi_apply _

lemma measurable_Mx (L : ℕ) : Measurable (Mx L) := by
  unfold Mx
  exact Finset.measurable_range_sup'' fun k _ => (measurable_Sfun k).abs

lemma integrable_sup' {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} (L : ℕ)
    (g : ℕ → Ω → ℝ) (hg : ∀ j, Integrable (g j) P) :
    Integrable (fun x => (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
      (fun j => g j x)) P := by
  have : (fun x => (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
      (fun j => g j x)) = (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one g := by
    funext x; rw [Finset.sup'_apply]
  rw [this]
  exact Finset.sup'_induction (p := fun f => Integrable f P) _ _
    (fun f hf g hg => Integrable.sup hf hg) fun j _ => hg j

lemma tail (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 0 < L → ∀ y : ℝ, 0 < y →
      c * L ≤ y ^ 2 → y ^ 2 * μ.real {x | y ≤ Mx L x} ≤ ρ * L := by
  obtain ⟨ℱ, D, s, hadapt, hL2, hident, hmds, hcent, -, -, -, N₀, hN₀⟩ :=
    canon_approx μ δ h (ρ / 8) (by positivity)
  obtain ⟨l₀, hl₀, hl⟩ := mds_maximal_tail μ ℱ D hadapt hL2 hident hmds hcent (ρ / 8) (by positivity)
  refine ⟨4 * l₀ ^ 2, by positivity, N₀, fun L hL hLpos y hy hcy => ?_⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLr
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLr.le
  set l := y / (2 * Real.sqrt L) with hl_def
  have hlL : l * Real.sqrt L = y / 2 := by
    rw [hl_def]; field_simp
  have hl2 : l ^ 2 = y ^ 2 / (4 * L) := by
    rw [hl_def, div_pow, mul_pow, hsq]; ring
  have hll : l₀ ≤ l := by
    rw [hl_def, le_div_iff₀ (by positivity)]
    have h1 : (l₀ * (2 * Real.sqrt L)) ^ 2 ≤ y ^ 2 := by
      rw [mul_pow, mul_pow, hsq]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hy.le (by norm_num)).1 h1
  have hM := hl l hll L hLpos
  rw [hlL, hl2] at hM
  -- error part
  set F : (ℤ → ℝ) → ℝ := fun x => (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
    (fun j => (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x)) ^ 2) with hF
  have hFint : Integrable F μ := by
    refine integrable_sup' L _ fun j => ?_
    refine MemLp.integrable_sq ?_
    refine memLp_finsetSum _ fun k _ => ?_
    refine MemLp.sub ?_ (hL2 k)
    refine (h.2.2.2.1 ((k : ℤ) + 1)).mono_exponent ?_
    have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [this]; exact ENNReal.ofReal_le_ofReal (by linarith [h.2.2.1])
  have hF0 : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall fun x => by
    simp only [hF, Pi.zero_apply]
    exact (sq_nonneg _).trans (Finset.le_sup' (f := fun j =>
      (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x)) ^ 2) (Finset.mem_range.2 (Nat.succ_pos L)))
  have hMk := mul_meas_ge_le_integral_of_nonneg hF0 hFint (y ^ 2 / 4)
  have hint := hN₀ L hL
  -- inclusion
  have hsub : {x | y ≤ Mx L x} ⊆
      {x | y / 2 ≤ (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ k ∈ Finset.range j, D k x|)} ∪ {x | y ^ 2 / 4 ≤ F x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Mx, Finset.le_sup'_iff] at hx
    obtain ⟨j, hj, hyj⟩ := hx
    have hdec : Sfun j x = ∑ k ∈ Finset.range j, D k x +
        ∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x) := by
      rw [Sfun, ← Finset.sum_add_distrib]; congr 1; ext k; ring
    rcases le_or_gt (y / 2) (|∑ k ∈ Finset.range j, D k x|) with h1 | h1
    · left
      simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff]
      exact ⟨j, hj, h1⟩
    · right
      simp only [Set.mem_ofPred_eq, hF, Finset.le_sup'_iff]
      refine ⟨j, hj, ?_⟩
      have h2 : y / 2 ≤ |∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x)| := by
        have := abs_add_le (∑ k ∈ Finset.range j, D k x)
          (∑ k ∈ Finset.range j, (x ((k : ℤ) + 1) - D k x))
        rw [← hdec] at this
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      rw [sq_abs] at h3
      nlinarith
  have hU := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hLy : y ^ 2 * μ.real {x | y / 2 ≤ (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ k ∈ Finset.range j, D k x|)} ≤ ρ / 2 * L := by
    have h4 : y ^ 2 / (4 * L) * μ.real {x | y / 2 ≤ (Finset.range (L + 1)).sup'
        Finset.nonempty_range_add_one (fun j => |∑ k ∈ Finset.range j, D k x|)} ≤ ρ / 8 := hM
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
    linarith
  have hFy : y ^ 2 * μ.real {x | y ^ 2 / 4 ≤ F x} ≤ ρ / 2 * L := by
    have : ∫ x, F x ∂μ ≤ ρ / 8 * L := hint
    nlinarith
  calc y ^ 2 * μ.real {x | y ≤ Mx L x} ≤ y ^ 2 * (μ.real {x | y / 2 ≤
        (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |∑ k ∈ Finset.range j, D k x|)} + μ.real {x | y ^ 2 / 4 ≤ F x}) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
    _ ≤ ρ * L := by nlinarith

/-- block oscillation `max_{k ≤ L} |S(bL+k) - S(bL)|` -/
noncomputable def bmax (S : ℕ → ℝ) (L b : ℕ) : ℝ :=
  (Finset.range (L + 1)).sup' Finset.nonempty_range_add_one (fun k => |S (b * L + k) - S (b * L)|)

lemma le_bmax (S : ℕ → ℝ) (L b k : ℕ) (hk : k ≤ L) :
    |S (b * L + k) - S (b * L)| ≤ bmax S L b :=
  Finset.le_sup' (f := fun k => |S (b * L + k) - S (b * L)|) (Finset.mem_range.2 (by omega))

lemma bmax_nonneg (S : ℕ → ℝ) (L b : ℕ) : 0 ≤ bmax S L b :=
  (abs_nonneg _).trans (le_bmax S L b 0 (Nat.zero_le _))

lemma block_le (S : ℕ → ℝ) (L : ℕ) (hL : 0 < L) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ i + L) :
    |S j - S i| ≤ 3 * max (bmax S L (i / L)) (bmax S L (i / L + 1)) := by
  set b := i / L with hb
  have hdm : b * L + i % L = i := by rw [mul_comm]; exact Nat.div_add_mod i L
  have hr : i % L < L := Nat.mod_lt _ hL
  set r := i % L
  have h1 := le_max_left (bmax S L b) (bmax S L (b + 1))
  have h2 := le_max_right (bmax S L b) (bmax S L (b + 1))
  have hi : |S (b * L + r) - S (b * L)| ≤ bmax S L b := le_bmax S L b r hr.le
  rw [hdm] at hi
  rcases le_or_gt j (b * L + L) with hjb | hjb
  · have hj' : |S (b * L + (j - b * L)) - S (b * L)| ≤ bmax S L b := le_bmax S L b _ (by omega)
    rw [show b * L + (j - b * L) = j by omega] at hj'
    have : |S j - S i| ≤ |S j - S (b * L)| + |S i - S (b * L)| := by
      have := abs_sub_le (S j) (S (b * L)) (S i)
      rwa [abs_sub_comm (S (b * L)) (S i)] at this
    linarith [bmax_nonneg S L (b + 1)]
  · have hj' : |S ((b + 1) * L + (j - (b + 1) * L)) - S ((b + 1) * L)| ≤ bmax S L (b + 1) :=
      le_bmax S L (b + 1) _ (by rw [Nat.succ_mul]; omega)
    rw [show (b + 1) * L + (j - (b + 1) * L) = j by rw [Nat.succ_mul]; omega] at hj'
    have hm : |S (b * L + L) - S (b * L)| ≤ bmax S L b := le_bmax S L b L le_rfl
    rw [← Nat.succ_mul] at hm
    have e : S j - S i = (S j - S ((b + 1) * L)) + (S ((b + 1) * L) - S (b * L)) -
        (S i - S (b * L)) := by ring
    have : |S j - S i| ≤ |S j - S ((b + 1) * L)| + |S ((b + 1) * L) - S (b * L)| +
        |S i - S (b * L)| := by
      rw [e]; exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    linarith

lemma block_le' (S : ℕ → ℝ) (L : ℕ) (hL : 0 < L) (i j : ℕ) (h1 : i ≤ j + L) (h2 : j ≤ i + L) :
    ∃ b, b ≤ min i j / L + 1 ∧ |S i - S j| ≤ 3 * bmax S L b := by
  rcases le_total i j with hij | hij
  · have := block_le S L hL i j hij h2
    rw [abs_sub_comm, min_eq_left hij]
    rcases le_total (bmax S L (i / L)) (bmax S L (i / L + 1)) with h | h
    · exact ⟨i / L + 1, le_rfl, by rwa [max_eq_right h] at this⟩
    · exact ⟨i / L, by omega, by rwa [max_eq_left h] at this⟩
  · have := block_le S L hL j i hij h1
    rw [min_eq_right hij]
    rcases le_total (bmax S L (j / L)) (bmax S L (j / L + 1)) with h | h
    · exact ⟨j / L + 1, le_rfl, by rwa [max_eq_right h] at this⟩
    · exact ⟨j / L, by omega, by rwa [max_eq_left h] at this⟩

lemma Sfun_shift (a j : ℕ) (x : ℤ → ℝ) :
    Sfun (a + j) x - Sfun a x = Sfun j (fun i => x (i + (a : ℤ))) := by
  unfold Sfun
  rw [Finset.sum_range_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1; push_cast; ring

lemma bmax_shift (L b : ℕ) (x : ℤ → ℝ) :
    bmax (fun j => Sfun j x) L b = Mx L (fun i => x (i + ((b * L : ℕ) : ℤ))) := by
  unfold bmax Mx
  congr 1; ext k; rw [Sfun_shift]

lemma map_shiftN (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (k : ℕ) :
    Measure.map (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) μ = μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (fun (x : ℤ → ℝ) (i : ℤ) => x (i + ((k + 1 : ℕ) : ℤ))) =
        (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) ∘ (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) := by
      ext x i; simp only [Function.comp_apply]; congr 1; push_cast; ring
    have hA : Measurable (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hB : Measurable (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [h1, ← Measure.map_map hA hB, hshift, ih]

lemma measure_bmax (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (L b : ℕ) (y : ℝ) :
    μ {x | y ≤ bmax (fun j => Sfun j x) L b} = μ {x | y ≤ Mx L x} := by
  have hA : Measurable (fun (x : ℤ → ℝ) (i : ℤ) => x (i + ((b * L : ℕ) : ℤ))) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hS : MeasurableSet {x : ℤ → ℝ | y ≤ Mx L x} :=
    measurableSet_le measurable_const (measurable_Mx L)
  have : {x | y ≤ bmax (fun j => Sfun j x) L b} =
      (fun (x : ℤ → ℝ) (i : ℤ) => x (i + ((b * L : ℕ) : ℤ))) ⁻¹' {x | y ≤ Mx L x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, bmax_shift]
  rw [this, ← Measure.map_apply hA hS, map_shiftN μ hshift]

end EthierKurtz.SMI.ModulusAux

open EthierKurtz.SMI EthierKurtz.SMI.ModulusAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      μ {x | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |canonX n s x - canonX n t x|} ≤
        ENNReal.ofReal η := by
  have hT0 : (0 : ℝ) ≤ T := T.2
  set ρ : ℝ := η * ε ^ 2 / (9 * ((T : ℝ) + 4)) with hρ_def
  have hρ : 0 < ρ := by positivity
  obtain ⟨c, hc, L₀, htail⟩ := tail μ δ h ρ hρ
  set d : ℝ := min 1 (ε ^ 2 / (18 * c)) with hd_def
  have hd : 0 < d := by positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hcd : c * d ≤ ε ^ 2 / 18 := by
    have : d ≤ ε ^ 2 / (18 * c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨d, hd, ⌈max 2 (L₀ : ℝ) / d⌉₊, fun n hn => ?_⟩
  set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm_def
  have hm : 0 < m := by positivity
  have hmd : max 2 (L₀ : ℝ) ≤ m * d := by
    have h1 : max 2 (L₀ : ℝ) / d ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hd] at h1
    have : (n : ℝ) ≤ m := by rw [hm_def]; push_cast; linarith
    nlinarith
  have hmd2 : 2 ≤ m * d := (le_max_left _ _).trans hmd
  set L : ℕ := ⌈m * d⌉₊ + 1 with hL_def
  have hLlow : m * d ≤ L := by
    rw [hL_def]; push_cast; linarith [Nat.le_ceil (m * d)]
  have hLup : (L : ℝ) ≤ 2 * (m * d) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ m * d by positivity)
    rw [hL_def]; push_cast; linarith
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hLL₀ : L₀ ≤ L := by
    have : (L₀ : ℝ) ≤ L := (le_max_right _ _).trans (hmd.trans hLlow)
    exact_mod_cast this
  set B : ℕ := ⌊m * T / L⌋₊ + 1 with hB_def
  set y : ℝ := ε * Real.sqrt m / 3 with hy_def
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hy : 0 < y := by positivity
  have hy2 : y ^ 2 = ε ^ 2 * m / 9 := by
    rw [hy_def, div_pow, mul_pow, Real.sq_sqrt hm.le]; ring
  -- inclusion into a finite union of block events
  have hsub : {x | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |canonX n s x - canonX n t x|} ⊆
      ⋃ b ∈ Finset.range (B + 1), {x | y ≤ bmax (fun j => Sfun j x) L b} := by
    rintro x ⟨s, hs, t, ht, hst, hεx⟩
    have hs' : (s : ℝ) ≤ T := by exact_mod_cast hs
    have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
    have hs0 : (0 : ℝ) ≤ s := s.2
    have ht0 : (0 : ℝ) ≤ t := t.2
    set i := ⌊m * s⌋₊ with hi
    set j := ⌊m * t⌋₊ with hj
    have hcx : canonX n s x - canonX n t x = (Real.sqrt m)⁻¹ * (Sfun i x - Sfun j x) := by
      simp only [canonX, Sfun]; ring
    rw [hcx, abs_mul, abs_inv, abs_of_pos hsm, inv_mul_eq_div, le_div_iff₀ hsm] at hεx
    have hi1 : (i : ℝ) ≤ m * s := Nat.floor_le (by positivity)
    have hi2 : m * s < i + 1 := Nat.lt_floor_add_one _
    have hj1 : (j : ℝ) ≤ m * t := Nat.floor_le (by positivity)
    have hj2 : m * t < j + 1 := Nat.lt_floor_add_one _
    have hst' := abs_le.1 hst
    have hceil : m * d ≤ (⌈m * d⌉₊ : ℝ) := Nat.le_ceil _
    have hij : i ≤ j + L := by
      have : (i : ℝ) < j + L := by
        rw [hL_def]; push_cast; nlinarith
      exact_mod_cast this.le
    have hji : j ≤ i + L := by
      have : (j : ℝ) < i + L := by
        rw [hL_def]; push_cast; nlinarith
      exact_mod_cast this.le
    obtain ⟨b, hb, hbS⟩ := block_le' (fun k => Sfun k x) L hLpos i j hij hji
    have hbB : b ≤ B := by
      have hmin : ((min i j : ℕ) : ℝ) ≤ m * T := by
        have : ((min i j : ℕ) : ℝ) ≤ i := by exact_mod_cast min_le_left i j
        have := mul_le_mul_of_nonneg_left hs' hm.le
        linarith
      have : min i j / L ≤ ⌊m * T / L⌋₊ := by
        apply Nat.le_floor
        refine (Nat.cast_div_le).trans ?_
        exact div_le_div_of_nonneg_right hmin hLr.le
      exact hb.trans (Nat.add_le_add_right this 1)
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨b, Nat.lt_succ_of_le hbB, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [hy_def]
    linarith
  calc μ {x | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |canonX n s x - canonX n t x|}
      ≤ μ (⋃ b ∈ Finset.range (B + 1), {x | y ≤ bmax (fun j => Sfun j x) L b}) :=
        measure_mono hsub
    _ ≤ ∑ b ∈ Finset.range (B + 1), μ {x | y ≤ bmax (fun j => Sfun j x) L b} :=
        measure_biUnion_finset_le _ _
    _ = ∑ b ∈ Finset.range (B + 1), μ {x | y ≤ Mx L x} :=
        Finset.sum_congr rfl fun b _ => measure_bmax μ h.1 L b y
    _ = ENNReal.ofReal ((B + 1 : ℕ) * μ.real {x | y ≤ Mx L x}) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ofReal_measureReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        set P := μ.real {x | y ≤ Mx L x}
        have hP0 : 0 ≤ P := measureReal_nonneg
        have hcy : c * L ≤ y ^ 2 := by
          rw [hy2]
          calc c * L ≤ c * (2 * (m * d)) := mul_le_mul_of_nonneg_left hLup hc.le
            _ = 2 * m * (c * d) := by ring
            _ ≤ 2 * m * (ε ^ 2 / 18) := mul_le_mul_of_nonneg_left hcd (by positivity)
            _ = ε ^ 2 * m / 9 := by ring
        have hyP := htail L hLL₀ hLpos y hy hcy
        rw [hy2] at hyP
        have hB1 : ((B + 1 : ℕ) : ℝ) * L ≤ m * T + 2 * L := by
          have := Nat.floor_le (show 0 ≤ m * T / L by positivity)
          rw [hB_def]; push_cast
          have h2 : (⌊m * T / L⌋₊ : ℝ) * L ≤ m * T := by
            rwa [le_div_iff₀ hLr] at this
          nlinarith
        have hBpos : (0 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by positivity
        have key : ((B + 1 : ℕ) : ℝ) * P * (ε ^ 2 * m) ≤ 9 * ρ * (m * ((T : ℝ) + 4)) := by
          calc ((B + 1 : ℕ) : ℝ) * P * (ε ^ 2 * m)
              = 9 * (((B + 1 : ℕ) : ℝ) * (ε ^ 2 * m / 9 * P)) := by ring
            _ ≤ 9 * (((B + 1 : ℕ) : ℝ) * (ρ * L)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyP hBpos) (by norm_num)
            _ = 9 * ρ * (((B + 1 : ℕ) : ℝ) * L) := by ring
            _ ≤ 9 * ρ * (m * T + 2 * L) := mul_le_mul_of_nonneg_left hB1 (by positivity)
            _ ≤ 9 * ρ * (m * ((T : ℝ) + 4)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have : m * d ≤ m := by
                  have := mul_le_mul_of_nonneg_left hd1 hm.le
                  linarith
                linarith
        have h9 : 9 * ρ * (m * ((T : ℝ) + 4)) = η * (ε ^ 2 * m) := by
          rw [hρ_def]; field_simp
        rw [h9] at key
        exact le_of_mul_le_mul_right key (by positivity)
