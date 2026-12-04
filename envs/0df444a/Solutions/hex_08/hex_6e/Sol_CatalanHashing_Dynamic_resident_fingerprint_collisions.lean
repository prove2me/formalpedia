-- Prove2me | solution 1 for CatalanHashing.Dynamic.resident_fingerprint_collisions
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T13:35:10.74115+00:00
-- url     : https://prove2.me/submissions/b48e684c-68bd-4bc7-98d3-c97bb1c27021

import Definitions.hex_40.hex_0d.Def_CatalanHashing_Dynamic_WindowRouting

open CatalanHashing.Dynamic CatalanHashing.Dynamic.WindowRouting MeasureTheory
open scoped ENNReal

namespace ResidentHashes

private theorem bin_meas (q : ℕ) : Measurable (bin q) := by unfold bin; fun_prop

private theorem bin_mass (q : ℕ) (hq : 0 < q) (n : ℕ) :
    volume {u : unitInterval | bin q u = n} ≤ ENNReal.ofReal (1 / (q : ℝ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [unitInterval.volume_apply]
  calc
    _ ≤ volume (Set.Icc ((n : ℝ)/q) ((n+1 : ℝ)/q)) := by
      apply measure_mono
      rintro _ ⟨u,hu,rfl⟩
      change ⌊(q : ℝ)*u.val⌋₊ = n at hu
      have lo := Nat.floor_le (mul_nonneg hq'.le u.2.1)
      have up := Nat.lt_floor_add_one ((q : ℝ)*u.val)
      rw [hu] at lo up
      exact ⟨(div_le_iff₀ hq').mpr (by linarith), (le_div_iff₀ hq').mpr (by linarith)⟩
    _ = _ := by rw [Real.volume_Icc]; congr 1; ring

private theorem pair_bound {w : ℕ} (N : ℕ) (hN : 1 ≤ N) (x y : Key w) (hxy : x ≠ y) :
    omegaMeasure w {ω | finger N ω x = finger N ω y} ≤ ENNReal.ofReal (1 / ((N^4 : ℕ) : ℝ)) := by
  let question : Set (unitInterval × unitInterval) := {p | bin (N^4) p.1 = bin (N^4) p.2}
  have hq : MeasurableSet question :=
    measurableSet_eq_fun ((bin_meas _).comp measurable_fst) ((bin_meas _).comp measurable_snd)
  let sample (ω : Omega w) := (ω (1,x),ω (1,y))
  have meas : Measurable sample := by dsimp [sample]; fun_prop
  have dist : (omegaMeasure w).map sample = (volume : Measure unitInterval).prod volume := by
    apply Measure.infinitePi_map_eval_prod
    exact fun eq => hxy (congrArg Prod.snd eq)
  change omegaMeasure w (sample ⁻¹' question) ≤ _
  rw [← Measure.map_apply meas hq, dist, Measure.prod_apply hq]
  calc
    _ ≤ ∫⁻ _ : unitInterval, ENNReal.ofReal (1 / ((N^4 : ℕ) : ℝ)) := by
      apply lintegral_mono
      intro v
      have fiber : Prod.mk v ⁻¹' question = {y | bin (N^4) y = bin (N^4) v} :=
        Set.ext fun _ => eq_comm
      change volume (Prod.mk v ⁻¹' question) ≤ _
      rw [fiber]
      exact bin_mass (N^4) (by positivity) (bin (N^4) v)
    _ = _ := by simp

end ResidentHashes

theorem solution {w : ℕ} (N : ℕ) (hN : 1 ≤ N) (s : Finset (Key w)) (hs : s.card ≤ N) :
    MeasurableSet (bad N s) ∧ omegaMeasure w (bad N s) ≤ ENNReal.ofReal (1 / (N : ℝ)^2) := by
  classical
  let E (x y : Key w) : Set (Omega w) :=
    if x = y then ∅ else {ω | finger N ω x = finger N ω y}
  have union_eq : bad N s = ⋃ x ∈ s, ⋃ y ∈ s, E x y := by
    ext ω
    simp only [bad, Set.mem_ofPred, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x,hx,y,hy,hne,hf⟩
      exact ⟨x,hx,y,hy,by simpa [E,hne] using hf⟩
    · rintro ⟨x,hx,y,hy,he⟩
      by_cases h : x = y
      · simp [E,h] at he
      · exact ⟨x,hx,y,hy,h,by simpa [E,h] using he⟩
  have hfm (x : Key w) : Measurable (fun ω : Omega w => finger N ω x) :=
    (ResidentHashes.bin_meas _).comp (measurable_pi_apply _)
  have hm (x y : Key w) : MeasurableSet (E x y) := by
    by_cases h : x=y <;> simp [E,h,measurableSet_eq_fun (hfm x) (hfm y)]
  rw [union_eq]
  constructor
  · exact s.measurableSet_biUnion fun x _ => s.measurableSet_biUnion fun y _ => hm x y
  let c := ENNReal.ofReal (1 / ((N^4 : ℕ) : ℝ))
  have bound (x y : Key w) : omegaMeasure w (E x y) ≤ c := by
    by_cases h : x=y
    · simp [E,h]
    · simpa [E,h,c] using ResidentHashes.pair_bound N hN x y h
  calc
    _ ≤ ∑ x ∈ s, omegaMeasure w (⋃ y ∈ s, E x y) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ s, ∑ _y ∈ s, c := by
      apply Finset.sum_le_sum
      intro x _
      exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => bound x y)
    _ ≤ (N : ℝ≥0∞) * ((N : ℝ≥0∞) * c) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by
      have pos : (0 : ℝ) < N := by exact_mod_cast hN
      dsimp [c]
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul pos.le, ← ENNReal.ofReal_mul pos.le]
      congr 1
      push_cast
      field_simp
