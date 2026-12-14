-- Prove2me | solution 1 for Kakeya.cover_setup
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:59:55.17705+00:00
-- url     : https://prove2.me/submissions/68cd7731-afac-4a2f-a04d-a3f3279715a7

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs
import Theorems.hex_74.hex_4f.Thm_Kakeya_smul_dirFi2_injective

open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



lemma mem_iUnion₂_iff {α ι : Type*} {s : Set ι} {f : ι → Set α} {x : α} :
    x ∈ ⋃ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, hx⟩

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



lemma solution (d : ℝ) {E : Set (Fin 2 → ℝ)} (t : ℕ → Set (Fin 2 → ℝ))
    (hE : ∀ θ : ℝ, ∃ a : Fin 2 → ℝ, seg θ a ⊆ E)
    (hEd : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 16)) (hcov : E ⊆ ⋃ n, t n) :
    ∃ (δs : ℕ → ℝ) (ρ : ℕ → ℝ) (u : ℕ → Set (Fin 2 → ℝ)) (box : ℕ → Set (Fin 2 → ℝ))
      (ctr : ℕ → Fin 2 → ℝ)
      (Jl : ℕ → Set ℕ) (Hs : ℕ → Set (Fin 2 → ℝ))
      (aOf : ℝ → Fin 2 → ℝ) (par : ℝ → ℝ → Fin 2 → ℝ) (lam : ℕ → ℝ → ℝ≥0∞),
      (∀ k, 0 < δs k) ∧ (∀ k, δs k = (1/2:ℝ)^k) ∧
      (∀ k, k < 4 → Hs k = ∅) ∧ (∀ n, 0 ≤ ρ n) ∧
      (∀ n, Metric.ediam (u n) = ENNReal.ofReal (ρ n)) ∧
      (∀ n, Metric.ediam (t n) = ENNReal.ofReal (ρ n)) ∧
      (E ⊆ ⋃ n, u n) ∧
      (∀ n, u n ⊆ box n) ∧ (∀ n, MeasurableSet (box n)) ∧
      (∀ n, box n = Set.Icc (ctr n - ρ n • 1) (ctr n + ρ n • 1)) ∧
      (∀ n, volume (box n) ≤ ENNReal.ofReal ((2 * ρ n) ^ 2)) ∧
      (∀ k n, n ∈ Jl k ↔ δs (k+1) < ρ n ∧ ρ n ≤ δs k) ∧
      (∀ k k', k ≠ k' → Disjoint (Jl k) (Jl k')) ∧
      (∀ θ, seg θ (aOf θ) ⊆ E) ∧
      (∀ k, MeasurableSet (Hs k)) ∧
      (∀ k k', k ≠ k' → Disjoint (Hs k) (Hs k')) ∧
      (∀ k, Hs k ⊆ ⋃ n ∈ Jl k, box n) ∧
      (∀ k θ, lam k θ
        = volume (par θ ⁻¹' (Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8))) ∧
      (∀ (θ : ℝ) (x : ℝ), par θ x = aOf θ + x • dirFi2 θ) ∧
      (∀ θ, (3/4 : ℝ≥0∞) ≤ ∑' k, lam k θ) := by
  classical
  set u : ℕ → Set (Fin 2 → ℝ) := fun n => closure (t n) with hu
  have humeas : ∀ n, MeasurableSet (u n) := fun n => isClosed_closure.measurableSet
  have hucov : E ⊆ ⋃ n, u n := hcov.trans (iUnion_mono fun n => subset_closure)
  have hued : ∀ n, Metric.ediam (u n) ≤ ENNReal.ofReal (1 / 16) := fun n => by
    rw [hu, Metric.ediam_closure]; exact hEd n
  have hρtop : ∀ n, Metric.ediam (u n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hued n)
  set ρ : ℕ → ℝ := fun n => (Metric.ediam (u n)).toReal with hρ
  have hρnn : ∀ n, 0 ≤ ρ n := fun n => ENNReal.toReal_nonneg
  have hρeq : ∀ n, Metric.ediam (u n) = ENNReal.ofReal (ρ n) := fun n =>
    (ENNReal.ofReal_toReal (hρtop n)).symm
  set δs : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hδs
  have hδspos : ∀ k, 0 < δs k := fun k => by rw [hδs]; positivity
  have hδsanti : ∀ {i j : ℕ}, i ≤ j → δs j ≤ δs i := by
    intro i j hij; rw [hδs]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  set ctr : ℕ → Fin 2 → ℝ :=
    fun n => if h : (u n).Nonempty then Classical.choose h else 0 with hctr
  have hctrmem : ∀ n (h : (u n).Nonempty), ctr n ∈ u n := by
    intro n h; rw [hctr]; simp only [dif_pos h]; exact Classical.choose_spec h
  set box : ℕ → Set (Fin 2 → ℝ) := fun n => Set.Icc (ctr n - ρ n • 1) (ctr n + ρ n • 1) with hbox
  have hboxmeas : ∀ n, MeasurableSet (box n) := fun n => measurableSet_Icc
  have husub : ∀ n, u n ⊆ box n := by
    intro n x hx
    have hed : edist x (ctr n) ≤ Metric.ediam (u n) :=
      Metric.edist_le_ediam_of_mem hx (hctrmem n ⟨x, hx⟩)
    have hdist : dist x (ctr n) ≤ ρ n := by
      have h1 : (edist x (ctr n)).toReal ≤ (Metric.ediam (u n)).toReal :=
        ENNReal.toReal_mono (hρtop n) hed
      rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h1
      simpa [hρ] using h1
    rw [hbox, Set.mem_Icc]
    constructor <;> intro i <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    · have h2 : |x i - ctr n i| ≤ dist x (ctr n) := by
        have h3 : |(x - ctr n) i| ≤ ‖x - ctr n‖ := by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - ctr n) i
        simpa [dist_eq_norm, Pi.sub_apply] using h3
      linarith [abs_le.mp h2]
    · have h2 : |x i - ctr n i| ≤ dist x (ctr n) := by
        have h3 : |(x - ctr n) i| ≤ ‖x - ctr n‖ := by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - ctr n) i
        simpa [dist_eq_norm, Pi.sub_apply] using h3
      linarith [abs_le.mp h2]
  have hboxvol : ∀ n, volume (box n) ≤ ENNReal.ofReal ((2 * ρ n) ^ 2) := by
    intro n
    rw [hbox, Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [show ctr n 0 + ρ n - (ctr n 0 - ρ n) = 2 * ρ n by ring,
      show ctr n 1 + ρ n - (ctr n 1 - ρ n) = 2 * ρ n by ring]
    rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * ρ n)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  set Jl : ℕ → Set ℕ := fun k => {n | ρ n ≤ δs k} \ {n | ρ n ≤ δs (k+1)} with hJl
  have hmemJ : ∀ k n, n ∈ Jl k ↔ δs (k+1) < ρ n ∧ ρ n ≤ δs k := by
    intro k n
    rw [hJl, Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_setOf_eq, not_le]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hJdisj : ∀ k k' : ℕ, k ≠ k' → Disjoint (Jl k) (Jl k') := by
    intro k k' hkk'
    rw [Set.disjoint_left]
    intro n hn hn'
    rw [hmemJ] at hn hn'
    rcases lt_or_gt_of_ne hkk' with h | h
    · have h3 : δs k' ≤ δs (k+1) := hδsanti (by omega)
      linarith [hn.1, hn'.2, h3]
    · have h3 : δs k ≤ δs (k'+1) := hδsanti (by omega)
      linarith [hn'.1, hn.2, h3]
  set Gs : ℕ → Set (Fin 2 → ℝ) := fun k => ⋃ n : ℕ, (if n ∈ Jl k then u n else ∅) with hGs
  have hmemG : ∀ k x, x ∈ Gs k ↔ ∃ n, n ∈ Jl k ∧ x ∈ u n := by
    intro k x
    apply Iff.intro
    · intro h
      simp only [hGs, Set.mem_iUnion] at h
      obtain ⟨n, hn⟩ := h
      by_cases hk : n ∈ Jl k
      · exact ⟨n, hk, by simpa [hk] using hn⟩
      · simp [hk] at hn
    · rintro ⟨n, hn, hx⟩
      simp only [hGs, Set.mem_iUnion]
      exact ⟨n, by simp [hn, hx]⟩
  have hGsmeas : ∀ k, MeasurableSet (Gs k) := by
    intro k
    simp only [hGs]
    exact MeasurableSet.iUnion fun n => by
      by_cases h : n ∈ Jl k
      · simpa [h] using humeas n
      · simp [h]
  set Hs : ℕ → Set (Fin 2 → ℝ) := fun k => Gs k \ ⋃ k' : ℕ, (if k' < k then Gs k' else ∅) with hHs
  have hmemH : ∀ k x, x ∈ Hs k ↔ x ∈ Gs k ∧ ∀ k', k' < k → x ∉ Gs k' := by
    intro k x
    apply Iff.intro
    · intro h
      simp only [hHs, Set.mem_sdiff, Set.mem_iUnion] at h
      exact ⟨h.1, fun k' hk' hmem => h.2 ⟨k', by simp [hk', hmem]⟩⟩
    · intro h
      simp only [hHs, Set.mem_sdiff, Set.mem_iUnion]
      refine ⟨h.1, ?_⟩
      rintro ⟨k', hk'⟩
      by_cases hlt : k' < k
      · exact h.2 k' hlt (by simpa [hlt] using hk')
      · simp [hlt] at hk'
  have hHsmeas : ∀ k, MeasurableSet (Hs k) := by
    intro k
    simp only [hHs, Set.mem_sdiff]
    refine (hGsmeas k).diff ?_
    exact MeasurableSet.iUnion fun k' => by
      by_cases h : k' < k
      · simpa [h] using hGsmeas k'
      · simp [h]
  have hHsdisj : ∀ k k' : ℕ, k ≠ k' → Disjoint (Hs k) (Hs k') := by
    intro k k' hkk'
    wlog h : k < k' generalizing k k' with H
    · exact Disjoint.symm (H k' k (Ne.symm hkk') (by omega))
    rw [Set.disjoint_left]
    intro x hx hx'
    exact ((hmemH k' x).mp hx').2 k h ((hmemH k x).mp hx).1
  have hHsunion : ⋃ k, Hs k = ⋃ k, Gs k := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      simp only [Set.mem_iUnion]
      exact ⟨k, ((hmemH k x).mp hk).1⟩
    · rintro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      have hex : ∃ k, x ∈ Gs k := ⟨k, hk⟩
      simp only [Set.mem_iUnion]
      refine ⟨Nat.find hex, (hmemH _ x).mpr ⟨Nat.find_spec hex, ?_⟩⟩
      intro k' hk' hmem
      exact (Nat.find_min hex hk') hmem
  have hρle : ∀ n, ρ n ≤ 1 / 16 := by
    intro n
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hued n)
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/16)] at h1
    simpa [hρ] using h1
  have hGu : ⋃ k, Gs k = ⋃ n : ℕ, (if 0 < ρ n then u n else ∅) := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n, hnJ, hnu⟩ := (hmemG k x).mp hk
      simp only [Set.mem_iUnion]
      refine ⟨n, ?_⟩
      have h1 := (hmemJ k n).mp hnJ
      simp [lt_trans (hδspos (k+1)) h1.1, hnu]
    · rintro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨n, hn⟩ := hx
      by_cases h : 0 < ρ n
      · simp only [h, if_true] at hn
        have hex : ∃ k, δs k < ρ n := exists_pow_lt_of_lt_one h (by norm_num)
        have hKpos : 0 < Nat.find hex := by
          rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
          · exfalso
            have hspec := Nat.find_spec hex
            rw [h0] at hspec
            simp only [hδs] at hspec
            norm_num at hspec
            linarith [hρle n]
          · exact h0
        have hmem : n ∈ Jl (Nat.find hex - 1) := by
          rw [hmemJ]
          refine ⟨?_, ?_⟩
          · rw [Nat.sub_add_cancel hKpos]; exact Nat.find_spec hex
          · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
            simp only [hδs] at this ⊢
            push_neg at this
            exact this
        simp only [Set.mem_iUnion]
        exact ⟨Nat.find hex - 1, (hmemG _ x).mpr ⟨_, hmem, hn⟩⟩
      · simp [h] at hn
  set aOf : ℝ → Fin 2 → ℝ := fun θ => Classical.choose (hE θ) with haOf
  have hseg : ∀ θ, seg θ (aOf θ) ⊆ E := fun θ => Classical.choose_spec (hE θ)
  set par : ℝ → ℝ → Fin 2 → ℝ := fun θ x => aOf θ + x • dirFi2 θ with hpar
  have hparinj : ∀ θ, Function.Injective (par θ) := by
    intro θ x y hxy
    exact smul_dirFi2_injective θ (add_left_cancel hxy)
  set lam : ℕ → ℝ → ℝ≥0∞ :=
    fun k θ => volume (par θ ⁻¹' (Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8)) with hlamdef
  have hδsdef : ∀ k, δs k = (1/2:ℝ)^k := fun k => rfl
  have hJempty : ∀ k, k < 4 → Jl k = ∅ := by
    intro k hk
    refine Set.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
    have h1 := (hmemJ k n).mp hn
    have h2 : δs 4 ≤ δs (k+1) := hδsanti (by omega)
    have h3 : δs 4 = 1/16 := by rw [hδsdef]; norm_num
    have h4 := hρle n
    rw [h3] at h2
    linarith [h1.1, h2, h4]
  have hHsempty : ∀ k, k < 4 → Hs k = ∅ := by
    intro k hk
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have h1 := (hmemH k x).mp hx
    obtain ⟨n, hnJ, _⟩ := (hmemG k x).mp h1.1
    rw [hJempty k hk] at hnJ
    exact hnJ
  have hHsbox : ∀ k, Hs k ⊆ ⋃ n ∈ Jl k, box n := by
    intro k x hx
    have h1 := (hmemH k x).mp hx
    obtain ⟨n, hnJ, hnu⟩ := (hmemG k x).mp h1.1
    rw [mem_iUnion₂_iff]
    exact ⟨n, hnJ, husub n hnu⟩
  refine ⟨δs, ρ, u, box, ctr, Jl, Hs, aOf, par, lam, hδspos, hδsdef, hHsempty, hρnn, hρeq, ?_, hucov,
    husub, hboxmeas, (fun n => rfl), hboxvol, hmemJ, hJdisj, hseg, hHsmeas, hHsdisj, hHsbox,
    (fun k θ => rfl), (fun θ x => rfl), ?_⟩
  · intro n
    have h1 : Metric.ediam (u n) = Metric.ediam (t n) := by
      rw [hu]; exact Metric.ediam_closure (t n)
    rw [← h1, hρeq n]
  intro θ
  have hcont : Continuous (par θ) := by rw [hpar]; fun_prop
  have hmeas : ∀ k, MeasurableSet (par θ ⁻¹' (Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8)) := fun k =>
    (hHsmeas k).preimage hcont.measurable |>.inter measurableSet_Icc
  have hsub : Set.Icc (-(3/8:ℝ)) (3/8) ⊆
      (par θ ⁻¹' (⋃ k, Hs k)) ∪ (par θ ⁻¹' (⋃ n : ℕ, (if ρ n = 0 then u n else ∅))) := by
    intro x hx
    have hx1 : x ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
      rw [Set.mem_Icc] at hx ⊢
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmem : par θ x ∈ ⋃ n, u n := hucov (hseg θ ⟨x, hx1, rfl⟩)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    by_cases hp : ρ n = 0
    · refine Or.inr ?_
      simp only [Set.mem_preimage, Set.mem_iUnion]
      exact ⟨n, by simp [hp, hn]⟩
    · have hpos : 0 < ρ n := lt_of_le_of_ne (hρnn n) (Ne.symm hp)
      have h1 : par θ x ∈ ⋃ n : ℕ, (if 0 < ρ n then u n else ∅) := by
        simp only [Set.mem_iUnion]
        exact ⟨n, by simp [hpos, hn]⟩
      rw [← hGu, ← hHsunion] at h1
      exact Or.inl h1
  have hnull : volume (par θ ⁻¹' (⋃ n : ℕ, (if ρ n = 0 then u n else ∅))
      ∩ Set.Icc (-(3/8:ℝ)) (3/8)) = 0 := by
    have hset : par θ ⁻¹' (⋃ n : ℕ, (if ρ n = 0 then u n else ∅)) ∩ Set.Icc (-(3/8:ℝ)) (3/8)
        = ⋃ n : ℕ, (if ρ n = 0 then (par θ ⁻¹' (u n) ∩ Set.Icc (-(3/8:ℝ)) (3/8)) else ∅) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨n, hn⟩, hA⟩
        by_cases h : ρ n = 0
        · refine ⟨n, ?_⟩
          rw [if_pos h]
          exact ⟨by simpa [h] using hn, hA⟩
        · rw [if_neg h] at hn
          exact hn.elim
      · rintro ⟨n, hn⟩
        by_cases h : ρ n = 0
        · rw [if_pos h] at hn
          exact ⟨⟨n, by rw [if_pos h]; exact hn.1⟩, hn.2⟩
        · rw [if_neg h] at hn
          exact hn.elim
    rw [hset, measure_iUnion_null_iff]
    intro n
    by_cases h : ρ n = 0
    · rw [if_pos h]
      have hsub' : Set.Subsingleton (u n) := by
        rw [← Metric.ediam_eq_zero_iff, hρeq n, h, ENNReal.ofReal_zero]
      exact Set.Subsingleton.measure_zero
        (Set.Subsingleton.anti (hsub'.preimage (hparinj θ)) Set.inter_subset_left) volume
    · rw [if_neg h]
      simp
  have h34 : volume (Set.Icc (-(3/8:ℝ)) (3/8)) = (3/4 : ℝ≥0∞) := by
    rw [Real.volume_Icc, show (3:ℝ)/8 - -(3/8) = 3/4 by norm_num,
      show (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4) by
        rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]]
  calc (3/4 : ℝ≥0∞) = volume (Set.Icc (-(3/8:ℝ)) (3/8)) := h34.symm
    _ ≤ volume ((par θ ⁻¹' (⋃ k, Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8))
          ∪ (par θ ⁻¹' (⋃ n : ℕ, (if ρ n = 0 then u n else ∅))
              ∩ Set.Icc (-(3/8:ℝ)) (3/8))) :=
        measure_mono fun x hx => by
          rcases hsub hx with h | h
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr ⟨h, hx⟩
    _ ≤ volume (par θ ⁻¹' (⋃ k, Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8))
          + volume (par θ ⁻¹' (⋃ n : ℕ, (if ρ n = 0 then u n else ∅))
              ∩ Set.Icc (-(3/8:ℝ)) (3/8)) := measure_union_le _ _
    _ = ∑' k, lam k θ := by
        rw [hnull, add_zero]
        have h2 : par θ ⁻¹' (⋃ k, Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8)
            = ⋃ k, (par θ ⁻¹' (Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8)) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
          constructor
          · rintro ⟨⟨k, hk⟩, hA⟩; exact ⟨k, hk, hA⟩
          · rintro ⟨k, hk, hA⟩; exact ⟨⟨k, hk⟩, hA⟩
        have h3 : volume (⋃ k, (par θ ⁻¹' (Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8)))
            = ∑' k, volume (par θ ⁻¹' (Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8)) :=
          measure_iUnion
            (fun i j hij => by
              show Disjoint (par θ ⁻¹' (Hs i) ∩ Set.Icc (-(3/8:ℝ)) (3/8))
                (par θ ⁻¹' (Hs j) ∩ Set.Icc (-(3/8:ℝ)) (3/8))
              rw [Set.disjoint_left]
              intro y hy hy'
              exact (Set.disjoint_left.mp (hHsdisj i j hij)) hy.1 hy'.1)
            (fun i => hmeas i)
        rw [h2, h3]
