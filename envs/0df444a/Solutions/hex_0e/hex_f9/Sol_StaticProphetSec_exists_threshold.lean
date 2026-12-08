-- Prove2me | solution 1 for StaticProphetSec.exists_threshold
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T22:45:54.66376+00:00
-- url     : https://prove2.me/submissions/2aaa10f9-c0cc-4839-bdda-1ebae15ad232

import Mathlib
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma
import Definitions.hex_03.hex_69.Def_StaticProphetSec_expUtil
import Definitions.hex_7b.hex_a6.Def_StaticProphetSec_UT
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_47.hex_84.Def_StaticProphetSec_tieParam
import Theorems.hex_c3.hex_e7.Thm_StaticProphetSec_demand_depends_on_parameters

open MeasureTheory StaticProphetSec CommitteeVoting.SingleVoter Filter Topology
open scoped Nat

private lemma gamma_pos (k : ℕ) (hk : 1 ≤ k) : 0 < gamma k := by
  unfold gamma
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsum : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg hk_nn (k + 1)
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have h0k : (0 : ℕ) ≠ k := by omega
  have hpair : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : (1 : ℝ) + (k : ℝ) ^ k / (k ! : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun i => (k : ℝ) ^ i / (i ! : ℝ)) (fun i _ _ => by positivity)
    rw [Finset.sum_pair h0k] at hsub
    simpa using hsub
  have hlt : (k : ℝ) ^ k / (k ! : ℝ) < Real.exp (k : ℝ) := by linarith
  have hprod : Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k ! : ℝ) < 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_div, div_lt_one (by positivity)]
    have hkf_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
    have := (div_lt_iff₀ hkf_pos).mp hlt
    linarith
  linarith

private lemma gamma_lt_one (k : ℕ) (hk : 1 ≤ k) : gamma k < 1 := by
  unfold gamma
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k ! : ℝ) := by positivity
  linarith

private lemma pbPMF_nonneg {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1) (ℓ : ℕ) :
    0 ≤ pbPMF q S ℓ := by
  unfold pbPMF pbWeight
  apply Finset.sum_nonneg
  intro A hA
  have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i hi => (hq i (hsub hi)).1
  · exact Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hq i (Finset.mem_sdiff.mp hi).1).2

private lemma pbPMF_eq_zero_of_card_lt {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    {ℓ : ℕ} (h : S.card < ℓ) : pbPMF q S ℓ = 0 := by
  unfold pbPMF
  rw [Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

private lemma pbPMF_insert {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    {i₀ : ι} (hi₀ : i₀ ∉ S) :
    pbPMF q (insert i₀ S) 0 = (1 - q i₀) * pbPMF q S 0 ∧
    ∀ ℓ : ℕ, pbPMF q (insert i₀ S) (ℓ + 1) =
      (1 - q i₀) * pbPMF q S (ℓ + 1) + q i₀ * pbPMF q S ℓ := by
  constructor
  · unfold pbPMF pbWeight
    simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul,
      Finset.sdiff_empty, Finset.prod_insert hi₀]
  · intro ℓ
    unfold pbPMF
    rw [Finset.powersetCard_succ_insert hi₀, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
          have hiA : i₀ ∉ A := fun h => hi₀ (hsub h)
          have hsdiff : insert i₀ S \ A = insert i₀ (S \ A) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxS, hxA⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxS, hxA⟩
            · rintro (rfl | ⟨hxS, hxA⟩)
              · exact ⟨Or.inl rfl, hiA⟩
              · exact ⟨Or.inr hxS, hxA⟩
          unfold pbWeight
          rw [hsdiff, Finset.prod_insert (by simp [hi₀])]
          ring
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
          have hiA : i₀ ∉ A := fun h => hi₀ (hsub h)
          have hsdiff : insert i₀ S \ insert i₀ A = S \ A := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxS, hxA⟩
              · exact absurd (Or.inl rfl) hxA
              · exact ⟨hxS, fun h => hxA (Or.inr h)⟩
            · rintro ⟨hxS, hxA⟩
              exact ⟨Or.inr hxS, by rintro (rfl | h); exact hi₀ hxS; exact hxA h⟩
          unfold pbWeight
          rw [Finset.prod_insert hiA, hsdiff]
          ring
      · intro A hA B hB hAB
        have hiA : i₀ ∉ A := fun h => hi₀ ((Finset.mem_powersetCard.mp hA).1 h)
        have hiB : i₀ ∉ B := fun h => hi₀ ((Finset.mem_powersetCard.mp hB).1 h)
        have := congrArg (fun T => T.erase i₀) hAB
        simpa [Finset.erase_insert hiA, Finset.erase_insert hiB] using this
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA1).1
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact hi₀ (hsub (Finset.mem_insert_self i₀ B))

private lemma pbPMF_congr_on {ι : Type*} [DecidableEq ι] {q₁ q₂ : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, q₁ i = q₂ i) (ℓ : ℕ) : pbPMF q₁ S ℓ = pbPMF q₂ S ℓ := by
  unfold pbPMF pbWeight
  refine Finset.sum_congr rfl fun A hA => ?_
  have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  congr 1
  · exact Finset.prod_congr rfl fun i hi => h i (hsub hi)
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_sdiff.mp hi).1]

private lemma pbE_update_sub {m : ℕ} (f : ℕ → ℝ) (q : Fin m → ℝ) (i₀ : Fin m) (c : ℝ) :
    pbE f (Function.update q i₀ c) - pbE f q =
      (c - q i₀) * ∑ ℓ ∈ Finset.range m,
        (f (ℓ + 1) - f ℓ) * pbPMF q (Finset.univ.erase i₀) ℓ := by
  let S : Finset (Fin m) := Finset.univ.erase i₀
  have hi₀ : i₀ ∉ S := Finset.notMem_erase i₀ Finset.univ
  have huniv : insert i₀ S = Finset.univ := Finset.insert_erase (Finset.mem_univ i₀)
  have hScard : S.card < m := by
    have : S.card = m - 1 := by simp [S]
    have hm : 0 < m := Fin.pos i₀
    omega
  have hdecomp : ∀ (u : Fin m → ℝ),
      pbE f u = (∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ) +
        u i₀ * ∑ ℓ ∈ Finset.range m, (f (ℓ + 1) - f ℓ) * pbPMF u S ℓ := by
    intro u
    unfold pbE
    rw [Finset.sum_range_succ']
    have h0 := (pbPMF_insert u S hi₀).1
    have hsucc := (pbPMF_insert u S hi₀).2
    rw [huniv] at h0 hsucc
    rw [h0]
    have hsum1 : ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u Finset.univ (ℓ + 1) =
        (1 - u i₀) * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1)) +
        u i₀ * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ) := by
      simp_rw [hsucc, mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hsum1]
    have hshift : f 0 * ((1 - u i₀) * pbPMF u S 0) +
        (1 - u i₀) * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1) =
        (1 - u i₀) * ∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ := by
      have hr : ∑ ℓ ∈ Finset.range (m + 1), f ℓ * pbPMF u S ℓ =
          ∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ := by
        rw [Finset.sum_range_succ, pbPMF_eq_zero_of_card_lt u S hScard, mul_zero, add_zero]
      rw [← hr, Finset.sum_range_succ']
      ring
    calc
      (1 - u i₀) * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1)) +
          u i₀ * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ) +
          f 0 * ((1 - u i₀) * pbPMF u S 0)
        = (f 0 * ((1 - u i₀) * pbPMF u S 0) +
            (1 - u i₀) * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1)) +
          u i₀ * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ := by ring
      _ = (1 - u i₀) * (∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ) +
          u i₀ * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ := by rw [hshift]
      _ = (∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ) +
          u i₀ * ∑ ℓ ∈ Finset.range m, (f (ℓ + 1) - f ℓ) * pbPMF u S ℓ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        ring
  rw [hdecomp (Function.update q i₀ c), hdecomp q]
  have hcongr : ∀ ℓ, pbPMF (Function.update q i₀ c) S ℓ = pbPMF q S ℓ := fun ℓ =>
    pbPMF_congr_on S (fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) c q) ℓ
  simp_rw [hcongr, Function.update_self]
  ring

private lemma pbE_mono_of_le {m : ℕ} (f : ℕ → ℝ) (hf : ∀ ℓ, f ℓ ≤ f (ℓ + 1))
    {q₁ q₂ : Fin m → ℝ} (hq₁ : ∀ i, 0 ≤ q₁ i ∧ q₁ i ≤ 1) (hq₂ : ∀ i, 0 ≤ q₂ i ∧ q₂ i ≤ 1)
    (hle : ∀ i, q₁ i ≤ q₂ i) :
    pbE f q₁ ≤ pbE f q₂ := by
  have hind : ∀ s : Finset (Fin m),
      pbE f q₁ ≤ pbE f (fun i => if i ∈ s then q₂ i else q₁ i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have hu_eq : (fun i => if i ∈ insert a s then q₂ i else q₁ i) =
          Function.update (fun i => if i ∈ s then q₂ i else q₁ i) a (q₂ a) := by
        ext i
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia]
      let u : Fin m → ℝ := fun i => if i ∈ s then q₂ i else q₁ i
      have hdiff := pbE_update_sub f u a (q₂ a)
      have hu_le : u a ≤ q₂ a := by simp [u, ha, hle a]
      have hu_mem : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i => by
        dsimp only [u]; split_ifs; exact hq₂ i; exact hq₁ i
      have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range m,
          (f (ℓ + 1) - f ℓ) * pbPMF u (Finset.univ.erase a) ℓ := by
        apply Finset.sum_nonneg
        intro ℓ _
        exact mul_nonneg (sub_nonneg.mpr (hf ℓ))
          (pbPMF_nonneg u _ (fun i _ => hu_mem i) ℓ)
      have hstep : pbE f u ≤ pbE f (Function.update u a (q₂ a)) := by
        have hnn : 0 ≤ (q₂ a - u a) * ∑ ℓ ∈ Finset.range m,
            (f (ℓ + 1) - f ℓ) * pbPMF u (Finset.univ.erase a) ℓ :=
          mul_nonneg (sub_nonneg.mpr hu_le) hsum_nn
        linarith
      rw [hu_eq]
      exact ih.trans hstep
  simpa using hind Finset.univ

private lemma continuous_pbE {n : ℕ} (f : ℕ → ℝ) :
    Continuous (fun q : Fin n → ℝ => pbE f q) := by
  unfold pbE pbPMF pbWeight
  refine continuous_finsetSum _ fun ℓ _ => Continuous.mul continuous_const ?_
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun i _ => continuous_apply i
  · exact continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)

private lemma pbE_const_zero {n : ℕ} (f : ℕ → ℝ) :
    pbE f (fun _ : Fin n => (0 : ℝ)) = f 0 := by
  unfold pbE
  rw [Finset.sum_eq_single 0]
  · unfold pbPMF pbWeight
    simp
  · intro ℓ _ hℓ0
    have hzero : pbPMF (fun _ : Fin n => (0 : ℝ)) Finset.univ ℓ = 0 := by
      unfold pbPMF pbWeight
      apply Finset.sum_eq_zero
      intro A hA
      have hne : A.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hA).2]; omega)
      rcases hne with ⟨i, hi⟩
      rw [Finset.prod_eq_zero hi rfl, zero_mul]
    rw [hzero, mul_zero]
  · simp

private lemma pbE_const_one {n : ℕ} (f : ℕ → ℝ) :
    pbE f (fun _ : Fin n => (1 : ℝ)) = f n := by
  unfold pbE
  rw [Finset.sum_eq_single n]
  · unfold pbPMF pbWeight
    have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      ext A
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_card A (by simpa using h), fun h => by subst h; simp⟩
    rw [hpow]
    simp
  · intro ℓ hℓ hℓn
    have hℓlt : ℓ < n := by
      have := Finset.mem_range.mp hℓ
      omega
    have hzero : pbPMF (fun _ : Fin n => (1 : ℝ)) Finset.univ ℓ = 0 := by
      unfold pbPMF pbWeight
      apply Finset.sum_eq_zero
      intro A hA
      have hcard : A.card = ℓ := (Finset.mem_powersetCard.mp hA).2
      have hne : ((Finset.univ : Finset (Fin n)) \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        simp [hcard] at this
        omega
      rcases hne with ⟨i, hi⟩
      rw [Finset.prod_eq_zero hi (by norm_num), mul_zero]
    rw [hzero, mul_zero]
  · simp

private lemma tieParam_one_eq_Ici {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : ℝ) (i : Fin n) :
    tieParam μ t 1 i = (μ i).real (Set.Ici t) := by
  unfold tieParam
  rw [one_mul]
  have hunion : Set.Ioi t ∪ {t} = Set.Ici t := by
    ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_Ici]
    exact ⟨fun h => h.elim le_of_lt (fun h => h ▸ le_rfl),
      fun h => (lt_or_eq_of_le h).imp id Eq.symm⟩
  have hdisj : Disjoint (Set.Ioi t) {t} := by
    rw [Set.disjoint_singleton_right]; simp
  rw [← hunion, measureReal_union hdisj (measurableSet_singleton t)]

private lemma tieParam_zero_eq_Ioi {n : ℕ} (μ : Fin n → Measure ℝ) (t : ℝ) (i : Fin n) :
    tieParam μ t 0 i = (μ i).real (Set.Ioi t) := by
  simp [tieParam]

private lemma tieParam_mem_Icc {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    0 ≤ tieParam μ t p i ∧ tieParam μ t p i ≤ 1 := by
  constructor
  · unfold tieParam
    exact add_nonneg measureReal_nonneg (mul_nonneg hp0 measureReal_nonneg)
  · calc
      tieParam μ t p i = (μ i).real (Set.Ioi t) + p * (μ i).real {t} := rfl
      _ ≤ (μ i).real (Set.Ioi t) + 1 * (μ i).real {t} := by
        gcongr
      _ = tieParam μ t 1 i := rfl
      _ = (μ i).real (Set.Ici t) := tieParam_one_eq_Ici μ t i
      _ ≤ (μ i).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [measureReal_def]

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Iio 0) = 0) :
    ∃ t p : ℝ, 0 ≤ t ∧ 0 ≤ p ∧ p ≤ 1 ∧ expUtil k μ t p = ENNReal.ofReal (gamma k) := by
  have hγ0 : 0 < gamma k := gamma_pos k hk
  have hγ1 : gamma k < 1 := gamma_lt_one k hk
  have hUT_mono : ∀ ℓ, UT k ℓ ≤ UT k (ℓ + 1) := by
    intro ℓ
    unfold UT
    apply min_le_min le_rfl
    gcongr
    exact_mod_cast Nat.le_succ ℓ
  let g : ℝ → ℝ → ℝ := fun t p => pbE (UT k) (tieParam μ t p)
  -- At (0, 1), tieParam μ 0 1 = const 1, so g 0 1 = 1 > gamma k
  have hg01 : g 0 1 = 1 := by
    dsimp only [g]
    have hq1 : tieParam μ 0 1 = fun _ : Fin n => (1 : ℝ) := by
      ext i
      rw [tieParam_one_eq_Ici]
      have h1 : μ i (Set.Ici 0) = 1 := by
        have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge (Set.mem_Ici.mp hx2) (Set.mem_Iio.mp hx1)
        have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iio_union_Ici
        have hadd := measure_union (μ := μ i) hdisj measurableSet_Ici
        rw [hunion, measure_univ, hμ i, zero_add] at hadd
        exact hadd.symm
      simp [measureReal_def, h1]
    rw [hq1, pbE_const_one]
    unfold UT
    rw [min_eq_left]
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), one_mul]
    exact_mod_cast hkn
  -- As m → ∞, tieParam μ m 0 i = (μ i).real (Ioi m) → 0
  have hlim_inf : Tendsto (fun m : ℕ => g (m : ℝ) 0) atTop (𝓝 0) := by
    have hq_lim : Tendsto (fun m : ℕ => tieParam μ (m : ℝ) 0) atTop (𝓝 (fun _ : Fin n => (0 : ℝ))) := by
      rw [tendsto_pi_nhds]
      intro i
      simp_rw [tieParam_zero_eq_Ioi]
      have hmeas : Tendsto (fun m : ℕ => μ i (Set.Ioi (m : ℝ))) atTop
          (𝓝 (μ i (⋂ m : ℕ, Set.Ioi (m : ℝ)))) := by
        apply tendsto_measure_iInter_atTop
        · intro m; exact measurableSet_Ioi.nullMeasurableSet
        · intro a b hab x hx
          simp only [Set.mem_Ioi] at hx ⊢
          exact lt_of_le_of_lt (Nat.cast_le.mpr hab) hx
        · exact ⟨0, measure_ne_top (μ i) _⟩
      have hempty : (⋂ m : ℕ, Set.Ioi (m : ℝ)) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
          not_lt]
        exact exists_nat_ge x
      rw [hempty, measure_empty] at hmeas
      have hreal := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp hmeas
      simpa [measureReal_def, Function.comp_def] using hreal
    have hcont := (continuous_pbE (n := n) (UT k)).tendsto (fun _ => 0)
    have h0 : pbE (UT k) (fun _ : Fin n => (0 : ℝ)) = 0 := by
      rw [pbE_const_zero]
      unfold UT
      simp
    rw [h0] at hcont
    exact hcont.comp hq_lim
  obtain ⟨M, hM⟩ : ∃ M : ℕ, g (M : ℝ) 0 < gamma k := by
    have hev : ∀ᶠ m : ℕ in atTop, g (m : ℝ) 0 < gamma k :=
      hlim_inf.eventually (gt_mem_nhds hγ0)
    exact hev.exists
  -- Define S = {t ≥ 0 | gamma k ≤ g t 1} and t* = sSup S
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ gamma k ≤ g t 1}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by rw [hg01]; exact le_of_lt hγ1⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := by
    refine ⟨(M : ℝ), fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : g t 1 ≤ g (M : ℝ) 0 := by
      apply pbE_mono_of_le (UT k) hUT_mono
      · exact tieParam_mem_Icc μ t 1 zero_le_one le_rfl
      · exact tieParam_mem_Icc μ (M : ℝ) 0 le_rfl zero_le_one
      · intro i
        rw [tieParam_one_eq_Ici, tieParam_zero_eq_Ioi]
        exact measureReal_mono fun x hx => lt_of_lt_of_le hlt hx
    linarith [ht.2]
  let tStar : ℝ := sSup S
  have htStar_nn : 0 ≤ tStar := le_csSup hSbdd h0S
  -- Show g tStar 0 ≤ gamma k via right limit tStar + 1/(m+1)
  have hg_left : g tStar 0 ≤ gamma k := by
    have hq_lim : Tendsto (fun m : ℕ => tieParam μ (tStar + 1 / ((m : ℝ) + 1)) 0)
        atTop (𝓝 (tieParam μ tStar 0)) := by
      rw [tendsto_pi_nhds]
      intro i
      simp_rw [tieParam_zero_eq_Ioi]
      have hmeas : Tendsto (fun m : ℕ => μ i (Set.Ioi (tStar + 1 / ((m : ℝ) + 1)))) atTop
          (𝓝 (μ i (⋃ m : ℕ, Set.Ioi (tStar + 1 / ((m : ℝ) + 1))))) := by
        apply tendsto_measure_iUnion_atTop
        intro a b hab x hx
        simp only [Set.mem_Ioi] at hx ⊢
        have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hab 1)
        linarith
      have hunion : (⋃ m : ℕ, Set.Ioi (tStar + 1 / ((m : ℝ) + 1))) = Set.Ioi tStar := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Ioi]
        constructor
        · rintro ⟨m, hm⟩
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        · intro hx
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨m, by linarith⟩
      rw [hunion] at hmeas
      have hreal := (ENNReal.continuousAt_toReal (measure_ne_top (μ i) _)).tendsto.comp hmeas
      simpa [measureReal_def, Function.comp_def] using hreal
    have hglim : Tendsto (fun m : ℕ => g (tStar + 1 / ((m : ℝ) + 1)) 0)
        atTop (𝓝 (g tStar 0)) :=
      ((continuous_pbE (n := n) (UT k)).tendsto _).comp hq_lim
    apply le_of_tendsto hglim
    filter_upwards with m
    have hgt : tStar < tStar + 1 / ((m : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    have hnotS : tStar + 1 / ((m : ℝ) + 1) ∉ S := fun h =>
      not_lt_of_ge (le_csSup hSbdd h) hgt
    have hg1_lt : g (tStar + 1 / ((m : ℝ) + 1)) 1 < gamma k := by
      by_contra hge
      push Not at hge
      exact hnotS ⟨by linarith, hge⟩
    have hg0_le : g (tStar + 1 / ((m : ℝ) + 1)) 0 ≤ g (tStar + 1 / ((m : ℝ) + 1)) 1 := by
      apply pbE_mono_of_le (UT k) hUT_mono
      · exact tieParam_mem_Icc μ _ 0 le_rfl zero_le_one
      · exact tieParam_mem_Icc μ _ 1 zero_le_one le_rfl
      · intro i
        rw [tieParam_zero_eq_Ioi, tieParam_one_eq_Ici]
        exact measureReal_mono Set.Ioi_subset_Ici_self
    linarith
  -- Show gamma k ≤ g tStar 1 via left limit tStar - 1/(m+1)
  have hg_right : gamma k ≤ g tStar 1 := by
    have hq_lim : Tendsto (fun m : ℕ => tieParam μ (tStar - 1 / ((m : ℝ) + 1)) 1)
        atTop (𝓝 (tieParam μ tStar 1)) := by
      rw [tendsto_pi_nhds]
      intro i
      simp_rw [tieParam_one_eq_Ici]
      have hmeas : Tendsto (fun m : ℕ => μ i (Set.Ici (tStar - 1 / ((m : ℝ) + 1)))) atTop
          (𝓝 (μ i (⋂ m : ℕ, Set.Ici (tStar - 1 / ((m : ℝ) + 1))))) := by
        apply tendsto_measure_iInter_atTop
        · intro m; exact measurableSet_Ici.nullMeasurableSet
        · intro a b hab x hx
          simp only [Set.mem_Ici] at hx ⊢
          have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
          have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
            one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hab 1)
          linarith
        · exact ⟨0, measure_ne_top (μ i) _⟩
      have hinter : (⋂ m : ℕ, Set.Ici (tStar - 1 / ((m : ℝ) + 1))) = Set.Ici tStar := by
        ext x
        simp only [Set.mem_iInter, Set.mem_Ici]
        constructor
        · intro hx
          by_contra hlt
          push Not at hlt
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          linarith [hx m]
        · intro hx m
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
      rw [hinter] at hmeas
      have hreal := (ENNReal.continuousAt_toReal (measure_ne_top (μ i) _)).tendsto.comp hmeas
      simpa [measureReal_def, Function.comp_def] using hreal
    have hglim : Tendsto (fun m : ℕ => g (tStar - 1 / ((m : ℝ) + 1)) 1)
        atTop (𝓝 (g tStar 1)) :=
      ((continuous_pbE (n := n) (UT k)).tendsto _).comp hq_lim
    apply ge_of_tendsto hglim
    filter_upwards with m
    have hlt : tStar - 1 / ((m : ℝ) + 1) < tStar := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨s, hsS, hsgt⟩ := exists_lt_of_lt_csSup hSne hlt
    have hle : g s 1 ≤ g (tStar - 1 / ((m : ℝ) + 1)) 1 := by
      apply pbE_mono_of_le (UT k) hUT_mono
      · exact tieParam_mem_Icc μ s 1 zero_le_one le_rfl
      · exact tieParam_mem_Icc μ _ 1 zero_le_one le_rfl
      · intro i
        rw [tieParam_one_eq_Ici, tieParam_one_eq_Ici]
        exact measureReal_mono fun x hx => le_trans (le_of_lt hsgt) hx
    exact le_trans hsS.2 hle
  -- Apply IVT to p ↦ g tStar p on [0, 1]
  have hcont_p : Continuous (fun p : ℝ => g tStar p) := by
    refine (continuous_pbE (n := n) (UT k)).comp ?_
    rw [continuous_pi_iff]
    intro i
    unfold tieParam
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hmem : gamma k ∈ Set.Icc (g tStar 0) (g tStar 1) := ⟨hg_left, hg_right⟩
  obtain ⟨p, ⟨hp0, hp1⟩, hp_eq⟩ :=
    intermediate_value_Icc zero_le_one hcont_p.continuousOn hmem
  refine ⟨tStar, p, htStar_nn, hp0, hp1, ?_⟩
  rw [(StaticProphetSec.demand_depends_on_parameters k hk μ hμ tStar p htStar_nn hp0 hp1).1]
  exact congrArg ENNReal.ofReal hp_eq
