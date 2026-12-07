-- Prove2me | solution 1 for StaticProphetSec.bernoulli_bound
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T22:44:03.790647+00:00
-- url     : https://prove2.me/submissions/3d818ea6-e609-4cbf-ab0e-a04289c46ebd

import Mathlib
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma
import Definitions.hex_7b.hex_a6.Def_StaticProphetSec_UT
import Definitions.hex_43.hex_82.Def_StaticProphetSec_AR
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Theorems.hex_3b.hex_2c.Thm_StaticProphetSec_lemma_2
import Theorems.hex_48.hex_00.Thm_StaticProphetSec_lemma_3
import Theorems.hex_56.hex_34.Thm_StaticProphetSec_poisson_limit
import Theorems.hex_a5.hex_47.Thm_StaticProphetSec_lemma_7

open StaticProphetSec CommitteeVoting.SingleVoter Filter Topology
open scoped NNReal Nat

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
  have hexp_pos : (0 : ℝ) < Real.exp (k : ℝ) := Real.exp_pos _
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

private lemma pbE_anti_of_le {m : ℕ} (f : ℕ → ℝ) (hf : ∀ ℓ, f (ℓ + 1) ≤ f ℓ)
    {q₁ q₂ : Fin m → ℝ} (hq₁ : ∀ i, 0 ≤ q₁ i ∧ q₁ i ≤ 1) (hq₂ : ∀ i, 0 ≤ q₂ i ∧ q₂ i ≤ 1)
    (hle : ∀ i, q₁ i ≤ q₂ i) :
    pbE f q₂ ≤ pbE f q₁ := by
  have hind : ∀ s : Finset (Fin m),
      pbE f (fun i => if i ∈ s then q₂ i else q₁ i) ≤ pbE f q₁ := by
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
      have hsum_np : ∑ ℓ ∈ Finset.range m,
          (f (ℓ + 1) - f ℓ) * pbPMF u (Finset.univ.erase a) ℓ ≤ 0 := by
        apply Finset.sum_nonpos
        intro ℓ _
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf ℓ))
          (pbPMF_nonneg u _ (fun i _ => hu_mem i) ℓ)
      have hstep : pbE f (Function.update u a (q₂ a)) ≤ pbE f u := by
        have hnp : (q₂ a - u a) * ∑ ℓ ∈ Finset.range m,
            (f (ℓ + 1) - f ℓ) * pbPMF u (Finset.univ.erase a) ℓ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu_le) hsum_np
        linarith
      rw [hu_eq]
      exact hstep.trans ih
  simpa using hind Finset.univ

private def padZero {n m : ℕ} (_hnm : n ≤ m) (q : Fin n → ℝ) : Fin m → ℝ :=
  fun i => if h : (i : ℕ) < n then q ⟨i, h⟩ else 0

private lemma pbPMF_padZero {n m : ℕ} (hnm : n ≤ m) (q : Fin n → ℝ) (ℓ : ℕ) :
    pbPMF (padZero hnm q) Finset.univ ℓ = pbPMF q Finset.univ ℓ := by
  let emb : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let img : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard ℓ).image (fun B => B.map emb)
  have himg_sub : img ⊆ (Finset.univ : Finset (Fin m)).powersetCard ℓ := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    rw [Finset.mem_powersetCard] at hB ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hB.2]⟩
  unfold pbPMF
  rw [← Finset.sum_subset himg_sub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun B _ => ?_
      unfold pbWeight
      congr 1
      · rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [padZero, emb, Fin.castLEEmb]
      · have hpart : (Finset.univ : Finset (Fin m)) \ B.map emb =
            ((Finset.univ : Finset (Fin n)) \ B).map emb ∪
            (Finset.univ : Finset (Fin m)).filter (fun i => ¬ (i : ℕ) < n) := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Finset.mem_filter, emb, Fin.castLEEmb]
          by_cases hi : (i : ℕ) < n
          · simp only [hi, not_true_eq_false, or_false]
            constructor
            · intro hnot
              refine ⟨⟨i, hi⟩, fun hj => hnot ⟨⟨i, hi⟩, hj, rfl⟩, rfl⟩
            · rintro ⟨j, hj, hji⟩ ⟨j', hj', hj'i⟩
              have hjj' : j = j' := Fin.ext (by
                have := congrArg Fin.val (hji.trans hj'i.symm)
                simpa using this)
              exact hj (hjj' ▸ hj')
          · simp only [hi, not_false_eq_true, or_true, iff_true]
            rintro ⟨j, _, rfl⟩
            exact hi j.isLt
        have hdisj : Disjoint (((Finset.univ : Finset (Fin n)) \ B).map emb)
            ((Finset.univ : Finset (Fin m)).filter (fun i => ¬ (i : ℕ) < n)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          rcases Finset.mem_map.mp hi1 with ⟨j, _, rfl⟩
          exact (Finset.mem_filter.mp hi2).2 j.isLt
        rw [hpart, Finset.prod_union hdisj, Finset.prod_map]
        have hones : ∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun (i : Fin m) => ¬ (i : ℕ) < n),
            (1 - padZero hnm q i) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          have hni : ¬ (i : ℕ) < n := (Finset.mem_filter.mp hi).2
          simp [padZero, hni]
        rw [hones, mul_one]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [padZero, emb, Fin.castLEEmb]
    · intro B₁ _ B₂ _ hB
      ext j
      have := Finset.ext_iff.mp hB (emb j)
      simpa [Finset.mem_map] using this
  · intro A hA hAnot
    unfold pbWeight
    have hex : ∃ i ∈ A, ¬ (i : ℕ) < n := by
      by_contra hall
      push Not at hall
      apply hAnot
      rw [Finset.mem_image]
      let B : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun j => emb j ∈ A)
      have hBmap : B.map emb = A := by
        ext i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, B]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hi
          refine ⟨⟨i, hall i hi⟩, ?_, rfl⟩
          exact hi
      refine ⟨B, ?_, hBmap⟩
      rw [Finset.mem_powersetCard] at hA ⊢
      exact ⟨Finset.subset_univ _, by rw [← Finset.card_map emb, hBmap, hA.2]⟩
    rcases hex with ⟨i, hiA, hni⟩
    have hzero : ∏ j ∈ A, padZero hnm q j = 0 :=
      Finset.prod_eq_zero hiA (by simp [padZero, hni])
    rw [hzero, zero_mul]

private lemma pbE_padZero {n m : ℕ} (hnm : n ≤ m) (f : ℕ → ℝ) (q : Fin n → ℝ) :
    pbE f (padZero hnm q) = pbE f q := by
  unfold pbE
  simp_rw [pbPMF_padZero hnm q]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ m + 1))
  intro ℓ _ hℓ
  simp only [Finset.mem_range] at hℓ
  rw [pbPMF_eq_zero_of_card_lt q Finset.univ (by simp; omega), mul_zero]

theorem solution (k n : ℕ) (hk : 1 ≤ k) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hq' : pbE (UT k) q = gamma k) :
    gamma k ≤ pbE (AR k) q := by
  have hγ0 : 0 < gamma k := gamma_pos k hk
  have hγ1 : gamma k < 1 := gamma_lt_one k hk
  have hAR_anti : ∀ ℓ, AR k (ℓ + 1) ≤ AR k ℓ := by
    intro ℓ
    unfold AR
    apply min_le_min le_rfl
    have hpos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) hpos
    push_cast
    linarith
  have hAR_bdd : ∃ C : ℝ, ∀ d, |AR k d| ≤ C := by
    refine ⟨1, fun d => ?_⟩
    rw [abs_le]
    unfold AR
    constructor
    · have : (0 : ℝ) ≤ min 1 ((k : ℝ) / ((d : ℝ) + 1)) := le_min zero_le_one (by positivity)
      linarith
    · exact min_le_left _ _
  have hlim : Tendsto (fun m : ℕ => pbE (AR k) (fun _ : Fin m => (k : ℝ) / (m : ℝ)))
      atTop (𝓝 (gamma k)) := by
    have h1 := StaticProphetSec.poisson_limit k hk (AR k) hAR_bdd
    have h2 := (StaticProphetSec.lemma_7 k hk).2.2
    rwa [h2] at h1
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_ge_atTop (max n k + 1)] with m hm
  have hnm : n ≤ m := by omega
  have hkm : k < m := by omega
  let q' : Fin m → ℝ := padZero hnm q
  have hq'_mem : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 := by
    intro i
    dsimp only [q', padZero]
    split_ifs with h
    · exact hq ⟨i, h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hq'_UT : pbE (UT k) q' = gamma k := by
    rw [pbE_padZero hnm (UT k) q, hq']
  have hq'_AR : pbE (AR k) q' = pbE (AR k) q := pbE_padZero hnm (AR k) q
  obtain ⟨r, hr0, hr1, hrUT, hrmin⟩ :=
    StaticProphetSec.lemma_2 k m hk hkm (gamma k) hγ0 hγ1
  have hr_le_km : r ≤ (k : ℝ) / (m : ℝ) :=
    StaticProphetSec.lemma_3 k m hk (le_of_lt hkm) r hr0 hr1 hrUT
  have hkm_mem : 0 ≤ (k : ℝ) / (m : ℝ) ∧ (k : ℝ) / (m : ℝ) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast le_of_lt hkm
  have h1 : pbE (AR k) (fun _ : Fin m => (k : ℝ) / (m : ℝ)) ≤
      pbE (AR k) (fun _ : Fin m => r) :=
    pbE_anti_of_le (AR k) hAR_anti (fun _ => ⟨hr0, hr1⟩) (fun _ => hkm_mem) (fun _ => hr_le_km)
  have h2 : pbE (AR k) (fun _ : Fin m => r) ≤ pbE (AR k) q' :=
    hrmin q' hq'_mem hq'_UT
  linarith
