-- Prove2me | solution 1 for ThermalShadow.corollary_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:07:05.735464+00:00
-- url     : https://prove2.me/submissions/e3eb3f9a-c954-4af6-a298-f889671d3466

import Mathlib
import Definitions.hex_a7.hex_6e.Def_ThermalShadow_SubsetSampling

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open ThermalShadow

namespace L6T

variable {n m : ℕ}

/-- the bins -/
def Bn (bin : (Fin n → Bool) → Fin m) (i : Fin m) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b => bin b = i

/-- swapping two points of the same bin preserves validity -/
lemma swap_valid (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (z z' : Fin n → Bool) (hzz : bin z = bin z') (I : Finset (Fin n → Bool))
    (hI : I ∈ validSubsets K bin cnt) :
    I.map (Equiv.swap z z').toEmbedding ∈ validSubsets K bin cnt := by
  classical
  unfold validSubsets at hI ⊢
  rw [Finset.mem_filter] at hI ⊢
  obtain ⟨-, hcard, hbins⟩ := hI
  have hbin : ∀ x, bin (Equiv.swap z z' x) = bin x := by
    intro x
    rcases eq_or_ne x z with rfl | hxz
    · rw [Equiv.swap_apply_left, hzz]
    rcases eq_or_ne x z' with rfl | hxz'
    · rw [Equiv.swap_apply_right, hzz]
    · rw [Equiv.swap_apply_of_ne_of_ne hxz hxz']
  refine ⟨Finset.mem_univ _, by rw [Finset.card_map, hcard], fun i => ?_⟩
  rw [← hbins i, Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp [hbin]

lemma count_swap (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (Y : Finset (Fin n → Bool)) (z z' : Fin n → Bool) (hzz : bin z = bin z') (hz : z ∉ Y)
    (hz' : z' ∉ Y) :
    ((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I)).card =
      ((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z' ∈ I)).card := by
  classical
  apply Finset.card_nbij' (fun I => I.map (Equiv.swap z z').toEmbedding)
    (fun I => I.map (Equiv.swap z z').toEmbedding)
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter] at hI ⊢
    obtain ⟨hv, hY, hzI⟩ := hI
    refine ⟨swap_valid K bin cnt z z' hzz I hv, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_map]
      refine ⟨y, hY hy, ?_⟩
      simp only [Equiv.coe_toEmbedding]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hz (h ▸ hy)) (fun h => hz' (h ▸ hy))
    · rw [Finset.mem_map]
      exact ⟨z, hzI, by simp⟩
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter] at hI ⊢
    obtain ⟨hv, hY, hzI⟩ := hI
    refine ⟨swap_valid K bin cnt z z' hzz I hv, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_map]
      refine ⟨y, hY hy, ?_⟩
      simp only [Equiv.coe_toEmbedding]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hz (h ▸ hy)) (fun h => hz' (h ▸ hy))
    · rw [Finset.mem_map]
      exact ⟨z', hzI, by simp⟩
  · intro I _
    ext x
    simp [Finset.mem_map, Equiv.swap_apply_self]
  · intro I _
    ext x
    simp [Finset.mem_map, Equiv.swap_apply_self]

lemma key_step (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (Y : Finset (Fin n → Bool)) (z : Fin n → Bool) (hz : z ∉ Y) :
    (((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I)).card : ℝ) * (Bn bin (bin z)).card ≤
      (((validSubsets K bin cnt).filter (fun I => Y ⊆ I)).card : ℝ) * cnt (bin z) := by
  classical
  set i := bin z with hi
  set V := validSubsets K bin cnt with hV
  set T := Bn bin i \ Y with hT
  set c := (V.filter (fun I => Y ⊆ I ∧ z ∈ I)).card with hc
  set N := (V.filter (fun I => Y ⊆ I)).card with hN
  set k := (Y.filter (fun b => bin b = i)).card with hk
  have hzT : z ∈ T := by
    rw [hT, Finset.mem_sdiff]
    exact ⟨by simp [Bn, hi], hz⟩
  -- every point of `T` is contained in the same number of valid supersets of `Y`
  have hconst : ∀ z' ∈ T, (V.filter (fun I => Y ⊆ I ∧ z' ∈ I)).card = c := by
    intro z' hz'
    rw [hT, Finset.mem_sdiff] at hz'
    have hb : bin z = bin z' := by
      have := hz'.1
      simp only [Bn, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [this]
    exact (count_swap K bin cnt Y z z' hb hz hz'.2).symm
  -- double counting
  have hdc : ∑ z' ∈ T, (V.filter (fun I => Y ⊆ I ∧ z' ∈ I)).card =
      ∑ I ∈ V.filter (fun I => Y ⊆ I), (T ∩ I).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hYI : Y ⊆ I
    · simp only [hYI, true_and, if_true]
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
    · simp [hYI]
  have hTI : ∀ I ∈ V.filter (fun I => Y ⊆ I), (T ∩ I).card + k = cnt i := by
    intro I hI
    rw [Finset.mem_filter] at hI
    obtain ⟨hIV, hYI⟩ := hI
    have hIV' := hIV
    rw [hV, validSubsets, Finset.mem_filter] at hIV'
    have hcnt := hIV'.2.2 i
    rw [← hcnt]
    have hsplit : I.filter (fun b => bin b = i) = (T ∩ I) ∪ Y.filter (fun b => bin b = i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, hT, Finset.mem_sdiff, Bn,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxI, hxb⟩
        by_cases hxY : x ∈ Y
        · right; exact ⟨hxY, hxb⟩
        · left; exact ⟨⟨hxb, hxY⟩, hxI⟩
      · rintro (⟨⟨hxb, -⟩, hxI⟩ | ⟨hxY, hxb⟩)
        · exact ⟨hxI, hxb⟩
        · exact ⟨hYI hxY, hxb⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter, hT, Finset.mem_sdiff] at hx1
    rw [Finset.mem_filter] at hx2
    exact hx1.1.2 hx2.1
  have hTcard : T.card + k = (Bn bin i).card := by
    have hsub : Y.filter (fun b => bin b = i) ⊆ Bn bin i := by
      intro x hx
      rw [Finset.mem_filter] at hx
      simp [Bn, hx.2]
    have : T = Bn bin i \ Y.filter (fun b => bin b = i) := by
      ext x
      simp only [hT, Finset.mem_sdiff, Finset.mem_filter, Bn, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hb, hY⟩; exact ⟨hb, fun h => hY h.1⟩
      · rintro ⟨hb, h⟩; exact ⟨hb, fun hY => h ⟨hY, hb⟩⟩
    rw [this, Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  -- combine
  have hsum1 : ∑ z' ∈ T, (V.filter (fun I => Y ⊆ I ∧ z' ∈ I)).card = T.card * c := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcN : c ≤ N := by
    apply Finset.card_le_card
    intro I hI
    rw [Finset.mem_filter] at hI ⊢
    exact ⟨hI.1, hI.2.1⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have : c = 0 := by omega
    rw [this]; simp only [Nat.cast_zero, zero_mul]; positivity
  · -- some valid superset exists, so `k ≤ cnt i`
    obtain ⟨I0, hI0⟩ := Finset.card_pos.mp hNpos
    have hk_le : k + (T ∩ I0).card = cnt i := by rw [add_comm]; exact hTI I0 hI0
    have hsum2 : ∑ I ∈ V.filter (fun I => Y ⊆ I), (T ∩ I).card = N * (cnt i - k) := by
      rw [Finset.sum_congr rfl (fun I hI => show (T ∩ I).card = cnt i - k by
        have := hTI I hI; omega), Finset.sum_const, smul_eq_mul]
    have heq : T.card * c = N * (cnt i - k) := by rw [← hsum1, hdc, hsum2]
    have hR : ((T.card : ℝ) * c) = (N : ℝ) * ((cnt i : ℝ) - k) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) heq
      simp only [Nat.cast_mul] at this
      rw [this, Nat.cast_sub (by omega)]
    have hB : ((Bn bin i).card : ℝ) = T.card + k := by rw [← hTcard]; push_cast; ring
    have hcN' : (c : ℝ) ≤ N := by exact_mod_cast hcN
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hB]
    nlinarith

/-- negative correlation: a fixed set of points lies in a random valid subset with probability at
most the product of the single-point probabilities -/
lemma neg_corr (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (Y : Finset (Fin n → Bool)) :
    (((validSubsets K bin cnt).filter (fun I => Y ⊆ I)).card : ℝ) ≤
      ((validSubsets K bin cnt).card : ℝ) *
        ∏ y ∈ Y, ((cnt (bin y) : ℝ) / (Bn bin (bin y)).card) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp
  | insert z Y hz ih =>
    have hBpos : (0 : ℝ) < (Bn bin (bin z)).card := by
      have : z ∈ Bn bin (bin z) := by simp [Bn]
      exact_mod_cast Finset.card_pos.mpr ⟨z, this⟩
    have h1 : ((validSubsets K bin cnt).filter (fun I => insert z Y ⊆ I)) =
        (validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I) := by
      ext I
      simp only [Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    rw [h1, Finset.prod_insert hz]
    have hks := key_step K bin cnt Y z hz
    have hc0 : (0 : ℝ) ≤ cnt (bin z) := Nat.cast_nonneg _
    calc (((validSubsets K bin cnt).filter (fun I => Y ⊆ I ∧ z ∈ I)).card : ℝ)
        ≤ (((validSubsets K bin cnt).filter (fun I => Y ⊆ I)).card : ℝ) * cnt (bin z) /
            (Bn bin (bin z)).card := by
          rw [le_div_iff₀ hBpos]; exact hks
      _ ≤ ((validSubsets K bin cnt).card : ℝ) * (∏ y ∈ Y, ((cnt (bin y) : ℝ) / (Bn bin (bin y)).card)) *
            cnt (bin z) / (Bn bin (bin z)).card := by
          apply div_le_div_of_nonneg_right _ hBpos.le
          exact mul_le_mul_of_nonneg_right ih hc0
      _ = _ := by ring

/-- the simulated law: i.i.d. labels from `q`, then uniform within the bin -/
noncomputable def simLaw {S : ℕ} (bin : (Fin n → Bool) → Fin m) (q : Fin m → ℝ)
    (y : Fin S → (Fin n → Bool)) : ℝ :=
  ∏ s, (q (bin (y s)) / (Bn bin (bin (y s))).card)

lemma prod_indicator {S : ℕ} (K : ℕ) (I : Finset (Fin n → Bool)) (y : Fin S → (Fin n → Bool)) :
    ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0) =
      if Finset.univ.image y ⊆ I then ((1 : ℝ) / K) ^ S else 0 := by
  classical
  rw [Finset.prod_ite_zero]
  have hiff : (∀ s ∈ (Finset.univ : Finset (Fin S)), y s ∈ I) ↔ Finset.univ.image y ⊆ I := by
    constructor
    · intro h x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
      exact h s (Finset.mem_univ s)
    · intro h s _
      exact h (Finset.mem_image_of_mem y (Finset.mem_univ s))
  by_cases h : Finset.univ.image y ⊆ I
  · rw [if_pos (hiff.mpr h), if_pos h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- for distinct samples the subset law is dominated by the simulated law -/
lemma subset_le_sim {S : ℕ} (K : ℕ) (hK : 0 < K) (bin : (Fin n → Bool) → Fin m)
    (cnt : Fin m → ℕ) (y : Fin S → (Fin n → Bool)) (hy : Function.Injective y) :
    subsetProb K bin cnt y ≤ simLaw bin (fun i => (cnt i : ℝ) / K) y := by
  classical
  unfold subsetProb
  simp only [prod_indicator]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set V := validSubsets K bin cnt
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hnc := neg_corr K bin cnt (Finset.univ.image y)
  rw [Finset.prod_image (fun a _ b _ h => hy h)] at hnc
  have hsim : simLaw bin (fun i => (cnt i : ℝ) / K) y =
      ((1 : ℝ) / K) ^ S * ∏ s, ((cnt (bin (y s)) : ℝ) / (Bn bin (bin (y s))).card) := by
    unfold simLaw
    have hc : ((1 : ℝ) / K) ^ S = ∏ _s : Fin S, ((1 : ℝ) / K) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s _
    ring
  rw [hsim]
  rcases Nat.eq_zero_or_pos V.card with hV0 | hVpos
  · rw [hV0]; simp only [Nat.cast_zero, inv_zero, zero_mul]
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg fun s _ => by positivity
  · have hVR : (0 : ℝ) < V.card := by exact_mod_cast hVpos
    rw [inv_mul_le_iff₀ hVR]
    calc ((V.filter (fun I => Finset.univ.image y ⊆ I)).card : ℝ) * ((1 : ℝ) / K) ^ S
        ≤ (V.card : ℝ) * (∏ s, ((cnt (bin (y s)) : ℝ) / (Bn bin (bin (y s))).card)) *
            ((1 : ℝ) / K) ^ S := mul_le_mul_of_nonneg_right hnc (by positivity)
      _ = _ := by ring

/-- pair sums for a product weight -/
lemma pair_sum {S : ℕ} (g : (Fin n → Bool) → ℝ) (hgsum : ∑ x, g x = 1) (s t : Fin S) (hst : s ≠ t) :
    ∑ y : Fin S → (Fin n → Bool), (if y s = y t then ∏ r, g (y r) else 0) = ∑ x, g x * g x := by
  classical
  have hexp : ∀ y : Fin S → (Fin n → Bool), (if y s = y t then ∏ r, g (y r) else 0) =
      ∑ x, ∏ r, (g (y r) * (if r = s then (if y r = x then 1 else 0) else 1) *
        (if r = t then (if y r = x then 1 else 0) else 1)) := by
    intro y
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    by_cases h : y s = y t
    · rw [if_pos h]
      have : ∑ x, (if y s = x then (1 : ℝ) else 0) * (if y t = x then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (y s)]
        · simp [h]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [this, mul_one]
    · rw [if_neg h]
      have : ∑ x, (if y s = x then (1 : ℝ) else 0) * (if y t = x then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        by_cases h1 : y s = x
        · have h2 : y t ≠ x := fun h2 => h (h1.trans h2.symm)
          simp [h1, h2]
        · simp [h1]
      rw [this, mul_zero]
  simp only [hexp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Fintype.prod_sum (fun (r : Fin S) (v : Fin n → Bool) => g v *
    (if r = s then (if v = x then 1 else 0) else 1) * (if r = t then (if v = x then 1 else 0) else 1))]
  have hr : ∀ r : Fin S, ∑ v, g v * (if r = s then (if v = x then (1 : ℝ) else 0) else 1) *
      (if r = t then (if v = x then 1 else 0) else 1) =
      (if r = s then g x else 1) * (if r = t then g x else 1) := by
    intro r
    by_cases hrs : r = s
    · have hrt : r ≠ t := fun h => hst (hrs.symm.trans h)
      simp only [hrs, if_true, if_neg (hrs ▸ hrt), mul_one]
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · by_cases hrt : r = t
      · have hts : t ≠ s := Ne.symm hst
        subst hrt
        simp only [if_neg hts, if_true, mul_one, one_mul]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · simp only [if_neg hrs, if_neg hrt, mul_one]
        exact hgsum
  simp only [hr, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- the probability of a repeated sample is at most `S²/(2K)` -/
lemma collision {S : ℕ} (K : ℕ) (hK : 0 < K) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ) :
    ∑ y : Fin S → (Fin n → Bool), (if Function.Injective y then 0 else subsetProb K bin cnt y) ≤
      (S : ℝ) ^ 2 / (2 * K) := by
  classical
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set V := validSubsets K bin cnt with hV
  -- per subset bound
  have hper : ∀ I ∈ V, ∑ y : Fin S → (Fin n → Bool),
      (if Function.Injective y then 0 else ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0)) ≤
        (S : ℝ) ^ 2 / (2 * K) := by
    intro I hI
    have hIcard : I.card = K := by
      simp only [V, validSubsets, Finset.mem_filter] at hI; exact hI.2.1
    set g : (Fin n → Bool) → ℝ := fun x => if x ∈ I then (1 : ℝ) / K else 0 with hg
    have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [hg]; split_ifs <;> positivity
    have hgsum : ∑ x, g x = 1 := by
      simp only [hg]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hIcard, nsmul_eq_mul]
      field_simp
    have hgsq : ∑ x, g x * g x = 1 / K := by
      have : ∀ x, g x * g x = if x ∈ I then 1 / (K : ℝ) ^ 2 else 0 := by
        intro x
        by_cases hx : x ∈ I
        · simp only [hg, hx, if_true]; ring
        · simp only [hg, hx, if_false]; ring
      simp only [this]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hIcard, nsmul_eq_mul]
      field_simp
    -- union bound over pairs
    set pairs := (Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 < st.2) with hpairs
    have hind : ∀ y : Fin S → (Fin n → Bool),
        (if Function.Injective y then 0 else ∏ s, g (y s)) ≤
          ∑ st ∈ pairs, (if y st.1 = y st.2 then ∏ r, g (y r) else 0) := by
      intro y
      have hprod0 : 0 ≤ ∏ r, g (y r) := Finset.prod_nonneg fun r _ => hg0 _
      split_ifs with hinj
      · exact Finset.sum_nonneg fun st _ => by split_ifs <;> [exact hprod0; exact le_refl 0]
      · -- a collision exists
        rw [Function.Injective] at hinj
        push Not at hinj
        obtain ⟨a, b, hab, hne⟩ := hinj
        rcases lt_or_gt_of_ne hne with h | h
        · have hmem : (a, b) ∈ pairs := by simp [hpairs, h]
          have := Finset.single_le_sum (f := fun st : Fin S × Fin S =>
            (if y st.1 = y st.2 then ∏ r, g (y r) else 0))
            (fun st _ => by split_ifs <;> [exact hprod0; exact le_refl 0]) hmem
          simp only [hab, if_true] at this
          exact this
        · have hmem : (b, a) ∈ pairs := by simp [hpairs, h]
          have := Finset.single_le_sum (f := fun st : Fin S × Fin S =>
            (if y st.1 = y st.2 then ∏ r, g (y r) else 0))
            (fun st _ => by split_ifs <;> [exact hprod0; exact le_refl 0]) hmem
          simp only [hab.symm, if_true] at this
          exact this
    have hpcard : (pairs.card : ℝ) ≤ (S : ℝ) ^ 2 / 2 := by
      have h1 : pairs.card * 2 + S = S * S := by
        have hsplit : (Finset.univ : Finset (Fin S × Fin S)) =
            pairs ∪ ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.2 < st.1)) ∪
              ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 = st.2)) := by
          ext st; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, hpairs]
          rcases lt_trichotomy st.1 st.2 with h | h | h <;> simp [h]
        have hsym : ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.2 < st.1)).card =
            pairs.card := by
          apply Finset.card_nbij' (fun st => (st.2, st.1)) (fun st => (st.2, st.1))
          · intro st hst; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hpairs] at hst ⊢; exact hst
          · intro st hst; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hpairs] at hst ⊢; exact hst
          · intro st _; rfl
          · intro st _; rfl
        have hdiag : ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 = st.2)).card = S := by
          rw [show ((Finset.univ : Finset (Fin S × Fin S)).filter (fun st => st.1 = st.2)) =
            Finset.univ.image (fun s => (s, s)) by
              ext st; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro h; exact ⟨st.1, Prod.ext rfl h⟩
              · rintro ⟨s, rfl⟩; rfl]
          rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ,
            Fintype.card_fin]
        have htot : (Finset.univ : Finset (Fin S × Fin S)).card = S * S := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hsym, hdiag] at htot
        · omega
        · rw [Finset.disjoint_left]; intro st h1 h2
          simp only [Finset.mem_filter, hpairs] at h1 h2; exact (lt_asymm h1.2 h2.2).elim
        · rw [Finset.disjoint_left]; intro st h1 h2
          simp only [Finset.mem_union, Finset.mem_filter, hpairs] at h1 h2
          rcases h1 with h1 | h1
          · exact absurd h2.2 (ne_of_lt h1.2)
          · exact absurd h2.2 (ne_of_gt h1.2)
      have h2 : (pairs.card : ℝ) * 2 + S = S * S := by exact_mod_cast h1
      nlinarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
    calc ∑ y : Fin S → (Fin n → Bool), (if Function.Injective y then 0 else ∏ s, g (y s))
        ≤ ∑ y : Fin S → (Fin n → Bool), ∑ st ∈ pairs, (if y st.1 = y st.2 then ∏ r, g (y r) else 0) :=
          Finset.sum_le_sum fun y _ => hind y
      _ = ∑ st ∈ pairs, ∑ y : Fin S → (Fin n → Bool), (if y st.1 = y st.2 then ∏ r, g (y r) else 0) :=
          Finset.sum_comm
      _ = ∑ st ∈ pairs, (1 / (K : ℝ)) := by
          apply Finset.sum_congr rfl
          intro st hst
          simp only [hpairs, Finset.mem_filter] at hst
          rw [pair_sum g hgsum st.1 st.2 (ne_of_lt hst.2), hgsq]
      _ = pairs.card / K := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (S : ℝ) ^ 2 / 2 / K := div_le_div_of_nonneg_right hpcard hKpos.le
      _ = (S : ℝ) ^ 2 / (2 * K) := by ring
  -- average over subsets
  unfold subsetProb
  simp only [← hV]
  have hsplit : ∀ y : Fin S → (Fin n → Bool), (if Function.Injective y then 0 else
      ((V.card : ℝ))⁻¹ * ∑ I ∈ V, ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0)) =
      ((V.card : ℝ))⁻¹ * ∑ I ∈ V, (if Function.Injective y then 0 else
        ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0)) := by
    intro y; split_ifs <;> simp
  simp only [hsplit]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rcases Nat.eq_zero_or_pos V.card with hV0 | hVpos
  · rw [hV0]; simp only [Nat.cast_zero, inv_zero, zero_mul]; positivity
  · have hVR : (0 : ℝ) < V.card := by exact_mod_cast hVpos
    rw [inv_mul_le_iff₀ hVR]
    calc ∑ I ∈ V, ∑ y : Fin S → (Fin n → Bool),
          (if Function.Injective y then 0 else ∏ s, (if y s ∈ I then (1 : ℝ) / K else 0))
        ≤ ∑ _I ∈ V, (S : ℝ) ^ 2 / (2 * K) := Finset.sum_le_sum hper
      _ = V.card * ((S : ℝ) ^ 2 / (2 * K)) := by rw [Finset.sum_const, nsmul_eq_mul]

lemma bins_nonempty {n m : ℕ} (bin : (Fin n → Bool) → Fin m) (hbin : IsBalancedBins bin)
    (hnm : m ≤ 2 ^ n) (i : Fin m) : 0 < (Bn bin i).card := by
  by_contra h
  push Not at h
  have h0 : (Bn bin i).card = 0 := by omega
  have hle : ∀ j, (Bn bin j).card ≤ 1 := by
    intro j
    have := hbin j i
    simp only [Bn] at h0
    have h0' : ((Finset.univ.filter fun b => bin b = i).card : ℤ) = 0 := by exact_mod_cast h0
    have : ((Finset.univ.filter fun b => bin b = j).card : ℤ) ≤ 1 := by linarith
    unfold Bn; exact_mod_cast this
  have htot : ∑ j, (Bn bin j).card = 2 ^ n := by
    unfold Bn
    rw [← Finset.card_eq_sum_card_fiberwise (fun b _ => Finset.mem_univ (bin b)), Finset.card_univ]
    simp
  have hsum : ∑ j, (Bn bin j).card ≤ m - 1 := by
    calc ∑ j, (Bn bin j).card = ∑ j ∈ Finset.univ.erase i, (Bn bin j).card := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), h0, add_zero]
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => hle j
      _ = m - 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
  omega

lemma sim_sum_one {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (hne : ∀ i, 0 < (Bn bin i).card)
    (p : Fin m → ℝ) (hp : ∑ i, p i = 1) :
    ∑ y : Fin S → (Fin n → Bool), simLaw bin p y = 1 := by
  unfold simLaw
  rw [← Fintype.prod_sum (fun (_ : Fin S) (v : Fin n → Bool) => p (bin v) / (Bn bin (bin v)).card)]
  have h1 : ∑ v : Fin n → Bool, p (bin v) / (Bn bin (bin v)).card = 1 := by
    rw [← Finset.sum_fiberwise Finset.univ bin]
    rw [← hp]
    apply Finset.sum_congr rfl
    intro i _
    have : ∀ v ∈ Finset.univ.filter (fun v => bin v = i),
        p (bin v) / (Bn bin (bin v)).card = p i / (Bn bin i).card := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [hv.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun v => bin v = i)).card : ℝ) = (Bn bin i).card := rfl
    rw [hc]
    have hpos : (0 : ℝ) < (Bn bin i).card := by exact_mod_cast hne i
    field_simp
  simp [h1]

/-! ### The simulation -/

/-- the simulation kernel: uniform within the bin of each label -/
noncomputable def wk {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (x : Fin S → Fin m)
    (y : Fin S → (Fin n → Bool)) : ℝ :=
  ∏ s, (if bin (y s) = x s then (1 : ℝ) / (Bn bin (x s)).card else 0)

lemma wk_nonneg {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (x : Fin S → Fin m)
    (y : Fin S → (Fin n → Bool)) : 0 ≤ wk bin x y :=
  Finset.prod_nonneg fun s _ => by split_ifs <;> positivity

lemma wk_sum {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (hne : ∀ i, 0 < (Bn bin i).card)
    (x : Fin S → Fin m) : ∑ y, wk bin x y = 1 := by
  unfold wk
  rw [← Fintype.prod_sum (fun (s : Fin S) (v : Fin n → Bool) =>
    if bin v = x s then (1 : ℝ) / (Bn bin (x s)).card else 0)]
  have h1 : ∀ s : Fin S, ∑ v : Fin n → Bool,
      (if bin v = x s then (1 : ℝ) / (Bn bin (x s)).card else 0) = 1 := by
    intro s
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun v => bin v = x s)).card : ℝ) = (Bn bin (x s)).card := rfl
    rw [hc]
    have hpos : (0 : ℝ) < (Bn bin (x s)).card := by exact_mod_cast hne (x s)
    field_simp
  simp only [h1, Finset.prod_const_one]

lemma iid_wk {n m S : ℕ} (bin : (Fin n → Bool) → Fin m) (p : Fin m → ℝ)
    (y : Fin S → (Fin n → Bool)) :
    ∑ x : Fin S → Fin m, iidProb p x * wk bin x y = simLaw bin p y := by
  classical
  rw [Finset.sum_eq_single (fun s => bin (y s))]
  · unfold iidProb wk simLaw
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s _
    simp only [if_true]
    ring
  · intro x _ hx
    have : ∃ s, bin (y s) ≠ x s := by
      by_contra h
      push Not at h
      exact hx (funext fun s => (h s).symm)
    obtain ⟨s, hs⟩ := this
    unfold wk
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

open MeasureTheory in
/-- the simulating algorithm -/
noncomputable def simAlg {n m S : ℕ} {V : Type*} [MeasurableSpace V] (bin : (Fin n → Bool) → Fin m)
    (alg' : (Fin S → (Fin n → Bool)) → Measure V) (x : Fin S → Fin m) : Measure V :=
  ∑ y, ENNReal.ofReal (wk bin x y) • alg' y

open MeasureTheory in
lemma simAlg_apply {n m S : ℕ} {V : Type*} [MeasurableSpace V] (bin : (Fin n → Bool) → Fin m)
    (alg' : (Fin S → (Fin n → Bool)) → Measure V) (halg' : ∀ y, IsProbabilityMeasure (alg' y))
    (x : Fin S → Fin m) (G : Set V) :
    (simAlg bin alg' x G).toReal = ∑ y, wk bin x y * (alg' y G).toReal := by
  unfold simAlg
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (wk_nonneg bin x y)]
  · intro y _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

open MeasureTheory in
lemma simAlg_prob {n m S : ℕ} {V : Type*} [MeasurableSpace V] (bin : (Fin n → Bool) → Fin m)
    (hne : ∀ i, 0 < (Bn bin i).card)
    (alg' : (Fin S → (Fin n → Bool)) → Measure V) (halg' : ∀ y, IsProbabilityMeasure (alg' y))
    (x : Fin S → Fin m) : IsProbabilityMeasure (simAlg bin alg' x) := by
  constructor
  unfold simAlg
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => wk_nonneg bin x y), wk_sum bin hne x,
    ENNReal.ofReal_one]

end L6T



namespace C3T

open L6T MeasureTheory

variable {n m : ℕ}

/-- subset sampling is simulated by i.i.d. labels up to the collision probability -/
lemma reduce {S K : ℕ} (hK : 0 < K) (bin : (Fin n → Bool) → Fin m) (hne : ∀ i, 0 < (Bn bin i).card)
    (cnt : Fin m → ℕ) {V : Type*} [MeasurableSpace V] (alg : (Fin S → (Fin n → Bool)) → Measure V)
    (halg : ∀ y, IsProbabilityMeasure (alg y)) (G : Set V) :
    algSuccess (subsetProb K bin cnt) alg G - (S : ℝ) ^ 2 / (2 * K) ≤
      algSuccess (iidProb (fun i => (cnt i : ℝ) / K)) (simAlg bin alg) G := by
  classical
  set q : Fin m → ℝ := fun i => (cnt i : ℝ) / K with hq
  set a : (Fin S → (Fin n → Bool)) → ℝ := fun y => (alg y G).toReal with ha
  have ha0 : ∀ y, 0 ≤ a y := fun y => ENNReal.toReal_nonneg
  have ha1 : ∀ y, a y ≤ 1 := by
    intro y
    simp only [ha]
    have : alg y G ≤ 1 := prob_le_one
    have h := ENNReal.toReal_mono ENNReal.one_ne_top this
    simpa using h
  have hsucc1 : algSuccess (iidProb q) (simAlg bin alg) G =
      ∑ y : Fin S → (Fin n → Bool), simLaw bin q y * a y := by
    unfold algSuccess
    simp only [simAlg_apply bin alg halg, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← iid_wk bin q y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hsub' : algSuccess (subsetProb K bin cnt) alg G =
      ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y * a y := rfl
  have hsub0 : ∀ y : Fin S → (Fin n → Bool), 0 ≤ subsetProb K bin cnt y := by
    intro y; unfold subsetProb
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun I _ => Finset.prod_nonneg fun s _ => by split_ifs <;> positivity
  have hsim0 : ∀ y : Fin S → (Fin n → Bool), 0 ≤ simLaw bin q y := fun y =>
    Finset.prod_nonneg fun s _ => div_nonneg (by simp only [hq]; positivity) (Nat.cast_nonneg _)
  have hpt : ∀ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y * a y - simLaw bin q y * a y ≤
      if Function.Injective y then 0 else subsetProb K bin cnt y := by
    intro y
    split_ifs with hy
    · have := subset_le_sim K hK bin cnt y hy
      have : (subsetProb K bin cnt y - simLaw bin q y) * a y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (ha0 y)
      linarith
    · have h1 : subsetProb K bin cnt y * a y ≤ subsetProb K bin cnt y := by
        have := mul_le_mul_of_nonneg_left (ha1 y) (hsub0 y); linarith
      have h2 : 0 ≤ simLaw bin q y * a y := mul_nonneg (hsim0 y) (ha0 y)
      linarith
  have hcol := collision (S := S) K hK bin cnt
  have hsum : ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y * a y -
      ∑ y : Fin S → (Fin n → Bool), simLaw bin q y * a y ≤ (S : ℝ) ^ 2 / (2 * K) := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.sum_le_sum fun y _ => hpt y) hcol
  rw [hsub', hsucc1]
  linarith

/-! ### Bhattacharyya coefficient -/

noncomputable def bc {X : Type} [Fintype X] (P Q : X → ℝ) : ℝ := ∑ x, Real.sqrt (P x * Q x)

lemma bc_nonneg {X : Type} [Fintype X] (P Q : X → ℝ) : 0 ≤ bc P Q :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma min_ge_bc {X : Type} [Fintype X] (P Q : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) :
    bc P Q ^ 2 / 2 ≤ ∑ x, min (P x) (Q x) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (min (P x) (Q x)))
    (fun x => Real.sqrt (max (P x) (Q x)))
  have e1 : ∀ x, Real.sqrt (min (P x) (Q x)) * Real.sqrt (max (P x) (Q x)) = Real.sqrt (P x * Q x) := by
    intro x
    rw [← Real.sqrt_mul (le_min (hP x) (hQ x)), min_mul_max]
  have e2 : ∀ x, Real.sqrt (min (P x) (Q x)) ^ 2 = min (P x) (Q x) :=
    fun x => Real.sq_sqrt (le_min (hP x) (hQ x))
  have e3 : ∀ x, Real.sqrt (max (P x) (Q x)) ^ 2 = max (P x) (Q x) :=
    fun x => Real.sq_sqrt (le_trans (hP x) (le_max_left _ _))
  simp only [e1, e2, e3] at hcs
  have hmax : ∑ x, max (P x) (Q x) ≤ 2 := by
    have : ∀ x, max (P x) (Q x) ≤ P x + Q x := fun x =>
      max_le (by linarith [hQ x]) (by linarith [hP x])
    calc ∑ x, max (P x) (Q x) ≤ ∑ x, (P x + Q x) := Finset.sum_le_sum fun x _ => this x
      _ = 2 := by rw [Finset.sum_add_distrib, hP1, hQ1]; norm_num
  have hmin0 : 0 ≤ ∑ x, min (P x) (Q x) := Finset.sum_nonneg fun x _ => le_min (hP x) (hQ x)
  unfold bc
  nlinarith

lemma min_ge_tv {X : Type} [Fintype X] (P Q : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) :
    1 - Real.sqrt (1 - bc P Q ^ 2) ≤ ∑ x, min (P x) (Q x) := by
  have hmin : ∑ x, min (P x) (Q x) = 1 - (∑ x, |P x - Q x|) / 2 := by
    have : ∀ x, min (P x) (Q x) = (P x + Q x - |P x - Q x|) / 2 := by
      intro x
      rcases le_total (P x) (Q x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp only [this]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP1, hQ1]
    ring
  set u : X → ℝ := fun x => Real.sqrt (P x)
  set w : X → ℝ := fun x => Real.sqrt (Q x)
  have hu : ∀ x, u x ^ 2 = P x := fun x => Real.sq_sqrt (hP x)
  have hw : ∀ x, w x ^ 2 = Q x := fun x => Real.sq_sqrt (hQ x)
  have hu0 : ∀ x, 0 ≤ u x := fun x => Real.sqrt_nonneg _
  have hw0 : ∀ x, 0 ≤ w x := fun x => Real.sqrt_nonneg _
  have hbc : bc P Q = ∑ x, u x * w x := by
    unfold bc
    apply Finset.sum_congr rfl
    intro x _
    rw [Real.sqrt_mul (hP x)]
  have habs : ∀ x, |P x - Q x| = |u x - w x| * (u x + w x) := by
    intro x
    rw [← hu, ← hw, show u x ^ 2 - w x ^ 2 = (u x - w x) * (u x + w x) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hu0 x) (hw0 x))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |u x - w x|) (fun x => u x + w x)
  have s1 : ∑ x, |u x - w x| ^ 2 = 2 - 2 * bc P Q := by
    rw [hbc]
    have : ∀ x, |u x - w x| ^ 2 = u x ^ 2 + w x ^ 2 - 2 * (u x * w x) := by
      intro x; rw [sq_abs]; ring
    simp only [this, hu, hw]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hP1, hQ1, ← Finset.mul_sum]
    ring
  have s2 : ∑ x, (u x + w x) ^ 2 = 2 + 2 * bc P Q := by
    rw [hbc]
    have : ∀ x, (u x + w x) ^ 2 = u x ^ 2 + w x ^ 2 + 2 * (u x * w x) := by intro x; ring
    simp only [this, hu, hw]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hP1, hQ1, ← Finset.mul_sum]
    ring
  simp only [← habs] at hcs
  rw [s1, s2] at hcs
  have hL0 : 0 ≤ ∑ x, |P x - Q x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hsq : (∑ x, |P x - Q x|) ^ 2 ≤ 4 * (1 - bc P Q ^ 2) := by nlinarith
  have hroot : ∑ x, |P x - Q x| ≤ 2 * Real.sqrt (1 - bc P Q ^ 2) := by
    have h4 : (∑ x, |P x - Q x|) ≤ Real.sqrt (4 * (1 - bc P Q ^ 2)) :=
      Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h4
    exact h4
  rw [hmin]
  linarith

lemma sqrt_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma bc_iid {S : ℕ} (p q : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    bc (iidProb (S := S) p) (iidProb q) = bc p q ^ S := by
  unfold bc iidProb
  have : ∀ x : Fin S → Fin m, Real.sqrt ((∏ s, p (x s)) * ∏ s, q (x s)) =
      ∏ s, Real.sqrt (p (x s) * q (x s)) := by
    intro x
    rw [← Finset.prod_mul_distrib, sqrt_prod _ _ fun s _ => mul_nonneg (hp _) (hq _)]
  simp only [this]
  rw [← Fintype.prod_sum (fun (_ : Fin S) (v : Fin m) => Real.sqrt (p v * q v))]
  simp

lemma iid_nonneg {S : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (x : Fin S → Fin m) :
    0 ≤ iidProb p x := Finset.prod_nonneg fun s _ => hp _

lemma iid_sum {S : ℕ} (p : Fin m → ℝ) (hp1 : ∑ i, p i = 1) :
    ∑ x : Fin S → Fin m, iidProb p x = 1 := by
  unfold iidProb
  rw [← Fintype.prod_sum (fun (_ : Fin S) (v : Fin m) => p v)]
  simp [hp1]

/-- two disjoint success events: the two failure probabilities sum to at least the overlap -/
lemma two_point {S : ℕ} {V : Type*} [MeasurableSpace V] (B : (Fin S → Fin m) → Measure V)
    (hB : ∀ x, IsProbabilityMeasure (B x)) (P₀ P₁ : (Fin S → Fin m) → ℝ)
    (hP₀ : ∀ x, 0 ≤ P₀ x) (hP₁ : ∀ x, 0 ≤ P₁ x) (hP₀1 : ∑ x, P₀ x = 1) (hP₁1 : ∑ x, P₁ x = 1)
    (G₀ G₁ : Set V) (hG₁ : MeasurableSet G₁) (hdisj : Disjoint G₀ G₁) :
    algSuccess P₀ B G₀ + algSuccess P₁ B G₁ ≤ 2 - ∑ x, min (P₀ x) (P₁ x) := by
  unfold algSuccess
  have hpt : ∀ x, P₀ x * (B x G₀).toReal + P₁ x * (B x G₁).toReal ≤
      P₀ x + P₁ x - min (P₀ x) (P₁ x) := by
    intro x
    have hsum : (B x G₀).toReal + (B x G₁).toReal ≤ 1 := by
      have h1 : B x G₀ + B x G₁ = B x (G₀ ∪ G₁) := (measure_union hdisj hG₁).symm
      have h2 : B x (G₀ ∪ G₁) ≤ 1 := prob_le_one
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]
      have := ENNReal.toReal_mono ENNReal.one_ne_top h2
      simpa using this
    have a0 : 0 ≤ (B x G₀).toReal := ENNReal.toReal_nonneg
    have a1 : 0 ≤ (B x G₁).toReal := ENNReal.toReal_nonneg
    rcases le_total (P₀ x) (P₁ x) with h | h
    · rw [min_eq_left h]; nlinarith [hP₀ x]
    · rw [min_eq_right h]; nlinarith [hP₁ x]
  calc ∑ x, P₀ x * (B x G₀).toReal + ∑ x, P₁ x * (B x G₁).toReal
      = ∑ x, (P₀ x * (B x G₀).toReal + P₁ x * (B x G₁).toReal) := Finset.sum_add_distrib.symm
    _ ≤ ∑ x, (P₀ x + P₁ x - min (P₀ x) (P₁ x)) := Finset.sum_le_sum fun x _ => hpt x
    _ = 2 - ∑ x, min (P₀ x) (P₁ x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hP₀1, hP₁1]; norm_num


/-! ### Assouad's lemma (finite form) -/

def dH {m' : ℕ} (τ σ : Fin m' → Bool) : ℕ := (Finset.univ.filter fun i => τ i ≠ σ i).card

lemma dH_eq {m' : ℕ} (τ σ : Fin m' → Bool) :
    (dH τ σ : ℝ) = ∑ i, (if τ i ≠ σ i then (1 : ℝ) else 0) := by
  unfold dH
  rw [Finset.card_filter]
  push_cast
  rfl

def flipAt {m' : ℕ} (σ : Fin m' → Bool) (i : Fin m') : Fin m' → Bool :=
  Function.update σ i (!σ i)

lemma flipAt_flipAt {m' : ℕ} (σ : Fin m' → Bool) (i : Fin m') : flipAt (flipAt σ i) i = σ := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

lemma flipAt_self {m' : ℕ} (σ : Fin m' → Bool) (i : Fin m') : flipAt σ i i = !σ i := by
  simp [flipAt]

lemma flipAt_ne {m' : ℕ} (σ : Fin m' → Bool) (i j : Fin m') (h : j ≠ i) : flipAt σ i j = σ j := by
  simp [flipAt, Function.update_of_ne h]

lemma assouad {m' : ℕ} {X : Type} [Fintype X] (P : (Fin m' → Bool) → X → ℝ)
    (hP : ∀ σ x, 0 ≤ P σ x) (π : X → (Fin m' → Bool) → ℝ) (hπ0 : ∀ x τ, 0 ≤ π x τ)
    (hπ1 : ∀ x, ∑ τ, π x τ = 1) (b : ℝ)
    (hb : ∀ σ i, b ≤ ∑ x, min (P σ x) (P (flipAt σ i) x)) :
    (m' : ℝ) * (2 ^ m' : ℝ) * b / 2 ≤ ∑ σ, ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ) := by
  classical
  set e : (Fin m' → Bool) → Fin m' → ℝ := fun σ i =>
    ∑ x, P σ x * ∑ τ, π x τ * (if τ i ≠ σ i then 1 else 0) with he
  have hdH : ∀ τ σ : Fin m' → Bool, (dH τ σ : ℝ) = ∑ i, (if τ i ≠ σ i then (1 : ℝ) else 0) := by
    intro τ σ
    unfold dH
    rw [Finset.card_filter]
    push_cast
    rfl
  have h1 : ∀ σ, ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ) = ∑ i, e σ i := by
    intro σ
    simp only [he]
    calc ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ)
        = ∑ x, ∑ i, P σ x * ∑ τ, π x τ * (if τ i ≠ σ i then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.mul_sum]
          congr 1
          simp only [hdH, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  have htot : ∑ σ, ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ) = ∑ i, ∑ σ, e σ i := by
    simp only [h1]
    exact Finset.sum_comm
  have hpair : ∀ i σ, b ≤ e σ i + e (flipAt σ i) i := by
    intro i σ
    refine le_trans (hb σ i) ?_
    simp only [he, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    set α := ∑ τ, π x τ * (if τ i ≠ σ i then (1 : ℝ) else 0)
    set β := ∑ τ, π x τ * (if τ i ≠ flipAt σ i i then (1 : ℝ) else 0)
    have hab : α + β = 1 := by
      rw [← hπ1 x, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro τ _
      have hf : flipAt σ i i = !σ i := by simp [flipAt]
      rw [hf]
      cases h1 : τ i <;> cases h2 : σ i <;> simp
    have ha0 : 0 ≤ α := Finset.sum_nonneg fun τ _ => mul_nonneg (hπ0 x τ) (by split_ifs <;> norm_num)
    have hb0 : 0 ≤ β := Finset.sum_nonneg fun τ _ => mul_nonneg (hπ0 x τ) (by split_ifs <;> norm_num)
    have h1 : min (P σ x) (P (flipAt σ i) x) * α ≤ P σ x * α :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) ha0
    have h2 : min (P σ x) (P (flipAt σ i) x) * β ≤ P (flipAt σ i) x * β :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hb0
    calc min (P σ x) (P (flipAt σ i) x) = min (P σ x) (P (flipAt σ i) x) * (α + β) := by
          rw [hab, mul_one]
      _ ≤ P σ x * α + P (flipAt σ i) x * β := by linarith
  have hi : ∀ i, (2 ^ m' : ℝ) * b / 2 ≤ ∑ σ, e σ i := by
    intro i
    have hflip : ∑ σ, e (flipAt σ i) i = ∑ σ, e σ i := by
      apply Finset.sum_nbij' (fun σ => flipAt σ i) (fun σ => flipAt σ i)
      · intro σ _; exact Finset.mem_univ _
      · intro σ _; exact Finset.mem_univ _
      · intro σ _; exact flipAt_flipAt σ i
      · intro σ _; exact flipAt_flipAt σ i
      · intro σ _; rfl
    have h2 : ∑ _σ : Fin m' → Bool, b ≤ ∑ σ, (e σ i + e (flipAt σ i) i) :=
      Finset.sum_le_sum fun σ _ => hpair i σ
    rw [Finset.sum_add_distrib, hflip, Finset.sum_const, Finset.card_univ] at h2
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  rw [htot]
  calc (m' : ℝ) * (2 ^ m' : ℝ) * b / 2 = ∑ _i : Fin m', (2 ^ m' : ℝ) * b / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ i, ∑ σ, e σ i := Finset.sum_le_sum fun i _ => hi i


/-! ### The two-point bound -/

lemma tv_triangle (u v w : Fin m → ℝ) : tvDist u w ≤ tvDist u v + tvDist v w := by
  unfold tvDist
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  calc |u i - w i| = |(u i - v i) + (v i - w i)| := by ring_nf
    _ ≤ |u i - v i| + |v i - w i| := abs_add_le _ _

lemma tv_symm (u v : Fin m → ℝ) : tvDist u v = tvDist v u := by
  unfold tvDist
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

lemma measurable_tvball (q : Fin m → ℝ) (ε : ℝ) : MeasurableSet {v : Fin m → ℝ | tvDist v q ≤ ε} := by
  have hc : Continuous fun v : Fin m → ℝ => tvDist v q := by
    unfold tvDist
    apply Continuous.div_const
    apply continuous_finset_sum
    intro i _
    exact (continuous_apply i |>.sub continuous_const).abs
  exact measurableSet_le hc.measurable measurable_const

lemma exp_le_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h2]
  have hpos : 0 < 1 + 2 * x := by linarith
  calc (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - x := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith

lemma sum_two {f : Fin m → ℝ} (hm : 2 ≤ m) (hf : ∀ i : Fin m, 2 ≤ i.val → f i = 0) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  apply Finset.sum_eq_add_of_mem
  · exact Finset.mem_univ _
  · exact Finset.mem_univ _
  · intro h; simp [Fin.ext_iff] at h
  · intro c _ hc
    apply hf
    by_contra h
    push Not at h
    have : c.val = 0 ∨ c.val = 1 := by omega
    rcases this with h0 | h1
    · exact hc.1 (Fin.ext h0)
    · exact hc.2 (Fin.ext h1)

set_option maxHeartbeats 1000000 in
/-- two-point lower bounds for an i.i.d. learner -/
lemma lb_two (hm : 2 ≤ m) (K : ℕ) (ε η : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hη : 0 < η)
    (hη4 : η ≤ 1 / 4) (hK : 4 / ε ≤ K) {S : ℕ} (B : (Fin S → Fin m) → Measure (Fin m → ℝ))
    (hB : ∀ x, IsProbabilityMeasure (B x))
    (hlearn : ∀ cnt : Fin m → ℕ, ∑ i, cnt i = K →
      1 - η ≤ algSuccess (iidProb (fun i => (cnt i : ℝ) / K)) B
        {v | tvDist v (fun i => (cnt i : ℝ) / K) ≤ ε}) :
    1 ≤ 64 * ε ^ 2 * S ∧ Real.log (1 / (4 * η)) ≤ 32 * ε ^ 2 * S := by
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have hK1 : 4 ≤ (K : ℝ) * ε := by rwa [div_le_iff₀ hε] at hK
  set j := ⌈(K : ℝ) * (1 + 3 * ε) / 2⌉₊ with hj
  have hj1 : (K : ℝ) * (1 + 3 * ε) / 2 ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < (K : ℝ) * (1 + 3 * ε) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hjK : j ≤ K := by
    have : (j : ℝ) ≤ K := by nlinarith
    exact_mod_cast this
  set γ := (2 * (j : ℝ) - K) / K with hγ
  have hγ1 : 3 * ε ≤ γ := by rw [hγ, le_div_iff₀ hKpos]; nlinarith
  have hγ2 : γ ≤ 4 * ε := by rw [hγ, div_le_iff₀ hKpos]; nlinarith
  have hγ0 : 0 < γ := by linarith
  -- the two count vectors
  set c₀ : Fin m → ℕ := fun i => if i.val = 0 then j else if i.val = 1 then K - j else 0 with hc₀
  set c₁ : Fin m → ℕ := fun i => if i.val = 0 then K - j else if i.val = 1 then j else 0 with hc₁
  have hsum₀ : ∑ i, c₀ i = K := by
    have h := sum_two (f := fun i => (c₀ i : ℝ)) hm (fun i hi => by
      simp only [hc₀]; rw [if_neg (by omega), if_neg (by omega)]; simp)
    simp only [hc₀, if_true, show (1 : ℕ) ≠ 0 by norm_num, if_false] at h
    have : ((∑ i, c₀ i : ℕ) : ℝ) = K := by push_cast; rw [h]; push_cast [Nat.cast_sub hjK]; ring
    exact_mod_cast this
  have hsum₁ : ∑ i, c₁ i = K := by
    have h := sum_two (f := fun i => (c₁ i : ℝ)) hm (fun i hi => by
      simp only [hc₁]; rw [if_neg (by omega), if_neg (by omega)]; simp)
    simp only [hc₁, if_true, show (1 : ℕ) ≠ 0 by norm_num, if_false] at h
    have : ((∑ i, c₁ i : ℕ) : ℝ) = K := by push_cast; rw [h]; push_cast [Nat.cast_sub hjK]; ring
    exact_mod_cast this
  set q₀ : Fin m → ℝ := fun i => (c₀ i : ℝ) / K
  set q₁ : Fin m → ℝ := fun i => (c₁ i : ℝ) / K
  have hq₀ : ∀ i, 0 ≤ q₀ i := fun i => by positivity
  have hq₁ : ∀ i, 0 ≤ q₁ i := fun i => by positivity
  have hq₀1 : ∑ i, q₀ i = 1 := by
    simp only [q₀]; rw [← Finset.sum_div]; push_cast [← Nat.cast_sum]
    rw [show ((∑ i, c₀ i : ℕ) : ℝ) = ∑ i, (c₀ i : ℝ) by push_cast; rfl]
    rw [← Nat.cast_sum, hsum₀, div_self hKpos.ne']
  have hq₁1 : ∑ i, q₁ i = 1 := by
    simp only [q₁]; rw [← Finset.sum_div]
    rw [← Nat.cast_sum, hsum₁, div_self hKpos.ne']
  -- values at the two atoms
  have hKj : ((K - j : ℕ) : ℝ) = K - j := Nat.cast_sub hjK
  -- separation
  have htv : tvDist q₀ q₁ = γ := by
    unfold tvDist
    rw [sum_two hm (fun i hi => by
      simp only [q₀, q₁, hc₀, hc₁]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]; simp)]
    simp only [q₀, q₁, hc₀, hc₁, if_true, show (1 : ℕ) ≠ 0 by norm_num, if_false, hKj]
    have e1 : (j : ℝ) / K - (K - j) / K = γ := by rw [hγ]; field_simp; ring
    have e2 : ((K : ℝ) - j) / K - j / K = -γ := by rw [hγ]; field_simp; ring
    rw [e1, e2, abs_neg, abs_of_pos hγ0]; ring
  have hdisj : Disjoint {v : Fin m → ℝ | tvDist v q₀ ≤ ε} {v | tvDist v q₁ ≤ ε} := by
    rw [Set.disjoint_left]
    intro v hv0 hv1
    simp only [Set.mem_setOf_eq] at hv0 hv1
    have := tv_triangle q₀ v q₁
    rw [tv_symm q₀ v, htv] at this
    linarith
  -- overlap of the sample laws
  have hP₀ := iid_nonneg (S := S) q₀ hq₀
  have hP₁ := iid_nonneg (S := S) q₁ hq₁
  have htp := two_point B hB (iidProb q₀) (iidProb q₁) hP₀ hP₁ (iid_sum q₀ hq₀1) (iid_sum q₁ hq₁1)
    _ _ (measurable_tvball q₁ ε) hdisj
  have hs₀ := hlearn c₀ hsum₀
  have hs₁ := hlearn c₁ hsum₁
  have hmin : ∑ x : Fin S → Fin m, min (iidProb q₀ x) (iidProb q₁ x) ≤ 2 * η := by linarith
  -- the Bhattacharyya coefficient
  have hbc : bc q₀ q₁ ^ 2 = 1 - γ ^ 2 := by
    unfold bc
    rw [sum_two hm (fun i hi => by
      simp only [q₀, q₁, hc₀, hc₁]; rw [if_neg (by omega), if_neg (by omega)]; simp)]
    simp only [q₀, q₁, hc₀, hc₁, if_true, show (1 : ℕ) ≠ 0 by norm_num, if_false, hKj]
    have hx : 0 ≤ (j : ℝ) / K * ((K - j) / K) := by
      apply mul_nonneg (by positivity)
      apply div_nonneg _ hKpos.le
      have : (j : ℝ) ≤ K := by exact_mod_cast hjK
      linarith
    rw [show ((K : ℝ) - j) / K * (j / K) = (j : ℝ) / K * ((K - j) / K) by ring, ← two_mul,
      mul_pow, Real.sq_sqrt hx, hγ]
    field_simp
    ring
  have hbcS : bc (iidProb (S := S) q₀) (iidProb q₁) ^ 2 = (1 - γ ^ 2) ^ S := by
    rw [bc_iid q₀ q₁ hq₀ hq₁, ← pow_mul, mul_comm, pow_mul, hbc]
  have hγsq : γ ^ 2 ≤ 1 / 4 := by nlinarith
  constructor
  · have h1 := min_ge_tv _ _ hP₀ hP₁ (iid_sum q₀ hq₀1) (iid_sum q₁ hq₁1)
    rw [hbcS] at h1
    have h2 : 1 / 2 ≤ Real.sqrt (1 - (1 - γ ^ 2) ^ S) := by linarith
    have h3 : 1 / 4 ≤ 1 - (1 - γ ^ 2) ^ S := by
      have hX1 : (1 - γ ^ 2) ^ S ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
      have h4 := pow_le_pow_left₀ (by norm_num) h2 2
      rw [Real.sq_sqrt (by linarith)] at h4
      linarith
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -γ ^ 2 by nlinarith) S
    rw [← sub_eq_add_neg] at hbern
    have h5 : (S : ℝ) * γ ^ 2 ≥ 1 / 4 := by
      have : (S : ℝ) * -γ ^ 2 = -((S : ℝ) * γ ^ 2) := by ring
      rw [this] at hbern
      linarith
    have h6 : γ ^ 2 ≤ 16 * ε ^ 2 := by nlinarith
    have h7 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    have h8 : (S : ℝ) * γ ^ 2 ≤ S * (16 * ε ^ 2) := mul_le_mul_of_nonneg_left h6 h7
    linarith
  · have h1 := min_ge_bc _ _ hP₀ hP₁ (iid_sum q₀ hq₀1) (iid_sum q₁ hq₁1)
    rw [hbcS] at h1
    have h2 : (1 - γ ^ 2) ^ S ≤ 4 * η := by linarith
    have h3 : Real.exp (-2 * γ ^ 2 * S) ≤ (1 - γ ^ 2) ^ S := by
      rw [show -2 * γ ^ 2 * (S : ℝ) = (S : ℝ) * (-2 * γ ^ 2) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_one_sub _ (sq_nonneg _) (by linarith)) S
    have h4 : -2 * γ ^ 2 * S ≤ Real.log (4 * η) := by
      rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
      linarith
    have h5 : Real.log (1 / (4 * η)) = - Real.log (4 * η) := by
      rw [one_div, Real.log_inv]
    rw [h5]
    have h6 : γ ^ 2 ≤ 16 * ε ^ 2 := by nlinarith
    have h7 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    have h8 : γ ^ 2 * (S : ℝ) ≤ 16 * ε ^ 2 * S := mul_le_mul_of_nonneg_right h6 h7
    have h9 : -2 * γ ^ 2 * (S : ℝ) = -2 * (γ ^ 2 * S) := by ring
    rw [h9] at h4
    linarith


/-! ### The hypercube family -/

section cube

variable (m' : ℕ) (hm' : 2 * m' + 1 ≤ m)
include hm'

def fstI (i : Fin m') : Fin m := ⟨i.val, by omega⟩
def sndI (i : Fin m') : Fin m := ⟨m' + i.val, by omega⟩
def remI : Fin m := ⟨m - 1, by omega⟩

/-- the embedding of the structured index set -/
def emb : (Fin m' ⊕ Fin m') ⊕ Unit → Fin m
  | Sum.inl (Sum.inl i) => fstI m' hm' i
  | Sum.inl (Sum.inr i) => sndI m' hm' i
  | Sum.inr _ => remI m' hm'

lemma emb_inj : Function.Injective (emb m' hm') := by
  intro a b h
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp only [emb, fstI, sndI, remI, Fin.ext_iff] at h <;>
    first
    | rfl
    | (congr 2; exact Fin.ext (by omega))
    | (exfalso; omega)
    | (congr 1)

lemma sum_decomp (f : Fin m → ℝ) (hf : ∀ j, j ∉ Finset.univ.image (emb m' hm') → f j = 0) :
    ∑ j, f j = ∑ i, (f (fstI m' hm' i) + f (sndI m' hm' i)) + f (remI m' hm') := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (emb m' hm')))
    (fun j _ hj => hf j hj)]
  rw [Finset.sum_image (fun a _ b _ h => emb_inj m' hm' h)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp [emb]

lemma sum_decomp_le (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ i, (f (fstI m' hm' i) + f (sndI m' hm' i)) ≤ ∑ j, f j := by
  have h1 : ∑ j ∈ Finset.univ.image (emb m' hm'), f j ≤ ∑ j, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hf j)
  rw [Finset.sum_image (fun a _ b _ h => emb_inj m' hm' h)] at h1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  simp only [emb, Finset.univ_unique, Finset.sum_singleton] at h1
  rw [Finset.sum_add_distrib]
  linarith [hf (remI m' hm')]

lemma not_mem_image (j : Fin m) (hj : j ∉ Finset.univ.image (emb m' hm')) :
    ¬ j.val < 2 * m' ∧ j.val ≠ m - 1 := by
  constructor
  · intro h
    apply hj
    rw [Finset.mem_image]
    by_cases h1 : j.val < m'
    · exact ⟨Sum.inl (Sum.inl ⟨j.val, h1⟩), Finset.mem_univ _, by simp [emb, fstI]⟩
    · exact ⟨Sum.inl (Sum.inr ⟨j.val - m', by omega⟩), Finset.mem_univ _,
        by simp only [emb, sndI, Fin.ext_iff]; omega⟩
  · intro h
    apply hj
    rw [Finset.mem_image]
    exact ⟨Sum.inr (), Finset.mem_univ _, by simp only [emb, remI, Fin.ext_iff]; omega⟩

/-- the count vectors of the hypercube family -/
def cubeCnt (A D K : ℕ) (σ : Fin m' → Bool) (j : Fin m) : ℕ :=
  if h : j.val < m' then (if σ ⟨j.val, h⟩ then A + D else A - D)
  else if h2 : j.val < 2 * m' then (if σ ⟨j.val - m', by omega⟩ then A - D else A + D)
  else if j.val = m - 1 then K - 2 * A * m' else 0

lemma cubeCnt_fst (A D K : ℕ) (σ : Fin m' → Bool) (i : Fin m') :
    cubeCnt m' A D K σ (fstI m' hm' i) = if σ i then A + D else A - D := by
  unfold cubeCnt
  rw [dif_pos (show (fstI m' hm' i).val < m' from i.2)]
  rfl

lemma cubeCnt_snd (A D K : ℕ) (σ : Fin m' → Bool) (i : Fin m') :
    cubeCnt m' A D K σ (sndI m' hm' i) = if σ i then A - D else A + D := by
  have h1 : ¬ ((sndI m' hm' i).val < m') := by simp only [sndI]; omega
  have h2 : (sndI m' hm' i).val < 2 * m' := by simp only [sndI]; omega
  unfold cubeCnt
  rw [dif_neg h1, dif_pos h2]
  have e : (⟨(sndI m' hm' i).val - m', by omega⟩ : Fin m') = i := by
    apply Fin.ext
    show m' + i.val - m' = i.val
    omega
  simp only [e]

lemma cubeCnt_rem (A D K : ℕ) (σ : Fin m' → Bool) :
    cubeCnt m' A D K σ (remI m' hm') = K - 2 * A * m' := by
  have h1 : ¬ (m - 1 < m') := by omega
  have h2 : ¬ (m - 1 < 2 * m') := by omega
  simp [cubeCnt, remI, h1, h2]

lemma cubeCnt_off (A D K : ℕ) (σ : Fin m' → Bool) (j : Fin m)
    (hj : j ∉ Finset.univ.image (emb m' hm')) : cubeCnt m' A D K σ j = 0 := by
  obtain ⟨h1, h2⟩ := not_mem_image m' hm' j hj
  have h3 : ¬ j.val < m' := by omega
  simp [cubeCnt, h1, h2, h3]

lemma cubeCnt_sum (A D K : ℕ) (hDA : D ≤ A) (hAK : 2 * A * m' ≤ K) (σ : Fin m' → Bool) :
    ∑ j : Fin m, cubeCnt m' A D K σ j = K := by
  have h := sum_decomp m' hm' (fun j => (cubeCnt m' A D K σ j : ℝ))
    (fun j hj => by simp [cubeCnt_off m' hm' A D K σ j hj])
  simp only [cubeCnt_fst m' hm', cubeCnt_snd m' hm', cubeCnt_rem m' hm'] at h
  have hpair : ∀ i : Fin m', ((if σ i then A + D else A - D : ℕ) : ℝ) +
      ((if σ i then A - D else A + D : ℕ) : ℝ) = 2 * A := by
    intro i
    split_ifs <;> push_cast [Nat.cast_sub hDA] <;> ring
  simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have : ((∑ j : Fin m, cubeCnt m' A D K σ j : ℕ) : ℝ) = K := by
    push_cast
    rw [h, Nat.cast_sub hAK]
    push_cast
    ring
  exact_mod_cast this


/-- the hypercube distributions -/
noncomputable def cubeQ (A D K : ℕ) (σ : Fin m' → Bool) (j : Fin m) : ℝ :=
  (cubeCnt m' A D K σ j : ℝ) / K

lemma bc_cube (A D K : ℕ) (hDA : D ≤ A) (hA : 0 < A) (hAK : 2 * A * m' ≤ K) (hK : 0 < K)
    (σ : Fin m' → Bool) (i₀ : Fin m') :
    1 - 2 * (D : ℝ) ^ 2 / (K * A) ≤
      bc (cubeQ (m := m) m' A D K σ) (cubeQ (m := m) m' A D K (flipAt σ i₀)) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hDAR : (D : ℝ) ≤ A := by exact_mod_cast hDA
  have hcast : ((A - D : ℕ) : ℝ) = A - D := Nat.cast_sub hDA
  set s := Real.sqrt (((A : ℝ) + D) * (A - D)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (A : ℝ) ^ 2 - D ^ 2 := by
    rw [hs, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]; ring
  unfold bc
  rw [sum_decomp m' hm' (fun j => Real.sqrt (cubeQ m' A D K σ j * cubeQ m' A D K (flipAt σ i₀) j))
    (fun j hj => by simp [cubeQ, cubeCnt_off m' hm' A D K σ j hj])]
  have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x * x) = x := fun x hx => Real.sqrt_mul_self hx
  have hpair : ∀ i : Fin m',
      Real.sqrt (cubeQ m' A D K σ (fstI m' hm' i) * cubeQ m' A D K (flipAt σ i₀) (fstI m' hm' i)) +
      Real.sqrt (cubeQ m' A D K σ (sndI m' hm' i) * cubeQ m' A D K (flipAt σ i₀) (sndI m' hm' i)) =
      if i = i₀ then 2 * s / K else 2 * A / K := by
    intro i
    simp only [cubeQ, cubeCnt_fst m' hm', cubeCnt_snd m' hm']
    by_cases hi : i = i₀
    · rw [if_pos hi, hi, flipAt_self]
      have e : ∀ a b : ℝ, Real.sqrt (a / K * (b / K)) = Real.sqrt (a * b) / K := by
        intro a b
        rw [show a / K * (b / K) = (a * b) / (K : ℝ) ^ 2 by ring, Real.sqrt_div' _ (by positivity),
          Real.sqrt_sq hKR.le]
      have hs' : Real.sqrt (((A : ℝ) - D) * (A + D)) = s := by rw [hs, mul_comm]
      cases hσ : σ i₀
      · simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true]
        push_cast [hcast]
        rw [e, e, hs', ← hs]; ring
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
        push_cast [hcast]
        rw [e, e, hs', ← hs]; ring
    · rw [if_neg hi, flipAt_ne σ i₀ i hi]
      rw [hsq _ (by positivity), hsq _ (by positivity)]
      split_ifs <;> push_cast [hcast] <;> field_simp <;> ring
  simp only [hpair]
  simp only [cubeQ, cubeCnt_rem m' hm']
  rw [hsq _ (by positivity)]
  have hsplit : ∑ i : Fin m', (if i = i₀ then 2 * s / K else 2 * (A : ℝ) / K) =
      m' * (2 * A / K) - (2 * A / K - 2 * s / K) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), if_pos rfl]
    rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm1 : 1 ≤ m' := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i₀.elim0)
    push_cast [Nat.cast_sub hm1]
    ring
  rw [hsplit]
  have hR : ((K - 2 * A * m' : ℕ) : ℝ) = K - 2 * A * m' := by
    rw [Nat.cast_sub hAK]; push_cast; ring
  rw [hR]
  have hgap : (A : ℝ) - s ≤ D ^ 2 / A := by
    rw [le_div_iff₀ hAR]
    have : ((A : ℝ) - s) * (A + s) = D ^ 2 := by nlinarith [hs2]
    nlinarith
  have hfin : 2 * ((A : ℝ) - s) / K ≤ 2 * D ^ 2 / (K * A) := by
    rw [div_le_div_iff₀ hKR (by positivity)]
    have := mul_le_mul_of_nonneg_left hgap (show (0 : ℝ) ≤ 2 * K * A by positivity)
    rw [show 2 * (K : ℝ) * A * (D ^ 2 / A) = 2 * D ^ 2 * K by field_simp] at this
    nlinarith
  have e1 : (m' : ℝ) * (2 * A / K) - (2 * A / K - 2 * s / K) + (K - 2 * A * m') / K =
      1 - 2 * (A - s) / K := by field_simp; ring
  rw [e1]
  linarith


/-- the sign pattern read off an estimate -/
noncomputable def sig (v : Fin m → ℝ) : Fin m' → Bool := fun i => decide (v (sndI m' hm' i) ≤ v (fstI m' hm' i))

lemma wrong_count (A D K : ℕ) (hDA : D ≤ A) (hK : 0 < K) (σ : Fin m' → Bool) (v : Fin m → ℝ)
    (ε : ℝ) (hv : tvDist v (cubeQ (m := m) m' A D K σ) ≤ ε) :
    (dH (sig m' hm' v) σ : ℝ) * (2 * D / K) ≤ 2 * ε := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hcast : ((A - D : ℕ) : ℝ) = A - D := Nat.cast_sub hDA
  have h1 : ∑ j, |v j - cubeQ m' A D K σ j| ≤ 2 * ε := by
    unfold tvDist at hv; linarith
  have h2 := sum_decomp_le m' hm' (fun j => |v j - cubeQ m' A D K σ j|) (fun j => abs_nonneg _)
  have hpt : ∀ i, (if sig m' hm' v i ≠ σ i then (1 : ℝ) else 0) * (2 * D / K) ≤
      |v (fstI m' hm' i) - cubeQ m' A D K σ (fstI m' hm' i)| +
        |v (sndI m' hm' i) - cubeQ m' A D K σ (sndI m' hm' i)| := by
    intro i
    by_cases hw : sig m' hm' v i ≠ σ i
    · rw [if_pos hw, one_mul]
      simp only [cubeQ, cubeCnt_fst m' hm', cubeCnt_snd m' hm']
      have e1 : 2 * (D : ℝ) / K = ((A : ℝ) + D) / K - (A - D) / K := by field_simp; ring
      cases hσ : σ i
      · have hs : sig m' hm' v i = true := by rw [hσ] at hw; simpa using hw
        have hle : v (sndI m' hm' i) ≤ v (fstI m' hm' i) := by simpa [sig] using hs
        simp only [Bool.false_eq_true, if_false]
        push_cast [hcast]
        rw [e1]
        have := le_abs_self (v (fstI m' hm' i) - ((A : ℝ) - D) / K)
        have := neg_abs_le (v (sndI m' hm' i) - ((A : ℝ) + D) / K)
        linarith
      · have hs : sig m' hm' v i = false := by rw [hσ] at hw; simpa using hw
        have hlt : ¬ v (sndI m' hm' i) ≤ v (fstI m' hm' i) := by simpa [sig] using hs
        push Not at hlt
        simp only [if_true]
        push_cast [hcast]
        rw [e1]
        have := neg_abs_le (v (fstI m' hm' i) - ((A : ℝ) + D) / K)
        have := le_abs_self (v (sndI m' hm' i) - ((A : ℝ) - D) / K)
        linarith
    · rw [if_neg hw, zero_mul]; positivity
  rw [dH_eq, Finset.sum_mul]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i]

/-- the level sets of the sign pattern -/
def lev (τ : Fin m' → Bool) : Set (Fin m → ℝ) := {v | sig m' hm' v = τ}

lemma lev_meas (τ : Fin m' → Bool) : MeasurableSet (lev m' hm' τ) := by
  have : lev m' hm' τ = ⋂ i, {v : Fin m → ℝ | sig m' hm' v i = τ i} := by
    ext v; simp [lev, funext_iff]
  rw [this]
  apply MeasurableSet.iInter
  intro i
  cases hτ : τ i
  · have : {v : Fin m → ℝ | sig m' hm' v i = false} = {v | v (sndI m' hm' i) ≤ v (fstI m' hm' i)}ᶜ := by
      ext v; simp [sig]
    rw [this]
    exact (measurableSet_le (continuous_apply (sndI m' hm' i)).measurable
      (continuous_apply (fstI m' hm' i)).measurable).compl
  · have : {v : Fin m → ℝ | sig m' hm' v i = true} = {v | v (sndI m' hm' i) ≤ v (fstI m' hm' i)} := by
      ext v; simp [sig]
    rw [this]
    exact measurableSet_le (continuous_apply (sndI m' hm' i)).measurable
      (continuous_apply (fstI m' hm' i)).measurable

lemma lev_sum (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] :
    ∑ τ, (μ (lev m' hm' τ)).toReal = 1 := by
  have hU : (⋃ τ ∈ (Finset.univ : Finset (Fin m' → Bool)), lev m' hm' τ) = Set.univ := by
    ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨sig m' hm' v, Finset.mem_univ _, rfl⟩
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m' → Bool))) (lev m' hm') := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro v hva hvb
    exact hab (hva.symm.trans hvb)
  have := measure_biUnion_finset hd (fun τ _ => lev_meas m' hm' τ) (μ := μ)
  rw [hU, measure_univ] at this
  rw [← ENNReal.toReal_sum (fun τ _ => measure_ne_top _ _), ← this, ENNReal.toReal_one]


lemma cubeQ_nonneg (A D K : ℕ) (σ : Fin m' → Bool) (j : Fin m) : 0 ≤ cubeQ m' A D K σ j := by
  unfold cubeQ; positivity

lemma cubeQ_sum (A D K : ℕ) (hDA : D ≤ A) (hAK : 2 * A * m' ≤ K) (hK : 0 < K) (σ : Fin m' → Bool) :
    ∑ j : Fin m, cubeQ m' A D K σ j = 1 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  unfold cubeQ
  rw [← Finset.sum_div, ← Nat.cast_sum, cubeCnt_sum m' hm' A D K hDA hAK σ, div_self hKR.ne']

set_option maxHeartbeats 1000000 in
lemma lb_cube (A D K : ℕ) (hDA : D ≤ A) (hA : 0 < A) (hD : 0 < D) (hAK : 2 * A * m' ≤ K)
    (hK : 0 < K) (hm1 : 1 ≤ m') (ε η : ℝ) (hε : 0 < ε) (hη : η ≤ 1 / 4)
    (hr : ε * K / D ≤ 3 * m' / 10) {S : ℕ} (B : (Fin S → Fin m) → Measure (Fin m → ℝ))
    (hB : ∀ x, IsProbabilityMeasure (B x))
    (hlearn : ∀ σ : Fin m' → Bool, 1 - η ≤ algSuccess (iidProb (cubeQ m' A D K σ)) B
      {v | tvDist v (cubeQ m' A D K σ) ≤ ε}) :
    (K : ℝ) * A ≤ 1600 * S * D ^ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDAR : (D : ℝ) ≤ A := by exact_mod_cast hDA
  have hm1R : (1 : ℝ) ≤ m' := by exact_mod_cast hm1
  have hAKR : 2 * (A : ℝ) * m' ≤ K := by exact_mod_cast hAK
  set t := 4 * (S : ℝ) * D ^ 2 / (K * A) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 / 400 := by
    rw [ht, div_lt_iff₀ (by positivity)]; linarith
  have hsq : Real.sqrt t < 1 / 20 := by
    rw [show (1 : ℝ) / 20 = Real.sqrt (1 / 400) by
      rw [show (1 : ℝ) / 400 = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt ht0 ht1
  set b := 1 - Real.sqrt t with hb
  set P : (Fin m' → Bool) → (Fin S → Fin m) → ℝ := fun σ => iidProb (cubeQ m' A D K σ) with hP
  have hP0 : ∀ σ x, 0 ≤ P σ x := fun σ x => iid_nonneg _ (cubeQ_nonneg m' hm' A D K σ) x
  have hP1 : ∀ σ, ∑ x, P σ x = 1 := fun σ => iid_sum _ (cubeQ_sum m' hm' A D K hDA hAK hK σ)
  set π : (Fin S → Fin m) → (Fin m' → Bool) → ℝ := fun x τ => (B x (lev m' hm' τ)).toReal with hπ
  have hπ0 : ∀ x τ, 0 ≤ π x τ := fun x τ => ENNReal.toReal_nonneg
  have hπ1 : ∀ x, ∑ τ, π x τ = 1 := fun x => lev_sum m' hm' (B x)
  -- the overlap of neighbouring laws
  have hbnd : ∀ σ i, b ≤ ∑ x, min (P σ x) (P (flipAt σ i) x) := by
    intro σ i
    have h1 := min_ge_tv (P σ) (P (flipAt σ i)) (hP0 σ) (hP0 _) (hP1 σ) (hP1 _)
    have hbc := bc_cube m' hm' A D K hDA hA hAK hK σ i
    set u := 2 * (D : ℝ) ^ 2 / (K * A) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by
      rw [hu, div_le_iff₀ (by positivity)]
      have : (D : ℝ) ^ 2 ≤ A * A := by nlinarith
      have h2A : 2 * (A : ℝ) ≤ K := by nlinarith
      nlinarith
    have hbc0 : 0 ≤ 1 - u := by linarith
    have hbc2 : 1 - 2 * u ≤ bc (cubeQ (m := m) m' A D K σ) (cubeQ m' A D K (flipAt σ i)) ^ 2 := by
      have := pow_le_pow_left₀ hbc0 hbc 2
      nlinarith
    have hbcP : bc (P σ) (P (flipAt σ i)) ^ 2 =
        (bc (cubeQ (m := m) m' A D K σ) (cubeQ m' A D K (flipAt σ i)) ^ 2) ^ S := by
      simp only [hP]
      rw [bc_iid _ _ (cubeQ_nonneg m' hm' A D K σ) (cubeQ_nonneg m' hm' A D K _), ← pow_mul,
        ← pow_mul, mul_comm]
    have hpow : 1 - t ≤ bc (P σ) (P (flipAt σ i)) ^ 2 := by
      rw [hbcP]
      have h4 : t = (S : ℝ) * (2 * u) := by rw [ht, hu]; field_simp; ring
      have hnn : 0 ≤ (bc (cubeQ (m := m) m' A D K σ) (cubeQ m' A D K (flipAt σ i)) ^ 2) ^ S :=
        pow_nonneg (sq_nonneg _) S
      rcases le_or_gt (1 - 2 * u) 0 with hneg | hposu
      · rcases Nat.eq_zero_or_pos S with hS0 | hSpos
        · rw [hS0] at h4 ⊢; simp at h4; rw [h4, pow_zero]; norm_num
        · have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hSpos
          have : 2 * u ≤ (S : ℝ) * (2 * u) := by nlinarith
          linarith
      · have h2 : (1 - 2 * u) ^ S ≤ (bc (cubeQ (m := m) m' A D K σ) (cubeQ m' A D K (flipAt σ i)) ^ 2) ^ S :=
          pow_le_pow_left₀ hposu.le hbc2 S
        have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * u) by linarith) S
        rw [← sub_eq_add_neg] at h3
        have h5 : (S : ℝ) * -(2 * u) = -((S : ℝ) * (2 * u)) := by ring
        rw [h5] at h3
        linarith
    have h6 : Real.sqrt (1 - bc (P σ) (P (flipAt σ i)) ^ 2) ≤ Real.sqrt t :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hass := assouad P hP0 π hπ0 hπ1 b hbnd
  -- the upper bound from the learning guarantee
  set r := ε * K / D with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hup : ∀ σ : Fin m' → Bool, ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ) ≤
      m' - (m' - r) * (1 - η) := by
    intro σ
    set G := {v : Fin m → ℝ | tvDist v (cubeQ m' A D K σ) ≤ ε}
    set ball := (Finset.univ : Finset (Fin m' → Bool)).filter (fun τ => (dH τ σ : ℝ) ≤ r)
    have hx : ∀ x, ∑ τ, π x τ * (dH τ σ : ℝ) ≤ m' - (m' - r) * (B x G).toReal := by
      intro x
      have hG : B x G ≤ ∑ τ ∈ ball, B x (lev m' hm' τ) := by
        refine le_trans (measure_mono ?_) (measure_biUnion_finset_le ball _)
        intro v hv
        simp only [Set.mem_iUnion]
        refine ⟨sig m' hm' v, ?_, rfl⟩
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
        have := wrong_count m' hm' A D K hDA hK σ v ε hv
        rw [hrdef, le_div_iff₀ hDR]
        have e : (dH (sig m' hm' v) σ : ℝ) * (2 * D / K) = 2 * ((dH (sig m' hm' v) σ : ℝ) * D) / K := by
          ring
        rw [e, div_le_iff₀ hKR] at this
        linarith
      have hGr : (B x G).toReal ≤ ∑ τ ∈ ball, π x τ := by
        rw [← ENNReal.toReal_sum (fun τ _ => measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun τ _ => measure_ne_top _ _) hG
      have hsplit : ∑ τ, π x τ * (dH τ σ : ℝ) ≤ r * ∑ τ ∈ ball, π x τ + m' * ∑ τ ∈ Finset.univ \ ball, π x τ := by
        rw [← Finset.sum_sdiff (Finset.subset_univ ball), add_comm, Finset.mul_sum, Finset.mul_sum]
        apply add_le_add
        · apply Finset.sum_le_sum
          intro τ hτ
          simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hτ (hπ0 x τ)
        · apply Finset.sum_le_sum
          intro τ _
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_right _ (hπ0 x τ)
          have : dH τ σ ≤ m' := by
            unfold dH
            calc (Finset.univ.filter fun i => τ i ≠ σ i).card ≤ Finset.univ.card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = m' := by simp
          exact_mod_cast this
      have htot : ∑ τ ∈ ball, π x τ + ∑ τ ∈ Finset.univ \ ball, π x τ = 1 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ ball), hπ1 x]
      have hmr : 0 ≤ (m' : ℝ) - r := by linarith
      have := mul_le_mul_of_nonneg_left hGr hmr
      nlinarith
    calc ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ)
        ≤ ∑ x, P σ x * (m' - (m' - r) * (B x G).toReal) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hP0 σ x)
      _ = m' - (m' - r) * algSuccess (iidProb (cubeQ m' A D K σ)) B G := by
          unfold algSuccess
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1 σ, one_mul]
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          simp only [hP]
          ring
      _ ≤ m' - (m' - r) * (1 - η) := by
          have hmr : 0 ≤ (m' : ℝ) - r := by linarith
          have := mul_le_mul_of_nonneg_left (hlearn σ) hmr
          linarith
  have hsum : ∑ σ, ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ) ≤
      (2 ^ m' : ℝ) * (m' - (m' - r) * (1 - η)) := by
    calc ∑ σ, ∑ x, P σ x * ∑ τ, π x τ * (dH τ σ : ℝ)
        ≤ ∑ _σ : Fin m' → Bool, ((m' : ℝ) - (m' - r) * (1 - η)) := Finset.sum_le_sum fun σ _ => hup σ
      _ = (2 ^ m' : ℝ) * (m' - (m' - r) * (1 - η)) := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have h2m : (0 : ℝ) < 2 ^ m' := by positivity
  have hfin : (m' : ℝ) * b / 2 ≤ m' - (m' - r) * (1 - η) := by
    have := le_trans hass hsum
    have e : (m' : ℝ) * (2 ^ m' : ℝ) * b / 2 = (2 ^ m' : ℝ) * ((m' : ℝ) * b / 2) := by ring
    rw [e] at this
    exact le_of_mul_le_mul_left this h2m
  have hb19 : 19 / 20 < b := by rw [hb]; linarith
  nlinarith

end cube

end C3T

set_option maxHeartbeats 4000000 in
open L6T C3T MeasureTheory in
theorem solution :
    ∃ C₀ c₀ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧
    ∀ (ε δ : ℝ) (m K n : ℕ) (bin : (Fin n → Bool) → Fin m),
      0 < ε → ε ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → 2 ≤ m →
      C₀ * ((m : ℝ) ^ 2 + Real.log (1 / δ) ^ 2) / (ε ^ 4 * δ) ≤ K →
      Real.logb 2 ((m : ℝ) * K) ≤ n → IsBalancedBins bin →
      ∀ (S : ℕ) (alg : (Fin S → (Fin n → Bool)) → Measure (Fin m → ℝ)),
        (∀ y, IsProbabilityMeasure (alg y)) →
        (∀ cnt : Fin m → ℕ, ∑ i, cnt i = K →
          1 - δ ≤ algSuccess (subsetProb K bin cnt) alg
            {v | tvDist v (fun i => (cnt i : ℝ) / K) ≤ ε}) →
        c₀ * ((m : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ S := by
  refine ⟨1000000, 1 / 500000, by norm_num, by norm_num, ?_⟩
  intro ε δ m K n bin hε hε8 hδ hδ8 hm hK hn hbin S alg halg hsucc
  by_contra hS
  push Not at hS
  set L := Real.log (1 / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  -- size of `K`
  have hε4 : 0 < ε ^ 4 * δ := by positivity
  have hKbig : 1000000 * (m : ℝ) ^ 2 / ε ≤ K := by
    refine le_trans ?_ hK
    rw [div_le_div_iff₀ hε hε4]
    have h1 : ε ^ 4 * δ ≤ ε := by
      have : ε ^ 3 * δ ≤ 1 := by
        have : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le (by linarith)
        nlinarith
      nlinarith
    have h2 : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg L]
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKbig
    exact_mod_cast this
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKm : 1000000 * (m : ℝ) / ε ≤ K := by
    refine le_trans ?_ hKbig
    apply div_le_div_of_nonneg_right _ hε.le
    nlinarith
  have hKe : 1000000 * (m : ℝ) ≤ K * ε := by rwa [div_le_iff₀ hε] at hKm
  -- bins are nonempty
  have hm2n : m ≤ 2 ^ n := by
    have hpos : (0 : ℝ) < (m : ℝ) * K := by positivity
    have h1 : (m : ℝ) * K ≤ 2 ^ (n : ℝ) := (Real.logb_le_iff_le_rpow (by norm_num) hpos).mp hn
    rw [Real.rpow_natCast] at h1
    have h2 : (m : ℝ) ≤ (m : ℝ) * K := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
      nlinarith
    exact_mod_cast le_trans h2 h1
  have hne : ∀ i, 0 < (Bn bin i).card := bins_nonempty bin hbin hm2n
  -- the collision term is at most `δ`
  have hcol : (S : ℝ) ^ 2 / (2 * K) ≤ δ := by
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    have h1 : (S : ℝ) ^ 2 ≤ (1 / 500000 * ((m : ℝ) + L) / ε ^ 2) ^ 2 :=
      pow_le_pow_left₀ hS0 hS.le 2
    have h2 : (1 / 500000 * ((m : ℝ) + L) / ε ^ 2) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 + L ^ 2) / ε ^ 4 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((m : ℝ) - L), pow_pos hε 4]
    have h3 : 2 * ((m : ℝ) ^ 2 + L ^ 2) / ε ^ 4 ≤ 2 * K * δ := by
      have := (div_le_iff₀ hε4).mp hK
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg L, sq_nonneg (m : ℝ)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the i.i.d. learner obtained by simulation
  set B := simAlg bin alg with hBdef
  have hB : ∀ x, IsProbabilityMeasure (B x) := simAlg_prob bin hne alg halg
  have hlearn : ∀ cnt : Fin m → ℕ, ∑ i, cnt i = K →
      1 - 2 * δ ≤ algSuccess (iidProb (fun i => (cnt i : ℝ) / K)) B
        {v | tvDist v (fun i => (cnt i : ℝ) / K) ≤ ε} := by
    intro cnt hcnt
    have h1 := reduce hKpos bin hne cnt alg halg {v | tvDist v (fun i => (cnt i : ℝ) / K) ≤ ε}
    have h2 := hsucc cnt hcnt
    linarith
  -- two-point bounds
  have hK4 : 4 / ε ≤ K := by
    rw [div_le_iff₀ hε]; nlinarith
  obtain ⟨hc1, hc2⟩ := lb_two hm K ε (2 * δ) hε hε8 (by positivity) (by linarith) hK4 B hB hlearn
  have hlog8 : Real.log 8 ≤ 3 := by
    have : (8 : ℝ) ≤ Real.exp 3 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      linarith
    calc Real.log 8 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) this
      _ = 3 := Real.log_exp 3
  have hLsplit : L = Real.log 8 + Real.log (1 / (4 * (2 * δ))) := by
    rw [hL, ← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
    ring
  have hLb : L ≤ 3 + 32 * ε ^ 2 * S := by rw [hLsplit]; linarith
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  -- the dimension bound
  have hmS : (m : ℝ) ≤ 409600 * ε ^ 2 * S := by
    by_cases hm4 : m ≤ 3
    · have : (m : ℝ) ≤ 3 := by exact_mod_cast hm4
      nlinarith
    · push Not at hm4
      set m' := (m - 1) / 2 with hm'def
      have hm' : 2 * m' + 1 ≤ m := by omega
      have hm1 : 1 ≤ m' := by omega
      have hm4' : m ≤ 4 * m' := by omega
      have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm1
      have hm4R : (m : ℝ) ≤ 4 * m' := by exact_mod_cast hm4'
      have hm'm : (m' : ℝ) ≤ m := by
        have : m' ≤ m := by omega
        exact_mod_cast this
      set A := K / (2 * m') with hA
      set D := ⌈10 * ε * K / (3 * m')⌉₊ with hD
      have hAK : 2 * A * m' ≤ K := by
        have := Nat.div_mul_le_self K (2 * m')
        calc 2 * A * m' = A * (2 * m') := by ring
          _ ≤ K := this
      have hAlow : (K : ℝ) / (2 * m') - 1 < A := by
        have h1 := Nat.lt_div_mul_add (a := K) (b := 2 * m') (by omega)
        have h2 : (K : ℝ) < (A : ℝ) * (2 * m') + 2 * m' := by
          have : K < K / (2 * m') * (2 * m') + 2 * m' := h1
          exact_mod_cast this
        rw [div_sub_one (by positivity), div_lt_iff₀ (by positivity)]
        linarith
      have hD1 : 10 * ε * K / (3 * m') ≤ D := Nat.le_ceil _
      have hD2 : (D : ℝ) < 10 * ε * K / (3 * m') + 1 := Nat.ceil_lt_add_one (by positivity)
      have hKm' : 1000000 * (m' : ℝ) ≤ K * ε := by linarith
      have hKε8 : (K : ℝ) * ε ≤ K * (1 / 8) := mul_le_mul_of_nonneg_left hε8 hKR.le
      have hKm'2 : 24 * (m' : ℝ) ≤ K := by linarith
      have hDpos : 0 < D := by
        have : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD1
        exact_mod_cast this
      have hDA : D ≤ A := by
        have h1 : 10 * ε * K / (3 * m') ≤ 5 / 12 * (K / m') := by
          rw [div_le_iff₀ (by positivity)]
          have : 5 / 12 * ((K : ℝ) / m') * (3 * m') = 5 / 4 * K := by field_simp; ring
          rw [this]; nlinarith
        have h2 : 5 / 12 * ((K : ℝ) / m') + 2 ≤ K / (2 * m') := by
          have : (K : ℝ) / m' ≥ 24 := by rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
          have e : (K : ℝ) / (2 * m') = 1 / 2 * (K / m') := by field_simp
          rw [e]; linarith
        have : (D : ℝ) < A + 1 := by linarith
        have : D < A + 1 := by exact_mod_cast this
        omega
      have hApos : 0 < A := lt_of_lt_of_le hDpos hDA
      have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
      have hr : ε * K / D ≤ 3 * m' / 10 := by
        rw [div_le_div_iff₀ hDR (by norm_num)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * m')).mp hD1
        nlinarith
      have hcube := lb_cube m' hm' A D K hDA hApos hDpos hAK hKpos hm1 ε (2 * δ) hε (by linarith)
        hr B hB (fun σ => hlearn (cubeCnt m' A D K σ) (cubeCnt_sum m' hm' A D K hDA hAK σ))
      -- `A ≥ K/(4m')` and `D ≤ 4εK/m'`
      have hA4 : (K : ℝ) / (4 * m') ≤ A := by
        have : (K : ℝ) / (4 * m') ≤ K / (2 * m') - 1 := by
          have e1 : (K : ℝ) / (2 * m') = 2 * (K / (4 * m')) := by field_simp; ring
          have : (K : ℝ) / (4 * m') ≥ 1 := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
          rw [e1]; linarith
        linarith
      have hD4 : (D : ℝ) ≤ 4 * ε * K / m' := by
        have : 10 * ε * K / (3 * m') + 1 ≤ 4 * ε * K / m' := by
          have e1 : 4 * ε * (K : ℝ) / m' = 10 * ε * K / (3 * m') + 2 / 3 * (ε * K / m') := by
            field_simp; ring
          have : ε * (K : ℝ) / m' ≥ 3 / 2 := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith
          rw [e1]; linarith
        linarith
      have hfin : (K : ℝ) * (K / (4 * m')) ≤ 1600 * S * (4 * ε * K / m') ^ 2 := by
        calc (K : ℝ) * (K / (4 * m')) ≤ K * A := mul_le_mul_of_nonneg_left hA4 hKR.le
          _ ≤ 1600 * S * D ^ 2 := hcube
          _ ≤ 1600 * S * (4 * ε * K / m') ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact pow_le_pow_left₀ hDR.le hD4 2
      have e1 : (K : ℝ) * (K / (4 * m')) = K ^ 2 / (4 * m') := by ring
      have e2 : 1600 * (S : ℝ) * (4 * ε * K / m') ^ 2 = 25600 * S * ε ^ 2 * K ^ 2 / m' ^ 2 := by
        field_simp; ring
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)] at hfin
      have hK2 : (0 : ℝ) < K ^ 2 := by positivity
      have h3 : (m' : ℝ) ≤ 102400 * S * ε ^ 2 := by
        have : (K : ℝ) ^ 2 * m' ^ 2 ≤ K ^ 2 * (102400 * S * ε ^ 2 * m') := by nlinarith
        have := le_of_mul_le_mul_left this hK2
        nlinarith
      nlinarith
  -- conclusion
  have hfinal : 1 / 500000 * ((m : ℝ) + L) / ε ^ 2 ≤ S := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith
