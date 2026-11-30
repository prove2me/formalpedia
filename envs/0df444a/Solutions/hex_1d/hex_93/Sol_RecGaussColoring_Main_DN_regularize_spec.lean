-- Prove2me | solution 1 for RecGaussColoring.Main.DN.regularize_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:09.942193+00:00
-- url     : https://prove2.me/submissions/20157160-e15e-4a71-9aba-84c363f0bd44

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN3R

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable {I : Graph3}

lemma deg_eq_sum (Y : Finset (Fin I.n)) (v : Fin I.n) :
    deg I Y v = ∑ y ∈ Y, if I.G.Adj v y then 1 else 0 := by
  unfold deg nbIn; rw [Finset.card_filter]

lemma edgeCount_comm (A B : Finset (Fin I.n)) : edgeCount I A B = edgeCount I B A := by
  unfold edgeCount
  simp only [deg_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  by_cases h : I.G.Adj x y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma deg_le_card (Y : Finset (Fin I.n)) (v : Fin I.n) : deg I Y v ≤ Y.card :=
  Finset.card_filter_le _ _

lemma deg_le_n (Y : Finset (Fin I.n)) (v : Fin I.n) : deg I Y v ≤ I.n :=
  (deg_le_card Y v).trans ((Finset.card_le_univ Y).trans (by simp))

lemma deg_mono {Y Y' : Finset (Fin I.n)} (h : Y ⊆ Y') (v : Fin I.n) : deg I Y v ≤ deg I Y' v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma deg_split {A A' : Finset (Fin I.n)} (h : A' ⊆ A) (v : Fin I.n) :
    deg I A v = deg I (A \ A') v + deg I A' v := by
  simp only [deg_eq_sum]; rw [Finset.sum_sdiff h]

lemma edgeCount_empty_left (T : Finset (Fin I.n)) : edgeCount I ∅ T = 0 := by
  simp [edgeCount, deg, nbIn]

/-! ## The arg-max fold -/

lemma fold_max (g : ℕ → ℕ) : ∀ (l : List ℕ) (b0 : ℕ),
    (List.foldl (fun b ℓ => if g b < g ℓ then ℓ else b) b0 l = b0 ∨
      List.foldl (fun b ℓ => if g b < g ℓ then ℓ else b) b0 l ∈ l) ∧
    g b0 ≤ g (List.foldl (fun b ℓ => if g b < g ℓ then ℓ else b) b0 l) ∧
    ∀ x ∈ l, g x ≤ g (List.foldl (fun b ℓ => if g b < g ℓ then ℓ else b) b0 l) := by
  intro l
  induction l with
  | nil => intro b0; simp
  | cons a l ih =>
    intro b0
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (if g b0 < g a then a else b0)
    have hb1 : g b0 ≤ g (if g b0 < g a then a else b0) ∧ g a ≤ g (if g b0 < g a then a else b0) ∧
        ((if g b0 < g a then a else b0) = b0 ∨ (if g b0 < g a then a else b0) = a) := by
      split_ifs with h
      · exact ⟨h.le, le_rfl, Or.inr rfl⟩
      · exact ⟨le_rfl, by omega, Or.inl rfl⟩
    refine ⟨?_, le_trans hb1.1 h2, ?_⟩
    · rcases h1 with h | h
      · rcases hb1.2.2 with h' | h'
        · left; rw [h, h']
        · right; rw [h, h']; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem _ h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_trans hb1.2.1 h2
      · exact h3 x hx

/-! ## Buckets -/

lemma bucket_sub (S T : Finset (Fin I.n)) (ℓ : ℕ) : bucket I S T ℓ ⊆ T := Finset.filter_subset _ _

lemma mem_bucket {S T : Finset (Fin I.n)} {ℓ : ℕ} {t : Fin I.n} :
    t ∈ bucket I S T ℓ ↔ t ∈ T ∧ bucketLo ℓ ≤ (deg I S t : ℚ) ∧ (deg I S t : ℚ) < bucketLo (ℓ + 1) :=
  Finset.mem_filter

lemma bucketLo_pos (ℓ : ℕ) : 0 < bucketLo ℓ := by unfold bucketLo; positivity

lemma bucketLo_succ (ℓ : ℕ) : bucketLo (ℓ + 1) = bucketLo ℓ * (4 / 3) := by
  unfold bucketLo; rw [pow_succ]

lemma bucketLo_mono {a b : ℕ} (h : a ≤ b) : bucketLo a ≤ bucketLo b := by
  unfold bucketLo; exact pow_le_pow_right₀ (by norm_num) h

lemma bucket_disj (S T : Finset (Fin I.n)) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (bucket I S T a) (bucket I S T b) := by
  rw [Finset.disjoint_left]
  intro t ha hb
  rw [mem_bucket] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · have := bucketLo_mono (Nat.succ_le_of_lt h)
    linarith [ha.2.2, hb.2.1]
  · have := bucketLo_mono (Nat.succ_le_of_lt h)
    linarith [ha.2.1, hb.2.2]

lemma big_pow (n : ℕ) : (n : ℚ) < bucketLo (4 * n + 4) := by
  unfold bucketLo
  have h1 : (3 : ℚ) ≤ (4 / 3) ^ 4 := by norm_num
  have h2 : (3 : ℚ) ^ (n + 1) ≤ ((4 / 3) ^ 4) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h1 _
  have h3 : (1 : ℚ) + (n + 1 : ℕ) * 2 ≤ (1 + 2) ^ (n + 1) := one_add_mul_le_pow (by norm_num) _
  rw [← pow_mul] at h2
  have : 4 * (n + 1) = 4 * n + 4 := by ring
  rw [this] at h2
  push_cast at h3
  norm_num at h3
  linarith

lemma exists_bucket (S T : Finset (Fin I.n)) (t : Fin I.n) (ht : t ∈ T) (hd : deg I S t ≠ 0) :
    ∃ ℓ, ℓ < 4 * I.n + 4 ∧ t ∈ bucket I S T ℓ := by
  have h1 : (1 : ℚ) ≤ deg I S t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨ℓ, hl1, hl2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℚ) < 4 / 3)
  refine ⟨ℓ, ?_, mem_bucket.mpr ⟨ht, hl1, hl2⟩⟩
  by_contra hc
  push Not at hc
  have hb := bucketLo_mono hc
  have hn : (deg I S t : ℚ) ≤ I.n := by exact_mod_cast deg_le_n S t
  have := big_pow I.n
  unfold bucketLo at hb this
  linarith

lemma bucket_le_n {S T : Finset (Fin I.n)} {ℓ : ℕ} {t : Fin I.n} (ht : t ∈ bucket I S T ℓ) :
    bucketLo ℓ ≤ I.n := by
  have := (mem_bucket.mp ht).2.1
  have hn : (deg I S t : ℚ) ≤ I.n := by exact_mod_cast deg_le_n S t
  linarith

/-- Eligible bucket indices. -/
def Elig (S T : Finset (Fin I.n)) : Finset ℕ :=
  (Finset.range (4 * I.n + 4)).filter fun ℓ => avgDeg I S T / 2 ≤ bucketLo ℓ

/-- The list scanned by `regBucket`. -/
def Lst (S T : Finset (Fin I.n)) : List ℕ :=
  (List.range (4 * I.n + 4)).filter fun ℓ => decide (avgDeg I S T / 2 ≤ bucketLo ℓ)

lemma mem_Lst {S T : Finset (Fin I.n)} {ℓ : ℕ} : ℓ ∈ Lst S T ↔ ℓ ∈ Elig S T := by
  simp [Lst, Elig, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range]

lemma elig_sum (S T : Finset (Fin I.n)) (hE : 0 < edgeCount I S T) :
    (edgeCount I S T : ℚ) ≤ 3 * ∑ ℓ ∈ Elig S T, (edgeCount I S (bucket I S T ℓ) : ℚ) := by
  set B := (Elig S T).biUnion (bucket I S T) with hB
  have hdisj : (↑(Elig S T) : Set ℕ).PairwiseDisjoint (bucket I S T) :=
    fun a _ b _ hab => bucket_disj S T hab
  have hsumB : ∑ ℓ ∈ Elig S T, (edgeCount I S (bucket I S T ℓ) : ℚ) = ∑ t ∈ B, (deg I S t : ℚ) := by
    rw [hB, Finset.sum_biUnion hdisj]
    simp [edgeCount]
  have hBT : B ⊆ T := by
    intro t ht
    rw [hB, Finset.mem_biUnion] at ht
    obtain ⟨ℓ, _, ht⟩ := ht
    exact bucket_sub S T ℓ ht
  have hT : 0 < T.card := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · rw [Finset.card_eq_zero] at h; subst h; simp [edgeCount] at hE
    · exact h
  have hTq : (0 : ℚ) < T.card := by exact_mod_cast hT
  have havg : avgDeg I S T * T.card = edgeCount I S T := by
    unfold avgDeg; field_simp
  have havg0 : 0 ≤ avgDeg I S T := by unfold avgDeg; positivity
  have hsplit : (edgeCount I S T : ℚ) = ∑ t ∈ T \ B, (deg I S t : ℚ) + ∑ t ∈ B, (deg I S t : ℚ) := by
    rw [Finset.sum_sdiff hBT]; simp [edgeCount]
  have hsmall : ∀ t ∈ T \ B, (deg I S t : ℚ) ≤ 2 / 3 * avgDeg I S T := by
    intro t ht
    rw [Finset.mem_sdiff] at ht
    by_cases hd : deg I S t = 0
    · rw [hd]; push_cast; linarith
    · obtain ⟨ℓ, hl, htl⟩ := exists_bucket S T t ht.1 hd
      have hnot : ℓ ∉ Elig S T := by
        intro hm; apply ht.2; rw [hB, Finset.mem_biUnion]; exact ⟨ℓ, hm, htl⟩
      have hlt : bucketLo ℓ < avgDeg I S T / 2 := by
        by_contra hc; push Not at hc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hc⟩)
      have := (mem_bucket.mp htl).2.2
      rw [bucketLo_succ] at this
      linarith
  have hTB : ∑ t ∈ T \ B, (deg I S t : ℚ) ≤ 2 / 3 * edgeCount I S T := by
    calc ∑ t ∈ T \ B, (deg I S t : ℚ) ≤ ∑ _t ∈ T \ B, 2 / 3 * avgDeg I S T := Finset.sum_le_sum hsmall
      _ = (T \ B).card * (2 / 3 * avgDeg I S T) := by simp
      _ ≤ T.card * (2 / 3 * avgDeg I S T) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      _ = 2 / 3 * edgeCount I S T := by rw [← havg]; ring
  rw [hsumB]
  linarith

/-- Properties of the chosen bucket. -/
lemma regBucket_spec (S T : Finset (Fin I.n)) (hE : 0 < edgeCount I S T) :
    regBucket I S T ∈ Elig S T ∧
      ∀ ℓ ∈ Elig S T, edgeCount I S (bucket I S T ℓ) ≤ edgeCount I S (bucket I S T (regBucket I S T)) := by
  have hne : (Elig S T).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := elig_sum S T hE
    rw [h] at this
    simp at this
    have : (0 : ℚ) < edgeCount I S T := by exact_mod_cast hE
    linarith
  obtain ⟨ℓ0, hℓ0⟩ := hne
  have hL : regBucket I S T = List.foldl (fun b ℓ => if edgeCount I S (bucket I S T b) <
      edgeCount I S (bucket I S T ℓ) then ℓ else b) ((Lst S T).headD 0) (Lst S T) := rfl
  have hmem : ℓ0 ∈ Lst S T := mem_Lst.mpr hℓ0
  obtain ⟨h1, _, h3⟩ := fold_max (fun ℓ => edgeCount I S (bucket I S T ℓ)) (Lst S T) ((Lst S T).headD 0)
  rw [← hL] at h1 h3
  refine ⟨?_, fun ℓ hℓ => h3 ℓ (mem_Lst.mpr hℓ)⟩
  apply mem_Lst.mp
  rcases h1 with h | h
  · rw [h]
    cases hc : Lst S T with
    | nil => rw [hc] at hmem; simp at hmem
    | cons a l => simp
  · exact h

lemma key_bound (S T : Finset (Fin I.n)) (hE : 0 < edgeCount I S T) (hn : 0 < I.n) :
    (edgeCount I S T : ℝ) ≤ 3 * (Real.logb (4 / 3) I.n + 1) *
      (edgeCount I S (bucket I S T (regBucket I S T)) : ℝ) := by
  set L := Real.logb (4 / 3) (I.n : ℝ) with hLdef
  set g := fun ℓ => edgeCount I S (bucket I S T ℓ) with hg
  obtain ⟨_, hmax⟩ := regBucket_spec S T hE
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h1 : (edgeCount I S T : ℝ) ≤ 3 * ∑ ℓ ∈ Elig S T, (g ℓ : ℝ) := by
    have := elig_sum S T hE
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    exact h'
  have h2 : ∑ ℓ ∈ (Elig S T).filter (fun ℓ => ℓ ≤ ⌊L⌋₊), g ℓ = ∑ ℓ ∈ Elig S T, g ℓ := by
    apply Finset.sum_filter_of_ne
    intro ℓ _ hne
    have hne' : (bucket I S T ℓ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hne; simp [hg, h, edgeCount]
    obtain ⟨t, ht⟩ := hne'
    have hb := bucket_le_n ht
    have hbR : ((4 / 3 : ℝ)) ^ (ℓ : ℝ) ≤ (I.n : ℝ) := by
      rw [Real.rpow_natCast]
      have := (Rat.cast_le (K := ℝ)).mpr hb
      unfold bucketLo at this
      push_cast at this
      exact this
    have : (ℓ : ℝ) ≤ L := (Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn)).mpr hbR
    exact Nat.le_floor this
  have h3 : ∑ ℓ ∈ (Elig S T).filter (fun ℓ => ℓ ≤ ⌊L⌋₊), g ℓ ≤
      ((Elig S T).filter (fun ℓ => ℓ ≤ ⌊L⌋₊)).card * g (regBucket I S T) := by
    have := Finset.sum_le_card_nsmul ((Elig S T).filter (fun ℓ => ℓ ≤ ⌊L⌋₊)) g (g (regBucket I S T))
      (fun ℓ hℓ => hmax ℓ (Finset.mem_filter.mp hℓ).1)
    simpa using this
  have h4 : ((Elig S T).filter (fun ℓ => ℓ ≤ ⌊L⌋₊)).card ≤ ⌊L⌋₊ + 1 := by
    have : (Elig S T).filter (fun ℓ => ℓ ≤ ⌊L⌋₊) ⊆ Finset.range (⌊L⌋₊ + 1) := by
      intro ℓ hℓ
      rw [Finset.mem_range]
      have := (Finset.mem_filter.mp hℓ).2
      omega
    simpa using Finset.card_le_card this
  have h5 : (∑ ℓ ∈ Elig S T, (g ℓ : ℝ)) ≤ (⌊L⌋₊ + 1 : ℕ) * (g (regBucket I S T) : ℝ) := by
    have : ∑ ℓ ∈ Elig S T, g ℓ ≤ (⌊L⌋₊ + 1) * g (regBucket I S T) := by
      rw [← h2]; exact h3.trans (Nat.mul_le_mul_right _ h4)
    exact_mod_cast this
  have h6 : ((⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ L + 1 := by
    push_cast; linarith [Nat.floor_le hL0]
  have hg0 : (0 : ℝ) ≤ g (regBucket I S T) := by positivity
  have h7 := mul_le_mul_of_nonneg_right h6 hg0
  show (edgeCount I S T : ℝ) ≤ 3 * (L + 1) * (g (regBucket I S T) : ℝ)
  nlinarith

/-! ## Peeling -/

lemma peel_sub (Δr δr : ℚ) (p : Finset (Fin I.n) × Finset (Fin I.n)) :
    (peelStep I Δr δr p).1 ⊆ p.1 ∧ (peelStep I Δr δr p).2 ⊆ p.2 :=
  ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩

lemma iter_sub (Δr δr : ℚ) (p0 : Finset (Fin I.n) × Finset (Fin I.n)) :
    ∀ k, ((peelStep I Δr δr)^[k] p0).1 ⊆ p0.1 ∧ ((peelStep I Δr δr)^[k] p0).2 ⊆ p0.2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(peel_sub Δr δr _).1.trans ih.1, (peel_sub Δr δr _).2.trans ih.2⟩

lemma iter_fixed (Δr δr : ℚ) (p0 : Finset (Fin I.n) × Finset (Fin I.n)) :
    peelStep I Δr δr ((peelStep I Δr δr)^[2 * I.n + 2] p0) = (peelStep I Δr δr)^[2 * I.n + 2] p0 := by
  set F := peelStep I Δr δr with hF
  have claim : ∀ k, F (F^[k] p0) = F^[k] p0 ∨
      (F^[k] p0).1.card + (F^[k] p0).2.card + k ≤ p0.1.card + p0.2.card := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      by_cases hq : F (F^[k] p0) = F^[k] p0
      · left; rw [Function.iterate_succ_apply', hq, hq]
      · rcases ih with h | h
        · exact absurd h hq
        · right
          rw [Function.iterate_succ_apply']
          have hs : (F (F^[k] p0)).1 ⊆ (F^[k] p0).1 ∧ (F (F^[k] p0)).2 ⊆ (F^[k] p0).2 :=
            peel_sub Δr δr _
          have hlt : (F (F^[k] p0)).1.card + (F (F^[k] p0)).2.card <
              (F^[k] p0).1.card + (F^[k] p0).2.card := by
            by_cases h1 : (F (F^[k] p0)).1 = (F^[k] p0).1
            · have h2 : (F (F^[k] p0)).2 ≠ (F^[k] p0).2 := fun h2 => hq (Prod.ext h1 h2)
              have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs.2, h2⟩)
              rw [h1]; omega
            · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs.1, h1⟩)
              have := Finset.card_le_card hs.2
              omega
          omega
  have hp0 : p0.1.card + p0.2.card ≤ 2 * I.n := by
    have a := Finset.card_le_univ p0.1
    have b := Finset.card_le_univ p0.2
    simp only [Fintype.card_fin] at a b
    omega
  rcases claim (2 * I.n + 1) with h | h
  · rw [Function.iterate_succ_apply', h, h]
  · omega

lemma edge_loss (Δr δr : ℚ) (q : Finset (Fin I.n) × Finset (Fin I.n)) :
    (edgeCount I q.1 q.2 : ℚ) ≤ edgeCount I (peelStep I Δr δr q).1 (peelStep I Δr δr q).2
      + Δr * ((q.1.card : ℚ) - (peelStep I Δr δr q).1.card)
      + δr * ((q.2.card : ℚ) - (peelStep I Δr δr q).2.card) := by
  set A := q.1
  set W := q.2
  set A' := (peelStep I Δr δr q).1 with hA'
  set W' := (peelStep I Δr δr q).2 with hW'
  have hA'def : A' = A.filter fun s => Δr < (deg I W s : ℚ) := rfl
  have hW'def : W' = W.filter fun w => δr < (deg I A w : ℚ) := rfl
  have hAA : A' ⊆ A := Finset.filter_subset _ _
  have hWW : W' ⊆ W := Finset.filter_subset _ _
  -- split over W
  have e1 : (edgeCount I A W : ℚ) = ∑ w ∈ W \ W', (deg I A w : ℚ) + ∑ w ∈ W', (deg I A w : ℚ) := by
    rw [Finset.sum_sdiff hWW]; simp [edgeCount]
  have e2 : ∑ w ∈ W', (deg I A w : ℚ) = (edgeCount I (A \ A') W' : ℚ) + edgeCount I A' W' := by
    simp only [edgeCount, Nat.cast_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [deg_split hAA w]; push_cast; ring
  have e3 : (edgeCount I (A \ A') W' : ℚ) ≤ Δr * ((A \ A').card : ℚ) := by
    rw [edgeCount_comm]
    simp only [edgeCount, Nat.cast_sum]
    calc ∑ a ∈ A \ A', (deg I W' a : ℚ) ≤ ∑ _a ∈ A \ A', Δr := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_sdiff] at ha
          have hW : (deg I W' a : ℚ) ≤ deg I W a := by exact_mod_cast deg_mono hWW a
          have : ¬ (Δr < (deg I W a : ℚ)) := by
            intro h; apply ha.2; rw [hA'def]; exact Finset.mem_filter.mpr ⟨ha.1, h⟩
          push Not at this
          linarith
      _ = Δr * ((A \ A').card : ℚ) := by simp; ring
  have e4 : ∑ w ∈ W \ W', (deg I A w : ℚ) ≤ δr * ((W \ W').card : ℚ) := by
    calc ∑ w ∈ W \ W', (deg I A w : ℚ) ≤ ∑ _w ∈ W \ W', δr := by
          apply Finset.sum_le_sum
          intro w hw
          rw [Finset.mem_sdiff] at hw
          have : ¬ (δr < (deg I A w : ℚ)) := by
            intro h; apply hw.2; rw [hW'def]; exact Finset.mem_filter.mpr ⟨hw.1, h⟩
          push Not at this
          exact this
      _ = δr * ((W \ W').card : ℚ) := by simp; ring
  have c1 : ((A \ A').card : ℚ) = A.card - A'.card := by
    have := Finset.card_sdiff_add_card_eq_card hAA
    have : ((A \ A').card : ℚ) + A'.card = A.card := by exact_mod_cast this
    linarith
  have c2 : ((W \ W').card : ℚ) = W.card - W'.card := by
    have := Finset.card_sdiff_add_card_eq_card hWW
    have : ((W \ W').card : ℚ) + W'.card = W.card := by exact_mod_cast this
    linarith
  rw [c1] at e3
  rw [c2] at e4
  linarith

lemma telescope (Δr δr : ℚ) (p0 : Finset (Fin I.n) × Finset (Fin I.n)) : ∀ k,
    (edgeCount I p0.1 p0.2 : ℚ) ≤ edgeCount I ((peelStep I Δr δr)^[k] p0).1 ((peelStep I Δr δr)^[k] p0).2
      + Δr * ((p0.1.card : ℚ) - ((peelStep I Δr δr)^[k] p0).1.card)
      + δr * ((p0.2.card : ℚ) - ((peelStep I Δr δr)^[k] p0).2.card) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := edge_loss Δr δr ((peelStep I Δr δr)^[k] p0)
    linarith

end RecGaussColoring.Main.DN3R

open RecGaussColoring.Main RecGaussColoring.Main.DN RecGaussColoring.Main.DN3R

theorem solution (I : Graph3) (S T : Finset (Fin I.n)) (hST : 0 < edgeCount I S T) :
    (regularize I S T).1 ⊆ S ∧ (regularize I S T).2.1 ⊆ T ∧ (regularize I S T).1.Nonempty ∧
    (regularize I S T).2.1.Nonempty ∧ 0 < (regularize I S T).2.2 ∧
    avgDeg I S T / 8 ≤ (regularize I S T).2.2 ∧
    (∀ t ∈ (regularize I S T).2.1, (regularize I S T).2.2 < (deg I (regularize I S T).1 t : ℚ) ∧
      (deg I (regularize I S T).1 t : ℚ) ≤ 6 * (regularize I S T).2.2) ∧
    ∀ s ∈ (regularize I S T).1,
      (edgeCount I S T : ℝ) / ((S.card : ℝ) * (12 * (Real.logb (4 / 3) (I.n : ℝ) + 2))) ≤
        (deg I (regularize I S T).2.1 s : ℝ) := by
  set ℓ := regBucket I S T with hℓ
  set U := bucket I S T ℓ with hU
  set Δr : ℚ := (edgeCount I U S : ℚ) / (4 * S.card) with hΔr
  set δr : ℚ := bucketLo ℓ / 4 with hδr
  set F := peelStep I Δr δr with hF
  set p := F^[2 * I.n + 2] (S, U) with hp
  have hreg : regularize I S T = (p.1, p.2, δr) := rfl
  rw [hreg]
  simp only
  -- basic positivity
  have hS : 0 < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [Finset.card_eq_zero] at h; rw [h, edgeCount_empty_left] at hST; exact absurd hST (lt_irrefl 0)
    · exact h
  have hSq : (0 : ℚ) < S.card := by exact_mod_cast hS
  have hn : 0 < I.n := by
    obtain ⟨s, _⟩ := Finset.card_pos.mp hS
    exact Fin.pos s
  obtain ⟨hℓE, _⟩ := regBucket_spec S T hST
  have hℓavg : avgDeg I S T / 2 ≤ bucketLo ℓ := (Finset.mem_filter.mp hℓE).2
  have hkey := key_bound S T hST hn
  have hEpos : (0 : ℝ) < edgeCount I S T := by exact_mod_cast hST
  have hL0 : 0 ≤ Real.logb (4 / 3) (I.n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hgpos : 0 < edgeCount I S U := by
    by_contra h
    push Not at h
    have h0 : edgeCount I S U = 0 := by omega
    rw [← hU, h0] at hkey
    simp at hkey
    linarith
  have hcomm : edgeCount I U S = edgeCount I S U := edgeCount_comm U S
  have hδpos : 0 < δr := by rw [hδr]; have := bucketLo_pos ℓ; linarith
  have hΔ0 : 0 ≤ Δr := by rw [hΔr]; positivity
  have hΔS : Δr * S.card = (edgeCount I S U : ℚ) / 4 := by
    rw [hΔr, hcomm]; field_simp
  have hδU : δr * U.card ≤ (edgeCount I S U : ℚ) / 4 := by
    have : (U.card : ℚ) * bucketLo ℓ ≤ edgeCount I S U := by
      have h := Finset.card_nsmul_le_sum U (fun u => (deg I S u : ℚ)) (bucketLo ℓ)
        (fun u hu => (mem_bucket.mp hu).2.1)
      rw [nsmul_eq_mul] at h
      simpa [edgeCount] using h
    rw [hδr]; linarith
  -- peeling
  have hsub := iter_sub Δr δr (S, U) (2 * I.n + 2)
  have hfix : F p = p := iter_fixed Δr δr (S, U)
  have htel := telescope Δr δr (S, U) (2 * I.n + 2)
  simp only at htel hsub
  rw [← hF, ← hp] at htel hsub
  have hc1 : (0 : ℚ) ≤ p.1.card := by positivity
  have hc2 : (0 : ℚ) ≤ p.2.card := by positivity
  have hep : (0 : ℚ) < edgeCount I p.1 p.2 := by
    have : (0 : ℚ) < edgeCount I S U := by exact_mod_cast hgpos
    nlinarith
  have hep' : edgeCount I p.1 p.2 ≠ 0 := by
    intro h; rw [h] at hep; simp at hep
  obtain ⟨w, hw, hwd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hep'
  have hp1ne : p.1.Nonempty := by
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hwd) with ⟨a, ha⟩
    exact ⟨a, (Finset.mem_filter.mp ha).1⟩
  have hfixS : ∀ s ∈ p.1, Δr < (deg I p.2 s : ℚ) := by
    intro s hs
    have hs' : s ∈ (F p).1 := by rw [hfix]; exact hs
    exact (Finset.mem_filter.mp hs').2
  have hfixT : ∀ t ∈ p.2, δr < (deg I p.1 t : ℚ) := by
    intro t ht
    have ht' : t ∈ (F p).2 := by rw [hfix]; exact ht
    exact (Finset.mem_filter.mp ht').2
  refine ⟨hsub.1, hsub.2.trans (bucket_sub S T ℓ), hp1ne, ⟨w, hw⟩, hδpos, ?_, ?_, ?_⟩
  · rw [hδr]; linarith
  · intro t ht
    refine ⟨hfixT t ht, ?_⟩
    have htU : t ∈ U := hsub.2 ht
    have h1 : (deg I p.1 t : ℚ) ≤ deg I S t := by exact_mod_cast deg_mono hsub.1 t
    have h2 := (mem_bucket.mp htU).2.2
    rw [bucketLo_succ] at h2
    have h3 := bucketLo_pos ℓ
    rw [hδr]
    linarith
  · intro s hs
    have hq := hfixS s hs
    have hR := (Rat.cast_lt (K := ℝ)).mpr hq
    rw [hΔr, hcomm] at hR
    push_cast at hR
    set X : ℝ := (deg I p.2 s : ℝ)
    set L := Real.logb (4 / 3) (I.n : ℝ)
    have hSR : (0 : ℝ) < S.card := by exact_mod_cast hS
    have hX : (edgeCount I S U : ℝ) ≤ 4 * S.card * X := by
      rw [div_lt_iff₀ (by positivity)] at hR
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hg0 : (0 : ℝ) ≤ edgeCount I S U := by positivity
    have a1 : 3 * (L + 1) * (edgeCount I S U : ℝ) ≤ 3 * (L + 2) * edgeCount I S U := by nlinarith
    have a2 : 3 * (L + 2) * (edgeCount I S U : ℝ) ≤ 3 * (L + 2) * (4 * S.card * X) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have a3 : 3 * (L + 2) * (4 * (S.card : ℝ) * X) = X * (S.card * (12 * (L + 2))) := by ring
    linarith
