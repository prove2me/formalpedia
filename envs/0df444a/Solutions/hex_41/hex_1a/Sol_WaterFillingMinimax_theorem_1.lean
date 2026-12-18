-- Prove2me | solution 1 for WaterFillingMinimax.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:42:49.032194+00:00
-- url     : https://prove2.me/submissions/4bbdbb60-f0ff-49a2-9336-0112db35e30a

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms


open Finset RetailVariety.Fashion

namespace WFLib

/-- the first `k` positions -/
abbrev pre (n k : ℕ) : Finset (Fin n) := univ.filter (fun i : Fin n => i.val < k)

lemma card_pre {n k : ℕ} (hk : k ≤ n) : (pre n k).card = k := by
  have := @Fin.card_filter_val_lt n k
  simp only [pre]
  rw [this]; omega

/-- any `k`-subset has sum at most the sum of the first `k` entries of an antitone rearrangement -/
lemma sum_le_top {n : ℕ} (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (hσ : Antitone (y ∘ σ))
    (T : Finset (Fin n)) : ∑ i ∈ T, y i ≤ ∑ i ∈ pre n T.card, y (σ i) := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp [pre]
  have hkn : T.card ≤ n := by simpa using T.card_le_univ
  set k := T.card with hk
  let a : Fin n := ⟨k - 1, by omega⟩
  set lam := y (σ a) with hlam
  have h1 : ∀ i, y i ≤ lam + max (y i - lam) 0 := fun i => by
    have := le_max_left (y i - lam) 0; linarith
  have h2 : ∑ i ∈ T, y i ≤ ∑ i ∈ T, (lam + max (y i - lam) 0) := sum_le_sum fun i _ => h1 i
  have h3 : ∑ i ∈ T, max (y i - lam) 0 ≤ ∑ i, max (y i - lam) 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => le_max_right _ _
  have h4 : ∑ i, max (y i - lam) 0 = ∑ i, max (y (σ i) - lam) 0 :=
    (Equiv.sum_comp σ (fun i => max (y i - lam) 0)).symm
  have h5 : ∑ i, max (y (σ i) - lam) 0 = ∑ i ∈ pre n k, (y (σ i) - lam) := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k)]
    have e1 : ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), max (y (σ i) - lam) 0 = 0 := by
      apply sum_eq_zero
      intro i hi
      simp only [mem_filter, mem_univ, true_and, not_lt] at hi
      have : y (σ i) ≤ lam := hσ (show a ≤ i by simp [a, Fin.le_def]; omega)
      simp [this]
    rw [e1, add_zero]
    apply sum_congr rfl
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have : lam ≤ y (σ i) := hσ (show i ≤ a by simp [a, Fin.le_def]; omega)
    simp [this]
  have h6 : ∑ i ∈ pre n k, (y (σ i) - lam) = ∑ i ∈ pre n k, y (σ i) - k * lam := by
    rw [sum_sub_distrib, sum_const, card_pre hkn]; simp
  have h7 : ∑ i ∈ T, (lam + max (y i - lam) 0) = k * lam + ∑ i ∈ T, max (y i - lam) 0 := by
    rw [sum_add_distrib, sum_const]; simp [hk]
  linarith

/-- an antitone rearrangement exists -/
lemma exists_antitone_perm {n : ℕ} (x : Fin n → ℝ) : ∃ σ : Equiv.Perm (Fin n), Antitone (x ∘ σ) := by
  refine ⟨Tuple.sort x * Fin.revPerm, ?_⟩
  intro a b hab
  have hm := Tuple.monotone_sort x
  simp only [Function.comp_apply, Equiv.Perm.coe_mul, Fin.revPerm_apply]
  exact hm (Fin.rev_anti hab)

/-- the sorted partial sums do not depend on the antitone rearrangement chosen -/
lemma sorted_sum_eq {n : ℕ} (y : Fin n → ℝ) (σ τ : Equiv.Perm (Fin n)) (hσ : Antitone (y ∘ σ))
    (hτ : Antitone (y ∘ τ)) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ pre n k, y (σ i) = ∑ i ∈ pre n k, y (τ i) := by
  have hs : ∀ (σ τ : Equiv.Perm (Fin n)), Antitone (y ∘ τ) →
      ∑ i ∈ pre n k, y (σ i) ≤ ∑ i ∈ pre n k, y (τ i) := by
    intro σ τ hτ
    have := sum_le_top y τ hτ ((pre n k).map σ.toEmbedding)
    rw [sum_map, card_map, card_pre hk] at this
    simpa using this
  exact le_antisymm (hs σ τ hτ) (hs τ σ hσ)

/-- Criterion C: majorization from set comparisons on top sets. -/
theorem majorized_of_sets {n : ℕ} {x y : Fin n → ℝ} (hsum : ∑ i, x i = ∑ i, y i)
    (h : ∀ R : Finset (Fin n), (∀ i ∈ R, ∀ j ∉ R, x j ≤ x i) →
      ∃ T : Finset (Fin n), T.card = R.card ∧ ∑ i ∈ R, x i ≤ ∑ i ∈ T, y i) :
    Majorized x y := by
  obtain ⟨σx, hσx⟩ := exists_antitone_perm x
  obtain ⟨σy, hσy⟩ := exists_antitone_perm y
  refine ⟨σx, σy, hσx, hσy, ?_, ?_⟩
  · rw [Equiv.sum_comp σx x, Equiv.sum_comp σy y, hsum]
  intro k _ hk
  set R := (pre n k).map σx.toEmbedding with hR
  have htop : ∀ i ∈ R, ∀ j ∉ R, x j ≤ x i := by
    intro i hi j hj
    simp only [hR, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    have hb : ¬ (σx.symm j).val < k := fun hb => hj ⟨σx.symm j, hb, by simp⟩
    have : x (σx (σx.symm j)) ≤ x (σx a) := hσx (show a ≤ σx.symm j by
      rw [Fin.le_def]; omega)
    simpa using this
  obtain ⟨T, hT, hle⟩ := h R htop
  have hRc : R.card = k := by rw [hR, card_map, card_pre hk.le]
  have e1 : ∑ i ∈ R, x i = ∑ i ∈ pre n k, x (σx i) := by rw [hR, sum_map]; rfl
  have := sum_le_top y σy hσy T
  rw [hT, hRc] at this
  rw [← e1]; linarith

/-- The `λ`-criterion. -/
theorem majorized_of_min {n : ℕ} {x y : Fin n → ℝ} (hsum : ∑ i, x i = ∑ i, y i)
    (h : ∀ lam : ℝ, ∑ i, min (y i) lam ≤ ∑ i, min (x i) lam) : Majorized x y := by
  obtain ⟨σy, hσy⟩ := exists_antitone_perm y
  apply majorized_of_sets hsum
  intro R _
  have hkn : R.card ≤ n := by simpa using R.card_le_univ
  set k := R.card with hk
  set T := (pre n k).map σy.toEmbedding with hT
  have hTc : T.card = k := by rw [hT, card_map, card_pre hkn]
  refine ⟨T, hTc, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0.symm.symm, Finset.card_eq_zero.mp (hTc.trans h0)]
    simp
  let a : Fin n := ⟨k - 1, by omega⟩
  set lam := y (σy a)
  have hmemT : ∀ i, i ∈ T ↔ (σy.symm i).val < k := by
    intro i
    simp only [hT, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro hi; exact ⟨σy.symm i, hi, by simp⟩
  have hy1 : ∑ i, min (y i) lam = ∑ i ∈ univ \ T, y i + k * lam := by
    rw [← sum_sdiff (subset_univ T)]
    have eT : ∑ i ∈ T, min (y i) lam = k * lam := by
      rw [sum_congr rfl (g := fun _ => lam), sum_const, hTc]
      · simp
      intro i hi
      rw [hmemT] at hi
      have : lam ≤ y (σy (σy.symm i)) := hσy (show σy.symm i ≤ a by rw [Fin.le_def]; simp [a]; omega)
      simp at this; exact min_eq_right this
    have eTc : ∑ i ∈ univ \ T, min (y i) lam = ∑ i ∈ univ \ T, y i := by
      apply sum_congr rfl
      intro i hi
      simp only [mem_sdiff, mem_univ, true_and] at hi
      rw [hmemT] at hi
      have : y (σy (σy.symm i)) ≤ lam := hσy (show a ≤ σy.symm i by rw [Fin.le_def]; simp [a]; omega)
      simp at this; exact min_eq_left this
    rw [eT, eTc]
  have hx1 : ∑ i, min (x i) lam ≤ ∑ i ∈ univ \ R, x i + k * lam := by
    rw [← sum_sdiff (subset_univ R)]
    have eR : ∑ i ∈ R, min (x i) lam ≤ k * lam := by
      calc ∑ i ∈ R, min (x i) lam ≤ ∑ i ∈ R, lam := sum_le_sum fun i _ => min_le_right _ _
        _ = k * lam := by simp [hk]
    have eRc : ∑ i ∈ univ \ R, min (x i) lam ≤ ∑ i ∈ univ \ R, x i :=
      sum_le_sum fun i _ => min_le_left _ _
    linarith
  have hx2 := sum_sdiff (subset_univ R) (f := x)
  have hy2 := sum_sdiff (subset_univ T) (f := y)
  linarith [h lam]

/-- top-`k` sum characterization: from a majorization, compare set sums with sorted sums -/
lemma maj_sum_eq {n : ℕ} {x y : Fin n → ℝ} (h : Majorized x y) : ∑ i, x i = ∑ i, y i := by
  obtain ⟨σx, σy, -, -, hs, -⟩ := h
  rwa [Equiv.sum_comp σx x, Equiv.sum_comp σy y] at hs

lemma maj_pre_le {n : ℕ} {x y : Fin n → ℝ} (h : Majorized x y) (σx σy : Equiv.Perm (Fin n))
    (hx : Antitone (x ∘ σx)) (hy : Antitone (y ∘ σy)) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ pre n k, x (σx i) ≤ ∑ i ∈ pre n k, y (σy i) := by
  obtain ⟨σx', σy', hx', hy', hs, hle⟩ := h
  rw [sorted_sum_eq x σx σx' hx hx' k hk, sorted_sum_eq y σy σy' hy hy' k hk]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp [pre]
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact hle k hpos hlt
  · subst heq
    have e1 : pre k k = univ := by ext i; simp [pre]
    rw [e1]; exact hs.le

theorem majorized_trans {n : ℕ} {x y z : Fin n → ℝ} (h1 : Majorized x y) (h2 : Majorized y z) :
    Majorized x z := by
  obtain ⟨σx, hx⟩ := exists_antitone_perm x
  obtain ⟨σy, hy⟩ := exists_antitone_perm y
  obtain ⟨σz, hz⟩ := exists_antitone_perm z
  refine ⟨σx, σz, hx, hz, ?_, ?_⟩
  · rw [Equiv.sum_comp σx x, Equiv.sum_comp σz z, maj_sum_eq h1, maj_sum_eq h2]
  intro k _ hk
  exact (maj_pre_le h1 σx σy hx hy k hk.le).trans (maj_pre_le h2 σy σz hy hz k hk.le)

theorem majorized_refl {n : ℕ} (x : Fin n → ℝ) : Majorized x x := by
  obtain ⟨σ, hσ⟩ := exists_antitone_perm x
  exact ⟨σ, σ, hσ, hσ, rfl, fun _ _ _ => le_rfl⟩

lemma majorized_comp_left {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) (h : Majorized x y) :
    Majorized (x ∘ ρ) y := by
  obtain ⟨σx, σy, hx, hy, hs, hle⟩ := h
  refine ⟨ρ⁻¹ * σx, σy, ?_, hy, ?_, ?_⟩
  · have : (x ∘ ρ) ∘ ⇑(ρ⁻¹ * σx) = x ∘ σx := by
      funext i; simp [Equiv.Perm.coe_mul]
    rw [this]; exact hx
  · simpa [Equiv.Perm.coe_mul] using hs
  · intro k h1 h2; simpa [Equiv.Perm.coe_mul] using hle k h1 h2

lemma majorized_comp_right {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) (h : Majorized x y) :
    Majorized x (y ∘ ρ) := by
  obtain ⟨σx, σy, hx, hy, hs, hle⟩ := h
  refine ⟨σx, ρ⁻¹ * σy, hx, ?_, ?_, ?_⟩
  · have : (y ∘ ρ) ∘ ⇑(ρ⁻¹ * σy) = y ∘ σy := by
      funext i; simp [Equiv.Perm.coe_mul]
    rw [this]; exact hy
  · simpa [Equiv.Perm.coe_mul] using hs
  · intro k h1 h2; simpa [Equiv.Perm.coe_mul] using hle k h1 h2

lemma majorized_comp_left_iff {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) :
    Majorized (x ∘ ρ) y ↔ Majorized x y := by
  constructor
  · intro h
    have := majorized_comp_left ρ⁻¹ h
    have e : (x ∘ ρ) ∘ ⇑ρ⁻¹ = x := by funext i; simp
    rwa [e] at this
  · exact majorized_comp_left ρ

lemma majorized_comp_right_iff {n : ℕ} {x y : Fin n → ℝ} (ρ : Equiv.Perm (Fin n)) :
    Majorized x (y ∘ ρ) ↔ Majorized x y := by
  constructor
  · intro h
    have := majorized_comp_right ρ⁻¹ h
    have e : (y ∘ ρ) ∘ ⇑ρ⁻¹ = y := by funext i; simp
    rwa [e] at this
  · exact majorized_comp_right ρ

end WFLib


open Finset

namespace WaterFillingMinimax
namespace WFLib

/-! ## Runs of a policy -/

lemma histLoad_append {n : ℕ} (h : History n) (p : Request n × (Fin n → ℝ)) :
    histLoad (h ++ [p]) = histLoad h + p.2 := by
  simp [histLoad]

lemma loadAt_zero {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) : loadAt A E 0 = 0 := by
  simp [loadAt]

lemma loadAt_succ {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (k : ℕ) (hk : k < m) :
    loadAt A E (k + 1) = loadAt A E k + alloc A E ⟨k, hk⟩ := by
  unfold loadAt
  have : univ.filter (fun t : Fin m => t.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter (fun t : Fin m => t.val < k)) := by
    ext t; simp [Fin.ext_iff]; omega
  rw [this, sum_insert (by simp)]; abel

lemma loadAt_of_le {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (k : ℕ) (hk : m ≤ k) :
    loadAt A E k = load A E := by
  unfold loadAt load
  congr 1; ext t; simp; omega

lemma histLoad_runHist {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) :
    ∀ k, k ≤ m → histLoad (runHist A E k) = loadAt A E k := by
  intro k
  induction k with
  | zero => intro _; simp [runHist, histLoad, loadAt_zero]
  | succ k ih =>
    intro hk
    have hk' : k < m := hk
    rw [runHist, dif_pos hk', histLoad_append, ih hk'.le, loadAt_succ A E k hk']
    rfl

lemma wfAlloc_eq {n m : ℕ} (E : Fin m → Request n) (t : Fin m) :
    wfAlloc E t = wfStep (E t).N (E t).q (loadAt wfPolicy E t.val) := by
  simp only [wfAlloc, alloc, wfPolicy]
  rw [histLoad_runHist wfPolicy E t.val t.isLt.le]

lemma WF_eq_loadAt {n m : ℕ} (E : Fin m → Request n) : WF E = loadAt wfPolicy E m :=
  (loadAt_of_le _ _ _ le_rfl).symm

/-! ## The water level -/

/-- the water function -/
noncomputable def wfun {n : ℕ} (N : Finset (Fin n)) (ℓ : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ∑ i ∈ N, max (lam - ℓ i) 0

lemma wfun_mono {n : ℕ} (N : Finset (Fin n)) (ℓ : Fin n → ℝ) : Monotone (wfun N ℓ) := by
  intro a b hab
  apply sum_le_sum; intro i _
  exact max_le_max (by linarith) le_rfl

lemma wfun_add_le {n : ℕ} (N : Finset (Fin n)) (ℓ : Fin n → ℝ) (lam d : ℝ) (hd : 0 ≤ d) :
    wfun N ℓ (lam + d) ≤ wfun N ℓ lam + N.card * d := by
  unfold wfun
  have : ∑ i ∈ N, max (lam + d - ℓ i) 0 ≤ ∑ i ∈ N, (max (lam - ℓ i) 0 + d) := by
    apply sum_le_sum; intro i _
    apply max_le
    · have := le_max_left (lam - ℓ i) 0; linarith
    · have := le_max_right (lam - ℓ i) 0; linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
  exact this

lemma wfun_continuous {n : ℕ} (N : Finset (Fin n)) (ℓ : Fin n → ℝ) : Continuous (wfun N ℓ) := by
  unfold wfun; fun_prop

lemma waterLevel_spec {n : ℕ} (N : Finset (Fin n)) (hN : N.Nonempty) (q : ℝ) (hq : 0 ≤ q)
    (ℓ : Fin n → ℝ) : wfun N ℓ (waterLevel N q ℓ) = q := by
  set S := {lam : ℝ | ∑ i ∈ N, max (lam - ℓ i) 0 ≤ q} with hS
  obtain ⟨i0, hi0⟩ := hN
  have hne : S.Nonempty := by
    refine ⟨N.inf' ⟨i0, hi0⟩ ℓ, ?_⟩
    simp only [hS, Set.mem_ofPred_eq]
    have : ∑ i ∈ N, max (N.inf' ⟨i0, hi0⟩ ℓ - ℓ i) 0 = 0 := by
      apply sum_eq_zero; intro i hi
      have := inf'_le ℓ hi
      simp [this]
    rw [this]; exact hq
  have hbdd : BddAbove S := by
    refine ⟨q + ℓ i0, ?_⟩
    intro lam hlam
    simp only [hS, Set.mem_ofPred_eq] at hlam
    have h1 : max (lam - ℓ i0) 0 ≤ ∑ i ∈ N, max (lam - ℓ i) 0 :=
      single_le_sum (f := fun i => max (lam - ℓ i) 0) (fun i _ => le_max_right _ _) hi0
    have := le_max_left (lam - ℓ i0) 0
    linarith
  have hclosed : IsClosed S := isClosed_le (wfun_continuous N ℓ) continuous_const
  have hmem : waterLevel N q ℓ ∈ S := hclosed.csSup_mem hne hbdd
  have hle : wfun N ℓ (waterLevel N q ℓ) ≤ q := hmem
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  set L := waterLevel N q ℓ
  set d := (q - wfun N ℓ L) / (N.card + 1)
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have h1 := wfun_add_le N ℓ L d hd.le
  have h2 : (N.card : ℝ) * d < q - wfun N ℓ L := by
    have : (N.card : ℝ) * d < (N.card + 1) * d := by nlinarith
    have e : ((N.card : ℝ) + 1) * d = q - wfun N ℓ L := by
      simp only [d]; field_simp
    linarith
  have hin : L + d ∈ S := by
    show wfun N ℓ (L + d) ≤ q
    linarith
  have := le_csSup hbdd hin
  have hL : sSup S = L := rfl
  linarith

lemma waterLevel_nonneg {n : ℕ} (N : Finset (Fin n)) (hN : N.Nonempty) (q : ℝ) (hq : 0 ≤ q)
    (ℓ : Fin n → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) : 0 ≤ waterLevel N q ℓ := by
  set S := {lam : ℝ | ∑ i ∈ N, max (lam - ℓ i) 0 ≤ q}
  obtain ⟨i0, hi0⟩ := hN
  have hbdd : BddAbove S := by
    refine ⟨q + ℓ i0, ?_⟩
    intro lam hlam
    simp only [S, Set.mem_ofPred_eq] at hlam
    have h1 : max (lam - ℓ i0) 0 ≤ ∑ i ∈ N, max (lam - ℓ i) 0 :=
      single_le_sum (f := fun i => max (lam - ℓ i) 0) (fun i _ => le_max_right _ _) hi0
    have := le_max_left (lam - ℓ i0) 0
    linarith
  have h0 : (0 : ℝ) ∈ S := by
    simp only [S, Set.mem_ofPred_eq]
    have : ∑ i ∈ N, max (0 - ℓ i) 0 = 0 := by
      apply sum_eq_zero; intro i _; have := hℓ i; simp; linarith
    rw [this]; exact hq
  exact le_csSup hbdd h0

lemma wfStep_nonneg {n : ℕ} (N : Finset (Fin n)) (q : ℝ) (ℓ : Fin n → ℝ) (i : Fin n) :
    0 ≤ wfStep N q ℓ i := by
  unfold wfStep; split_ifs <;> simp

lemma wfStep_out {n : ℕ} (N : Finset (Fin n)) (q : ℝ) (ℓ : Fin n → ℝ) (i : Fin n) (hi : i ∉ N) :
    wfStep N q ℓ i = 0 := by
  unfold wfStep; simp [hi]

lemma wfStep_sum {n : ℕ} (N : Finset (Fin n)) (hN : N.Nonempty) (q : ℝ) (hq : 0 ≤ q)
    (ℓ : Fin n → ℝ) : ∑ i, wfStep N q ℓ i = q := by
  unfold wfStep
  rw [← sum_filter]
  have : univ.filter (fun i => i ∈ N) = N := by ext; simp
  rw [this]
  exact waterLevel_spec N hN q hq ℓ

lemma wfStep_mem {n : ℕ} (N : Finset (Fin n)) (hN : N.Nonempty) (q : ℝ) (hq : 0 ≤ q)
    (ℓ : Fin n → ℝ) : wfStep N q ℓ ∈ feasibleSet N q :=
  ⟨fun i => wfStep_nonneg N q ℓ i, fun i hi => wfStep_out N q ℓ i hi, wfStep_sum N hN q hq ℓ⟩

lemma wfStep_add_of_mem {n : ℕ} (N : Finset (Fin n)) (q : ℝ) (ℓ : Fin n → ℝ) (i : Fin n)
    (hi : i ∈ N) : ℓ i + wfStep N q ℓ i = max (waterLevel N q ℓ) (ℓ i) := by
  unfold wfStep; simp only [hi, if_true]
  rcases le_total (waterLevel N q ℓ) (ℓ i) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

lemma wfStep_pos {n : ℕ} (N : Finset (Fin n)) (q : ℝ) (ℓ : Fin n → ℝ) (i : Fin n)
    (hi : 0 < wfStep N q ℓ i) : i ∈ N ∧ ℓ i + wfStep N q ℓ i = waterLevel N q ℓ := by
  have hiN : i ∈ N := by
    by_contra h; rw [wfStep_out N q ℓ i h] at hi; exact lt_irrefl _ hi
  refine ⟨hiN, ?_⟩
  rw [wfStep_add_of_mem N q ℓ i hiN]
  unfold wfStep at hi; simp only [hiN, if_true] at hi
  have : ℓ i < waterLevel N q ℓ := by
    by_contra h; push Not at h; rw [max_eq_right (by linarith)] at hi; exact lt_irrefl _ hi
  exact max_eq_left this.le

/-- If the load is constant on `N`, water-filling splits `q` uniformly. -/
lemma wfStep_const {n : ℕ} (N : Finset (Fin n)) (hN : N.Nonempty) (q : ℝ) (hq : 0 ≤ q)
    (ℓ : Fin n → ℝ) (c : ℝ) (hc : ∀ i ∈ N, ℓ i = c) (i : Fin n) (hi : i ∈ N) :
    wfStep N q ℓ i = q / N.card := by
  have hs := waterLevel_spec N hN q hq ℓ
  unfold wfun at hs
  have e : ∀ j ∈ N, max (waterLevel N q ℓ - ℓ j) 0 = max (waterLevel N q ℓ - c) 0 := by
    intro j hj; rw [hc j hj]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul] at hs
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
  unfold wfStep; simp only [hi, if_true]
  rw [hc i hi]
  field_simp
  linarith


/-! ## Water-filling dynamics on a sequence -/

/-- sequences with non-empty neighbourhoods and nonnegative quantities -/
def Good {n m : ℕ} (E : Fin m → Request n) : Prop := ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q

/-- the water level at step `t` -/
noncomputable def lev {n m : ℕ} (E : Fin m → Request n) (t : Fin m) : ℝ :=
  waterLevel (E t).N (E t).q (loadAt wfPolicy E t.val)

lemma wfAlloc_nonneg {n m : ℕ} (E : Fin m → Request n) (t : Fin m) (i : Fin n) :
    0 ≤ wfAlloc E t i := by
  rw [wfAlloc_eq]; exact wfStep_nonneg _ _ _ _

lemma wfAlloc_out {n m : ℕ} (E : Fin m → Request n) (t : Fin m) (i : Fin n) (hi : i ∉ (E t).N) :
    wfAlloc E t i = 0 := by
  rw [wfAlloc_eq]; exact wfStep_out _ _ _ _ hi

lemma wfAlloc_sum {n m : ℕ} (E : Fin m → Request n) (hE : Good E) (t : Fin m) :
    ∑ i, wfAlloc E t i = (E t).q := by
  rw [wfAlloc_eq]; exact wfStep_sum _ (hE t).1 _ (hE t).2 _

lemma wfAlloc_mem {n m : ℕ} (E : Fin m → Request n) (hE : Good E) (t : Fin m) :
    wfAlloc E t ∈ feasibleSet (E t).N (E t).q :=
  ⟨fun i => wfAlloc_nonneg E t i, fun i hi => wfAlloc_out E t i hi, wfAlloc_sum E hE t⟩

lemma loadAt_apply {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (k : ℕ) (i : Fin n) :
    loadAt A E k i = ∑ t ∈ univ.filter (fun t : Fin m => t.val < k), alloc A E t i := by
  simp [loadAt, Finset.sum_apply]

lemma wfload_nonneg {n m : ℕ} (E : Fin m → Request n) (k : ℕ) (i : Fin n) :
    0 ≤ loadAt wfPolicy E k i := by
  rw [loadAt_apply]; exact sum_nonneg fun t _ => wfAlloc_nonneg E t i

lemma wfload_mono {n m : ℕ} (E : Fin m → Request n) (i : Fin n) {k k' : ℕ} (h : k ≤ k') :
    loadAt wfPolicy E k i ≤ loadAt wfPolicy E k' i := by
  rw [loadAt_apply, loadAt_apply]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t; simp; omega
  · intro t _ _; exact wfAlloc_nonneg E t i

lemma wfload_le_WF {n m : ℕ} (E : Fin m → Request n) (k : ℕ) (i : Fin n) :
    loadAt wfPolicy E k i ≤ WF E i := by
  rw [WF, ← loadAt_of_le wfPolicy E (max k m) (le_max_right _ _)]
  exact wfload_mono E i (le_max_left _ _)

lemma wfload_succ {n m : ℕ} (E : Fin m → Request n) (t : Fin m) (i : Fin n) :
    loadAt wfPolicy E (t.val + 1) i = loadAt wfPolicy E t.val i + wfAlloc E t i := by
  rw [loadAt_succ wfPolicy E t.val t.isLt]; rfl

lemma wfload_succ_of_pos {n m : ℕ} (E : Fin m → Request n) (t : Fin m) (i : Fin n)
    (h : 0 < wfAlloc E t i) : i ∈ (E t).N ∧ loadAt wfPolicy E (t.val + 1) i = lev E t := by
  rw [wfAlloc_eq] at h
  obtain ⟨h1, h2⟩ := wfStep_pos _ _ _ i h
  refine ⟨h1, ?_⟩
  rw [wfload_succ, wfAlloc_eq]; exact h2

lemma lev_le_wfload_of_mem {n m : ℕ} (E : Fin m → Request n) (t : Fin m) (i : Fin n)
    (hi : i ∈ (E t).N) : lev E t ≤ loadAt wfPolicy E (t.val + 1) i := by
  rw [wfload_succ, wfAlloc_eq, wfStep_add_of_mem _ _ _ i hi]
  exact le_max_left _ _

lemma lev_le_WF_of_mem {n m : ℕ} (E : Fin m → Request n) (t : Fin m) (i : Fin n)
    (hi : i ∈ (E t).N) : lev E t ≤ WF E i :=
  (lev_le_wfload_of_mem E t i hi).trans (wfload_le_WF E _ i)

lemma lev_nonneg {n m : ℕ} (E : Fin m → Request n) (hE : Good E) (t : Fin m) : 0 ≤ lev E t :=
  waterLevel_nonneg _ (hE t).1 _ (hE t).2 _ (fun i => wfload_nonneg E _ i)

/-- the mass a node receives from steps of level at most `lam` is at most `lam` -/
lemma mass_le_lam {n m : ℕ} (E : Fin m → Request n) (i : Fin n) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ k : ℕ, ∑ t ∈ univ.filter (fun t : Fin m => t.val < k ∧ lev E t ≤ lam), wfAlloc E t i ≤ lam := by
  intro k
  induction k with
  | zero => simp; exact hlam
  | succ k ih =>
    by_cases hk : k < m
    · set t : Fin m := ⟨k, hk⟩
      by_cases hl : lev E t ≤ lam
      · have e : univ.filter (fun s : Fin m => s.val < k + 1 ∧ lev E s ≤ lam) =
            insert t (univ.filter (fun s : Fin m => s.val < k ∧ lev E s ≤ lam)) := by
          ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, t, Fin.ext_iff]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
            · exact Or.inr ⟨h, h2⟩
            · exact Or.inl h
          · rintro (h | ⟨h1, h2⟩)
            · refine ⟨by omega, ?_⟩
              have : s = t := Fin.ext h
              rw [this]; exact hl
            · exact ⟨by omega, h2⟩
        rw [e, sum_insert (by simp [t])]
        rcases (wfAlloc_nonneg E t i).lt_or_eq with hp | hz
        · have hsub : ∑ s ∈ univ.filter (fun s : Fin m => s.val < k ∧ lev E s ≤ lam), wfAlloc E s i
              ≤ loadAt wfPolicy E k i := by
            rw [loadAt_apply]
            apply sum_le_sum_of_subset_of_nonneg
            · intro s; simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1
            · intro s _ _; exact wfAlloc_nonneg E s i
          have h1 := wfload_succ E t i
          have h2 := (wfload_succ_of_pos E t i hp).2
          simp only [t] at h1 h2
          linarith
        · rw [← hz]; linarith
      · have e : univ.filter (fun s : Fin m => s.val < k + 1 ∧ lev E s ≤ lam) =
            univ.filter (fun s : Fin m => s.val < k ∧ lev E s ≤ lam) := by
          ext s; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
            · exact h
            · exfalso; apply hl; have : s = t := Fin.ext h
              rw [← this]; exact h2
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        rw [e]; exact ih
    · have e : univ.filter (fun s : Fin m => s.val < k + 1 ∧ lev E s ≤ lam) =
          univ.filter (fun s : Fin m => s.val < k ∧ lev E s ≤ lam) := by
        ext s; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      rw [e]; exact ih

/-! ## Water-filling on nested sequences -/

lemma nested_wfAlloc_mem {n m : ℕ} (E : Fin m → Request n) (hE : Good E) (hn : IsNested E) :
    ∀ t : Fin m, ∀ i ∈ (E t).N, wfAlloc E t i = (E t).q / (E t).N.card := by
  suffices H : ∀ k : ℕ, ∀ t : Fin m, t.val = k → ∀ i ∈ (E t).N,
      wfAlloc E t i = (E t).q / (E t).N.card from fun t => H t.val t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t htk
    have hc : ∀ i ∈ (E t).N, loadAt wfPolicy E t.val i =
        ∑ s ∈ univ.filter (fun s : Fin m => s.val < t.val), (E s).q / (E s).N.card := by
      intro i hi
      rw [loadAt_apply]
      apply sum_congr rfl
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      exact ih s.val (htk ▸ hs) s rfl i (hn s t (le_of_lt hs) hi)
    intro i hi
    rw [wfAlloc_eq]
    exact wfStep_const _ (hE t).1 _ (hE t).2 _ _ hc i hi

lemma nested_wfAlloc {n m : ℕ} (E : Fin m → Request n) (hE : Good E) (hn : IsNested E)
    (t : Fin m) (i : Fin n) :
    wfAlloc E t i = if i ∈ (E t).N then (E t).q / (E t).N.card else 0 := by
  split_ifs with h
  · exact nested_wfAlloc_mem E hE hn t i h
  · exact wfAlloc_out E t i h

lemma WF_apply {n m : ℕ} (E : Fin m → Request n) (i : Fin n) : WF E i = ∑ t, wfAlloc E t i := by
  simp [WF, load, Finset.sum_apply, wfAlloc]

lemma nested_WF {n m : ℕ} (E : Fin m → Request n) (hE : Good E) (hn : IsNested E) (i : Fin n) :
    WF E i = ∑ t, if i ∈ (E t).N then (E t).q / (E t).N.card else 0 := by
  rw [WF_apply]; exact sum_congr rfl fun t _ => nested_wfAlloc E hE hn t i

/-- total water-filling load of a set on a nested sequence -/
lemma nested_WF_set {n m : ℕ} (E : Fin m → Request n) (hE : Good E) (hn : IsNested E)
    (R : Finset (Fin n)) :
    ∑ i ∈ R, WF E i = ∑ t, (E t).q * (R ∩ (E t).N).card / (E t).N.card := by
  simp_rw [nested_WF E hE hn]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : R.filter (fun i => i ∈ (E t).N) = R ∩ (E t).N := by ext; simp
  rw [this]; ring

end WFLib
end WaterFillingMinimax


open Finset RetailVariety.Fashion

namespace WaterFillingMinimax
namespace F2

lemma feasible_le {n : ℕ} {N : Finset (Fin n)} {q : ℝ} {x : Fin n → ℝ} (hx : x ∈ feasibleSet N q)
    (i : Fin n) : x i ≤ q := by
  obtain ⟨h0, -, hs⟩ := hx
  rw [← hs]
  exact single_le_sum (f := x) (fun j _ => h0 j) (mem_univ i)

lemma allocSet_closed {n m : ℕ} (E : Fin m → Request n) :
    IsClosed {x : Fin m → Fin n → ℝ | FeasibleAlloc E x} := by
  have e : {x : Fin m → Fin n → ℝ | FeasibleAlloc E x} =
      (⋂ t, ⋂ i, {x : Fin m → Fin n → ℝ | 0 ≤ x t i}) ∩
      (⋂ t, ⋂ i, {x : Fin m → Fin n → ℝ | i ∉ (E t).N → x t i = 0}) ∩
      (⋂ t, {x : Fin m → Fin n → ℝ | ∑ i, x t i = (E t).q}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, FeasibleAlloc, feasibleSet,
      Nonneg]
    constructor
    · intro h; exact ⟨⟨fun t => (h t).1, fun t => (h t).2.1⟩, fun t => (h t).2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ t; exact ⟨h1 t, h2 t, h3 t⟩
  rw [e]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · refine isClosed_iInter fun t => isClosed_iInter fun i => ?_
    by_cases hi : i ∈ (E t).N
    · simp [hi]
    · simp only [hi, not_false_eq_true, forall_const]
      exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const

lemma allocSet_compact {n m : ℕ} (E : Fin m → Request n) :
    IsCompact {x : Fin m → Fin n → ℝ | FeasibleAlloc E x} := by
  have hK : IsCompact (Set.pi Set.univ fun t : Fin m => Set.pi Set.univ fun _ : Fin n =>
      Set.Icc (0 : ℝ) (E t).q) :=
    isCompact_univ_pi fun t => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (allocSet_closed E) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro t i
  exact ⟨(hx t).1 i, feasible_le (hx t) i⟩

lemma allocSet_nonempty {n m : ℕ} (E : Fin m → Request n) (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    {x : Fin m → Fin n → ℝ | FeasibleAlloc E x}.Nonempty := by
  classical
  refine ⟨fun t i => if i = (hE t).1.choose then (E t).q else 0, ?_⟩
  intro t
  refine ⟨?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> simp [(hE t).2]
  · intro i hi; dsimp only
    rw [if_neg]; intro h; exact hi (h ▸ (hE t).1.choose_spec)
  · simp

/-- the sum-of-squares potential -/
noncomputable def phi {n m : ℕ} (x : Fin m → Fin n → ℝ) : ℝ := ∑ i, (∑ t, x t i) ^ 2

lemma phi_continuous {n m : ℕ} : Continuous (phi : (Fin m → Fin n → ℝ) → ℝ) := by
  unfold phi; fun_prop

/-- exchange property of a minimizer -/
lemma exchange {n m : ℕ} (E : Fin m → Request n) (x : Fin m → Fin n → ℝ) (hx : FeasibleAlloc E x)
    (hmin : ∀ y, FeasibleAlloc E y → phi x ≤ phi y) (t : Fin m) (i j : Fin n)
    (hj : 0 < x t j) (hi : i ∈ (E t).N) : ∑ s, x s j ≤ ∑ s, x s i := by
  classical
  by_contra hlt
  push Not at hlt
  set ℓ : Fin n → ℝ := fun k => ∑ s, x s k with hℓ
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  have hjN : j ∈ (E t).N := by
    by_contra h; rw [(hx t).2.1 j h] at hj; exact lt_irrefl _ hj
  set D := ℓ j - ℓ i with hD
  have hDpos : 0 < D := by simp only [hD, hℓ]; linarith
  set ε := min (x t j) (D / 2) with hε
  have hεpos : 0 < ε := lt_min hj (by linarith)
  have hε1 : ε ≤ x t j := min_le_left _ _
  have hε2 : ε ≤ D / 2 := min_le_right _ _
  set d : Fin n → ℝ := fun k => (if k = i then ε else 0) - (if k = j then ε else 0) with hd
  set y : Fin m → Fin n → ℝ := fun s k => x s k + if s = t then d k else 0 with hy
  have hyF : FeasibleAlloc E y := by
    intro s
    by_cases hst : s = t
    · subst hst
      refine ⟨?_, ?_, ?_⟩
      · intro k
        simp only [hy, hd, if_true]
        by_cases hki : k = i
        · subst hki; simp [hij]; have := (hx s).1 k; linarith
        · by_cases hkj : k = j
          · subst hkj; simp [hki]; linarith
          · simp [hki, hkj]; exact (hx s).1 k
      · intro k hk
        have hki : k ≠ i := by rintro rfl; exact hk hi
        have hkj : k ≠ j := by rintro rfl; exact hk hjN
        simp [hy, hd, hki, hkj, (hx s).2.1 k hk]
      · simp only [hy, hd, if_true, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ]
        rw [(hx s).2.2]; ring
    · have : y s = x s := by funext k; simp [hy, hst]
      rw [this]; exact hx s
  have hly : ∀ k, ∑ s, y s k = ℓ k + d k := by
    intro k; simp [hy, sum_add_distrib, hℓ]
  have hphi : phi y = phi x + 2 * ε * (ℓ i - ℓ j) + 2 * ε ^ 2 := by
    unfold phi
    simp_rw [hly]
    have e1 : ∀ k, (ℓ k + d k) ^ 2 = ℓ k ^ 2 + (2 * ℓ k * d k + d k ^ 2) := fun k => by ring
    simp_rw [e1]
    rw [sum_add_distrib, sum_add_distrib]
    have e2 : ∑ k, 2 * ℓ k * d k = 2 * ε * (ℓ i - ℓ j) := by
      simp only [hd, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      ring
    have e3 : ∑ k, d k ^ 2 = 2 * ε ^ 2 := by
      have : ∀ k, d k ^ 2 = (if k = i then ε ^ 2 else 0) + (if k = j then ε ^ 2 else 0) := by
        intro k
        simp only [hd]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      simp_rw [this]
      rw [sum_add_distrib]; simp; ring
    rw [e2, e3]
    have : (fun k => (∑ s, x s k)) = ℓ := rfl
    simp only [hℓ]; ring
  have := hmin y hyF
  rw [hphi] at this
  have : ε * D ≤ 0 := by nlinarith
  nlinarith

theorem exists_isOPT {n m : ℕ} (E : Fin m → Request n) (hE : ∀ t, (E t).N.Nonempty ∧ 0 ≤ (E t).q) :
    ∃ ℓ, IsOPT E ℓ := by
  classical
  obtain ⟨x, hx, hmin⟩ := (allocSet_compact E).exists_isMinOn (allocSet_nonempty E hE)
    phi_continuous.continuousOn
  have hmin' : ∀ y, FeasibleAlloc E y → phi x ≤ phi y := fun y hy => hmin hy
  have hx' : FeasibleAlloc E x := hx
  refine ⟨∑ t, x t, ⟨x, hx', rfl⟩, ?_⟩
  rintro ℓ' ⟨y, hy, rfl⟩
  have happ : ∀ (z : Fin m → Fin n → ℝ) (k : Fin n), (∑ t, z t) k = ∑ t, z t k := by
    intro z k; simp [Finset.sum_apply]
  have htot : ∀ z : Fin m → Fin n → ℝ, FeasibleAlloc E z → ∑ k, (∑ t, z t) k = ∑ t, (E t).q := by
    intro z hz
    simp_rw [happ]; rw [sum_comm]
    exact sum_congr rfl fun t _ => (hz t).2.2
  apply WFLib.majorized_of_min (by rw [htot x hx', htot y hy])
  intro lam
  simp_rw [happ]
  set ℓ : Fin n → ℝ := fun k => ∑ t, x t k with hℓ
  set L := univ.filter (fun k : Fin n => ℓ k < lam) with hL
  -- bound for ℓ'
  have h1 : ∑ k, min (∑ t, y t k) lam ≤ ∑ k ∈ L, ∑ t, y t k + ∑ k ∈ univ \ L, lam := by
    rw [← sum_sdiff (subset_univ L), add_comm]
    exact add_le_add (sum_le_sum fun k _ => min_le_left _ _) (sum_le_sum fun k _ => min_le_right _ _)
  have h2 : ∑ k, min (ℓ k) lam = ∑ k ∈ L, ℓ k + ∑ k ∈ univ \ L, lam := by
    rw [← sum_sdiff (subset_univ L), add_comm]
    congr 1
    · exact sum_congr rfl fun k hk => by
        simp only [hL, mem_filter, mem_univ, true_and] at hk; exact min_eq_left hk.le
    · exact sum_congr rfl fun k hk => by
        simp only [hL, mem_sdiff, mem_univ, mem_filter, true_and, not_lt] at hk; exact min_eq_right hk
  have h3 : ∑ k ∈ L, ∑ t, y t k ≤ ∑ k ∈ L, ℓ k := by
    simp only [hℓ]
    rw [sum_comm, sum_comm (s := L)]
    apply sum_le_sum
    intro t _
    by_cases hc : ∃ i ∈ (E t).N, i ∈ L
    · obtain ⟨i, hiN, hiL⟩ := hc
      have hxL : ∑ k ∈ L, x t k = (E t).q := by
        rw [← (hx' t).2.2, ← sum_sdiff (subset_univ L)]
        have : ∑ k ∈ univ \ L, x t k = 0 := by
          apply sum_eq_zero
          intro k hk
          rcases ((hx' t).1 k).lt_or_eq with hp | hz
          · exfalso
            have := exchange E x hx' hmin' t i k hp hiN
            simp only [hL, mem_sdiff, mem_univ, mem_filter, true_and, not_lt] at hk
            simp only [hL, mem_filter, mem_univ, true_and] at hiL
            simp only [hℓ] at hk hiL
            linarith
          · exact hz.symm
        rw [this, zero_add]
      rw [hxL, ← (hy t).2.2]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ L) fun k _ _ => (hy t).1 k
    · push Not at hc
      have : ∑ k ∈ L, y t k = 0 := by
        apply sum_eq_zero; intro k hk
        exact (hy t).2.1 k (fun hkN => hc k hkN hk)
      rw [this]
      exact sum_nonneg fun k _ => (hx' t).1 k
  have : (fun k => ∑ t, x t k) = ℓ := rfl
  rw [show (∑ k, min (∑ t, x t k) lam) = ∑ k, min (ℓ k) lam from rfl, h2]
  linarith

end F2
end WaterFillingMinimax


open Finset RetailVariety.Fashion

namespace WaterFillingMinimax
namespace CM

lemma isOPT_OPT {n m : ℕ} (E : Fin m → Request n) (h : ∃ ℓ, IsOPT E ℓ) : IsOPT E (OPT E) := by
  unfold OPT; rw [dif_pos h]; exact Classical.choose_spec h

lemma loadSet_apply {n m : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin n) : (∑ t, x t) k = ∑ t, x t k := by
  simp [Finset.sum_apply]

lemma loadSet_nonneg {n m : ℕ} {E : Fin m → Request n} {ℓ : Fin n → ℝ} (h : ℓ ∈ loadSet E)
    (i : Fin n) : 0 ≤ ℓ i := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [loadSet_apply]; exact sum_nonneg fun t _ => (hx t).1 i

lemma loadSet_sum {n m : ℕ} {E : Fin m → Request n} {ℓ : Fin n → ℝ} (h : ℓ ∈ loadSet E) :
    ∑ i, ℓ i = ∑ t, (E t).q := by
  obtain ⟨x, hx, rfl⟩ := h
  simp_rw [loadSet_apply]; rw [sum_comm]
  exact sum_congr rfl fun t _ => (hx t).2.2

/-- sum of a set of loads is bounded by the supply of the online nodes touching it -/
lemma loadSet_set_le {n m : ℕ} {E : Fin m → Request n} {x : Fin m → Fin n → ℝ}
    (hx : FeasibleAlloc E x) (B : Finset (Fin n)) (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ t, ¬ P t → ∀ i ∈ B, i ∉ (E t).N) :
    ∑ i ∈ B, (∑ t, x t) i ≤ ∑ t ∈ univ.filter P, (E t).q := by
  simp_rw [loadSet_apply]
  rw [sum_comm, ← sum_filter_add_sum_filter_not univ P]
  have h0 : ∑ t ∈ univ.filter (fun t => ¬ P t), ∑ i ∈ B, x t i = 0 := by
    apply sum_eq_zero; intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    exact sum_eq_zero fun i hi => (hx t).2.1 i (hP t ht i hi)
  rw [h0, add_zero]
  apply sum_le_sum; intro t _
  rw [← (hx t).2.2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => (hx t).1 i

/-- the minimum of a majorized vector is at least the minimum of the majorizing one -/
lemma maj_min {n : ℕ} {x y : Fin n → ℝ} (h : Majorized x y) (c : ℝ) (hy : ∀ j, c ≤ y j) :
    ∀ i, c ≤ x i := by
  intro i
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact i.elim0)
  obtain ⟨σx, hσx⟩ := WFLib.exists_antitone_perm x
  obtain ⟨σy, hσy⟩ := WFLib.exists_antitone_perm y
  have h1 := WFLib.maj_pre_le h σx σy hσx hσy (n - 1) (by omega)
  have hs := WFLib.maj_sum_eq h
  let a : Fin n := ⟨n - 1, by omega⟩
  have hsplit : ∀ z : Fin n → ℝ, ∀ σ : Equiv.Perm (Fin n),
      ∑ j, z j = ∑ j ∈ WFLib.pre n (n - 1), z (σ j) + z (σ a) := by
    intro z σ
    rw [← Equiv.sum_comp σ z]
    have : (univ : Finset (Fin n)) = insert a (WFLib.pre n (n - 1)) := by
      ext j; simp [WFLib.pre, a, Fin.ext_iff]; omega
    rw [this, sum_insert (by simp [WFLib.pre, a]), add_comm]
  have e1 := hsplit x σx
  have e2 := hsplit y σy
  have hxa : x (σx a) ≤ x i := by
    have := hσx (show σx.symm i ≤ a by rw [Fin.le_def]; simp [a]; omega)
    simpa using this
  have := hy (σy a)
  linarith

/-- sum of the `j` smallest entries is at most the sum over any `j`-set -/
lemma sum_sort_le {n : ℕ} (x : Fin n → ℝ) (B : Finset (Fin n)) :
    ∑ i ∈ WFLib.pre n B.card, x (Tuple.sort x i) ≤ ∑ i ∈ B, x i := by
  have hm := Tuple.monotone_sort x
  have ha : Antitone ((fun i => -x i) ∘ Tuple.sort x) := fun a b hab => by
    simp only [Function.comp_apply, neg_le_neg_iff]; exact hm hab
  have := WFLib.sum_le_top (fun i => -x i) (Tuple.sort x) ha B
  simp only [sum_neg_distrib, neg_le_neg_iff] at this
  exact this

/-- comparison of threshold sums -/
lemma threshold_le {ι κ : Type} [Fintype ι] [Fintype κ] (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hg : Monotone g) (N : ℕ) (p : ι → ℝ) (d : ι → ℕ) (q : κ → ℝ) (c : κ → ℕ)
    (hp : ∀ t, 0 ≤ p t) (hd : ∀ t, d t ≤ N) (hc : ∀ s, c s ≤ N)
    (h : ∀ r, ∑ t ∈ univ.filter (fun t => r < d t), p t ≤ ∑ s ∈ univ.filter (fun s => r < c s), q s) :
    ∑ t, p t * g (d t) ≤ ∑ s, q s * g (c s) := by
  set δ : ℕ → ℝ := fun r => g (r + 1) - g r
  have hδ : ∀ r, 0 ≤ δ r := fun r => by simp only [δ]; linarith [hg (Nat.le_succ r)]
  have hrep : ∀ a, a ≤ N → g a = ∑ r ∈ range (N + 1), if r < a then δ r else 0 := by
    intro a ha
    rw [← sum_filter]
    have : (range (N + 1)).filter (fun r => r < a) = range a := by
      ext r; simp; omega
    rw [this, sum_range_sub (fun r => g r) a, hg0, sub_zero]
  have e1 : ∀ (α : Type) [Fintype α] (w : α → ℝ) (e : α → ℕ), (∀ a, e a ≤ N) →
      ∑ t, w t * g (e t) = ∑ r ∈ range (N + 1), δ r * ∑ t ∈ univ.filter (fun t => r < e t), w t := by
    intro α _ w e he
    simp_rw [fun t => hrep (e t) (he t), mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [sum_filter]
    apply sum_congr rfl; intro t _
    split_ifs <;> ring
  rw [e1 ι p d hd, e1 κ q c hc]
  apply sum_le_sum; intro r _
  exact mul_le_mul_of_nonneg_left (h r) (hδ r)

end CM
end WaterFillingMinimax


open Finset RetailVariety.Fashion

namespace WaterFillingMinimax
namespace T3

lemma card_ge {n : ℕ} (a : ℕ) : (univ.filter (fun i : Fin n => a ≤ i.val)).card = n - a := by
  have h1 : univ.filter (fun i : Fin n => a ≤ i.val) = univ \ WFLib.pre n a := by
    ext i; simp [WFLib.pre]
  rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have := @Fin.card_filter_val_lt n a
  simp only [WFLib.pre]; rw [this]; omega

lemma good_of_seq {n m : ℕ} {q : ℝ} {E : Fin m → Request n} (h : InSeqClass q E) : WFLib.Good E :=
  fun t => ⟨(h.1 t).1, (h.1 t).2.le⟩

lemma upperTri_good {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : WFLib.Good (upperTri w) :=
  fun t => ⟨⟨t, by simp [upperTri]⟩, hw t⟩

lemma upperTri_nested {n : ℕ} (w : Fin n → ℝ) : IsNested (upperTri w) := by
  intro s t hst i hi
  simp only [upperTri, mem_filter, mem_univ, true_and] at *
  exact le_trans hst hi

lemma single_mem_loadSet {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    w ∈ loadSet (upperTri w) := by
  classical
  refine ⟨fun t => Pi.single t (w t), ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = t
      · subst h; simp [hw i]
      · simp [h]
    · intro i hi
      have : i ≠ t := by rintro rfl; exact hi (by simp [upperTri])
      simp [this]
    · simp [upperTri]
  · exact (Finset.univ_sum_single w).symm

/-- the identity of a monotone vector is majorization-minimal on its upper-triangular sequence -/
lemma upperTri_min {n : ℕ} (w : Fin n → ℝ) (hw : Monotone w) (ℓ' : Fin n → ℝ)
    (hℓ' : ℓ' ∈ loadSet (upperTri w)) : Majorized w ℓ' := by
  classical
  apply WFLib.majorized_of_sets
  · rw [CM.loadSet_sum hℓ']; rfl
  intro R _
  have hkn : R.card ≤ n := by simpa using R.card_le_univ
  set k := R.card
  set T := univ.filter (fun i : Fin n => n - k ≤ i.val) with hT
  have hTc : T.card = k := by rw [hT, card_ge]; omega
  refine ⟨T, hTc, ?_⟩
  have hanti : Antitone (w ∘ Fin.revPerm) := fun a b hab => by
    simp only [Function.comp_apply, Fin.revPerm_apply]; exact hw (Fin.rev_anti hab)
  have h1 := WFLib.sum_le_top w Fin.revPerm hanti R
  have hmap : (WFLib.pre n k).map Fin.revPerm.toEmbedding = T := by
    ext i
    simp only [WFLib.pre, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding,
      Fin.revPerm_apply, hT]
    constructor
    · rintro ⟨a, ha, rfl⟩; simp [Fin.val_rev]; omega
    · intro hi; refine ⟨Fin.rev i, ?_, by simp⟩; simp [Fin.val_rev]; omega
  have h2 : ∑ i ∈ WFLib.pre n k, w (Fin.revPerm i) = ∑ i ∈ T, w i := by
    rw [← hmap, sum_map]; rfl
  rw [h2] at h1
  obtain ⟨x, hx, rfl⟩ := hℓ'
  have hcompl : univ \ T = WFLib.pre n (n - k) := by
    ext i; simp only [hT, WFLib.pre, mem_sdiff, mem_univ, mem_filter, true_and, not_le]
  have h3 : ∑ i ∈ WFLib.pre n (n - k), (∑ t, x t) i ≤
      ∑ t ∈ univ.filter (fun t : Fin n => t.val < n - k), (upperTri w t).q := by
    apply CM.loadSet_set_le hx
    intro t ht i hi
    simp only [WFLib.pre, mem_filter, mem_univ, true_and] at hi
    simp only [upperTri, mem_filter, mem_univ, true_and, not_le, Fin.lt_def]
    push Not at ht; omega
  have hs1 := sum_sdiff (subset_univ T) (f := w)
  have hs2 := sum_sdiff (subset_univ T) (f := ∑ t, x t)
  have htot : ∑ i, (∑ t, x t) i = ∑ i, w i := by
    rw [CM.loadSet_sum ⟨x, hx, rfl⟩]; rfl
  rw [hcompl] at hs1 hs2
  have e : ∑ t ∈ univ.filter (fun t : Fin n => t.val < n - k), (upperTri w t).q =
      ∑ i ∈ WFLib.pre n (n - k), w i := rfl
  linarith

/-- strict increase of water-filling loads along a nested sequence -/
lemma nested_WF_strict {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ nestClass n m q)
    (s : Fin m) (i j : Fin n) (hi : i ∈ (E s).N) (hj : j ∉ (E s).N) : WF E j < WF E i := by
  have hG := good_of_seq hE.1
  rw [WFLib.nested_WF E hG hE.2, WFLib.nested_WF E hG hE.2]
  apply sum_lt_sum
  · intro t _
    by_cases hjt : j ∈ (E t).N
    · have hts : t < s := by
        by_contra h; push Not at h; exact hj (hE.2 s t h hjt)
      have hit : i ∈ (E t).N := hE.2 t s hts.le hi
      simp [hjt, hit]
    · simp only [hjt, if_false]
      split_ifs
      · exact div_nonneg (hE.1.1 t).2.le (by positivity)
      · exact le_rfl
  · refine ⟨s, mem_univ _, ?_⟩
    simp only [hj, hi, if_false, if_true]
    exact div_pos (hE.1.1 s).2 (by exact_mod_cast (hE.1.1 s).1.card_pos)

/-- intersection of a top set with a nested neighbourhood -/
lemma top_inter_card {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ nestClass n m q)
    (R : Finset (Fin n)) (hR : ∀ i ∈ R, ∀ j ∉ R, WF E j ≤ WF E i) (s : Fin m) :
    (R ∩ (E s).N).card = min (E s).N.card R.card := by
  classical
  rcases le_total (E s).N.card R.card with h | h
  · rw [min_eq_left h]
    have : (E s).N ⊆ R := by
      intro i hi
      by_contra hiR
      have hsub : R ⊆ (E s).N.erase i := by
        intro a ha
        rw [mem_erase]
        refine ⟨by rintro rfl; exact hiR ha, ?_⟩
        by_contra haN
        have h1 := hR a ha i hiR
        have h2 := nested_WF_strict E hE s i a hi haN
        linarith
      have := card_le_card hsub
      rw [card_erase_of_mem hi] at this
      have := (E s).N.card_pos.mpr ⟨i, hi⟩
      omega
    rw [inter_eq_right.mpr this]
  · rw [min_eq_right h]
    have : R ⊆ (E s).N := by
      intro a ha
      by_contra haN
      have hsub : insert a (E s).N ⊆ R := by
        intro b hb
        rw [mem_insert] at hb
        rcases hb with rfl | hb
        · exact ha
        · by_contra hbR
          have h1 := hR a ha b hbR
          have h2 := nested_WF_strict E hE s b a hb haN
          linarith
      have := card_le_card hsub
      rw [card_insert_of_notMem haN] at this
      omega
    rw [inter_eq_left.mpr this]

/-- the weight function `g(c) = (c - min c k)/c` -/
noncomputable def gk (k : ℕ) (c : ℕ) : ℝ := ((c : ℝ) - ((min c k : ℕ) : ℝ)) / c

lemma gk_zero (k : ℕ) : gk k 0 = 0 := by simp [gk]

lemma gk_mono (k : ℕ) : Monotone (gk k) := by
  apply monotone_nat_of_le_succ
  intro c
  unfold gk
  rcases Nat.lt_or_ge c k with h | h
  · have e1 : min c k = c := min_eq_left h.le
    have e2 : min (c + 1) k = c + 1 := min_eq_left h
    rw [e1, e2]; simp
  · have e1 : min c k = k := min_eq_right h
    have e2 : min (c + 1) k = k := min_eq_right (by omega)
    rw [e1, e2]
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; simp
      have : k = 0 := by omega
      subst this; simp
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      have hk : (k : ℝ) ≤ c := by exact_mod_cast h
      rw [div_le_div_iff₀ hc' (by positivity)]
      push_cast; nlinarith

lemma mul_min_div {x : ℝ} (k c : ℕ) (hc : 0 < c) :
    x * ((min c k : ℕ) : ℝ) / c = x - x * gk k c := by
  unfold gk
  have : (0 : ℝ) < c := by exact_mod_cast hc
  field_simp
  ring

theorem theorem_3 {n m : ℕ} {q : ℝ} (Et : Fin m → Request n) (hEt : Et ∈ nestClass n m q) :
    (IsNested (alg3 Et) ∧ (∀ t : Fin n, (alg3 Et t).N = univ.filter (fun i => t ≤ i)) ∧
      (∀ t : Fin n, 0 ≤ (alg3 Et t).q) ∧
      ((∀ i : Fin n, 0 < lastNbr Et i) → alg3 Et ∈ nestClass n n q)) ∧
    (Monotone (fun t : Fin n => (alg3 Et t).q) ∧ ∑ t, (alg3 Et t).q = q) ∧
    (MajEquiv (OPT Et) (OPT (alg3 Et)) ∧ Majorized (WF Et) (WF (alg3 Et))) := by
  classical
  have hG : WFLib.Good Et := good_of_seq hEt.1
  have hopt : IsOPT Et (OPT Et) := CM.isOPT_OPT Et (F2.exists_isOPT Et hG)
  set o := OPT Et with ho
  have hon : ∀ i, 0 ≤ o i := fun i => CM.loadSet_nonneg hopt.1 i
  have hosum : ∑ i, o i = q := by rw [CM.loadSet_sum hopt.1, hEt.1.2]
  set ls := sortAsc o with hls
  have hlsdef : ls = o ∘ Tuple.sort o := rfl
  have hlsn : ∀ i, 0 ≤ ls i := fun i => hon _
  have hlsmono : Monotone ls := Tuple.monotone_sort o
  have hlssum : ∑ i, ls i = q := by rw [hlsdef, ← hosum]; exact Equiv.sum_comp _ o
  have halg : alg3 Et = upperTri ls := rfl
  have hq_alg : ∀ t, (alg3 Et t).q = ls t := fun t => rfl
  have hG3 : WFLib.Good (alg3 Et) := by rw [halg]; exact upperTri_good ls hlsn
  have hN3 : IsNested (alg3 Et) := by rw [halg]; exact upperTri_nested ls
  refine ⟨⟨hN3, fun t => rfl, fun t => by rw [hq_alg]; exact hlsn t, ?_⟩,
    ⟨hlsmono, by simp_rw [hq_alg]; exact hlssum⟩, ⟨?_, ?_⟩, ?_⟩
  · -- membership when every offline node has a neighbour
    intro hpos
    have hWFpos : ∀ i, 0 < WF Et i := by
      intro i
      have hne : (Gamma Et i).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        have := hpos i
        simp [lastNbr, h] at this
      obtain ⟨t, ht⟩ := hne
      simp only [Gamma, mem_filter, mem_univ, true_and] at ht
      rw [WFLib.nested_WF Et hG hEt.2]
      calc (0 : ℝ) < (Et t).q / (Et t).N.card :=
            div_pos (hEt.1.1 t).2 (by exact_mod_cast (hEt.1.1 t).1.card_pos)
        _ = if i ∈ (Et t).N then (Et t).q / (Et t).N.card else 0 := by simp [ht]
        _ ≤ ∑ s, if i ∈ (Et s).N then (Et s).q / (Et s).N.card else 0 := by
            apply single_le_sum (f := fun s => if i ∈ (Et s).N then (Et s).q / (Et s).N.card else 0)
            · intro s _; split_ifs
              · exact div_nonneg (hEt.1.1 s).2.le (by positivity)
              · exact le_rfl
            · exact mem_univ t
    have hWFload : WF Et ∈ loadSet Et :=
      ⟨fun t => wfAlloc Et t, fun t => WFLib.wfAlloc_mem Et hG t, rfl⟩
    have hopos : ∀ i, 0 < o i := by
      intro i
      have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ _⟩
      set c := univ.inf' hne (WF Et)
      have hc : 0 < c := by
        rw [lt_inf'_iff]; intro j _; exact hWFpos j
      have := CM.maj_min (hopt.2 _ hWFload) c (fun j => inf'_le _ (mem_univ j)) i
      linarith
    refine ⟨⟨fun t => ⟨⟨t, by simp [halg, upperTri]⟩, by rw [hq_alg]; exact hopos _⟩, ?_⟩, hN3⟩
    simp_rw [hq_alg]; exact hlssum
  · -- OPT Et ⪯ OPT alg3
    have hopt3 : IsOPT (alg3 Et) (OPT (alg3 Et)) :=
      CM.isOPT_OPT _ (F2.exists_isOPT _ hG3)
    have h := upperTri_min ls hlsmono (OPT (alg3 Et)) (by rw [← halg]; exact hopt3.1)
    rw [hlsdef] at h
    exact (WFLib.majorized_comp_left_iff _).mp h
  · -- OPT alg3 ⪯ OPT Et
    have hopt3 : IsOPT (alg3 Et) (OPT (alg3 Et)) :=
      CM.isOPT_OPT _ (F2.exists_isOPT _ hG3)
    have h := hopt3.2 ls (by rw [halg]; exact single_mem_loadSet ls hlsn)
    rw [hlsdef] at h
    exact (WFLib.majorized_comp_right_iff _).mp h
  · -- WF Et ⪯ WF alg3
    apply WFLib.majorized_of_sets
    · have h1 : ∑ i, WF Et i = q := by
        rw [CM.loadSet_sum (ℓ := WF Et) ⟨fun t => wfAlloc Et t, fun t => WFLib.wfAlloc_mem Et hG t, rfl⟩,
          hEt.1.2]
      have h2 : ∑ i, WF (alg3 Et) i = q := by
        rw [CM.loadSet_sum (ℓ := WF (alg3 Et))
          ⟨fun t => wfAlloc (alg3 Et) t, fun t => WFLib.wfAlloc_mem _ hG3 t, rfl⟩]
        simp_rw [hq_alg]; exact hlssum
      rw [h1, h2]
    intro R hR
    have hkn : R.card ≤ n := by simpa using R.card_le_univ
    set k := R.card with hk
    set T := univ.filter (fun i : Fin n => n - k ≤ i.val) with hT
    have hTc : T.card = k := by rw [hT, card_ge]; omega
    refine ⟨T, hTc, ?_⟩
    -- left side
    have hL : ∑ i ∈ R, WF Et i = ∑ s, ((Et s).q - (Et s).q * gk k (Et s).N.card) := by
      rw [WFLib.nested_WF_set Et hG hEt.2]
      apply sum_congr rfl; intro s _
      rw [top_inter_card Et hEt R hR s, ← hk]
      exact mul_min_div k _ (hEt.1.1 s).1.card_pos
    -- right side
    have hNc : ∀ t : Fin n, ((alg3 Et t).N).card = n - t.val := by
      intro t
      have : (alg3 Et t).N = (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => t.val ≤ i.val) := by
        rw [show (alg3 Et t).N = univ.filter (fun i : Fin n => t ≤ i) from rfl]; refine Finset.ext fun i => ?_; simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl
      rw [this, card_ge]
    have hTN : ∀ t : Fin n, (T ∩ (alg3 Et t).N).card = min (n - t.val) k := by
      intro t
      have : T ∩ (alg3 Et t).N =
          (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => max (n - k) t.val ≤ i.val) := by
        rw [show (alg3 Et t).N = univ.filter (fun i : Fin n => t ≤ i) from rfl]; refine Finset.ext fun i => ?_; simp only [hT, mem_inter, mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val]; omega
      rw [this, card_ge]; omega
    have hRt : ∑ i ∈ T, WF (alg3 Et) i = ∑ t, (ls t - ls t * gk k (n - t.val)) := by
      rw [WFLib.nested_WF_set _ hG3 hN3]
      apply sum_congr rfl; intro t _
      rw [hTN t, hNc t, hq_alg]
      exact mul_min_div k _ (by omega)
    rw [hL, hRt, sum_sub_distrib, sum_sub_distrib, hEt.1.2, hlssum]
    -- threshold comparison
    have key : ∑ t, ls t * gk k (n - t.val) ≤ ∑ s, (Et s).q * gk k (Et s).N.card := by
      apply CM.threshold_le (gk k) (gk_zero k) (gk_mono k) n ls (fun t => n - t.val)
        (fun s => (Et s).q) (fun s => (Et s).N.card) hlsn (fun t => by omega)
        (fun s => by simpa using (Et s).N.card_le_univ)
      intro r
      have e1 : univ.filter (fun t : Fin n => r < n - t.val) = WFLib.pre n (n - r) := by
        ext t; simp [WFLib.pre]; omega
      rw [e1]
      set B := univ.filter (fun i : Fin n => ∀ s : Fin m, (Et s).N.card ≤ r → i ∉ (Et s).N) with hB
      have hBc : n - r ≤ B.card := by
        set S := univ.filter (fun s : Fin m => (Et s).N.card ≤ r) with hS
        by_cases hSne : S.Nonempty
        · set s0 := S.min' hSne
          have hs0 : s0 ∈ S := min'_mem S hSne
          simp only [hS, mem_filter, mem_univ, true_and] at hs0
          have hsub : univ \ B ⊆ (Et s0).N := by
            intro i hi
            simp only [hB, mem_sdiff, mem_univ, mem_filter, true_and, not_forall, not_not] at hi
            obtain ⟨s, hs, his⟩ := hi
            have : s0 ≤ s := min'_le S s (by simp [hS, hs])
            exact hEt.2 s0 s this his
          have h1 := card_le_card hsub
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
          have := B.card_le_univ
          simp only [Fintype.card_fin] at this
          omega
        · have : B = univ := by
            ext i; simp only [hB, mem_filter, mem_univ, true_and, iff_true]
            intro s hs
            exfalso; exact hSne ⟨s, by simp [hS, hs]⟩
          rw [this, card_univ, Fintype.card_fin]; omega
      obtain ⟨B', hB'B, hB'c⟩ := exists_subset_card_eq hBc
      have h1 := CM.sum_sort_le o B'
      rw [hB'c] at h1
      have h2 : ∑ i ∈ B', o i ≤ ∑ i ∈ B, o i :=
        sum_le_sum_of_subset_of_nonneg hB'B fun i _ _ => hon i
      obtain ⟨x, hx, hxo⟩ := hopt.1
      have h3 : ∑ i ∈ B, o i ≤ ∑ s ∈ univ.filter (fun s : Fin m => r < (Et s).N.card), (Et s).q := by
        rw [hxo]
        apply CM.loadSet_set_le hx
        intro s hs i hi
        simp only [hB, mem_filter, mem_univ, true_and] at hi
        exact hi s (by push Not at hs; exact hs)
      have e2 : ∑ i ∈ WFLib.pre n (n - r), ls i = ∑ i ∈ WFLib.pre n (n - r), o (Tuple.sort o i) := rfl
      rw [e2]; linarith
    linarith

end T3
end WaterFillingMinimax


open Finset MeasureTheory

namespace WaterFillingMinimax
namespace PL

/-! ## Non-anticipation -/

lemma runHist_congr {n m : ℕ} (A : PolicyFn n) (E1 E2 : Fin m → Request n) (k : ℕ)
    (hE : ∀ t : Fin m, t.val < k → E1 t = E2 t) : ∀ j, j ≤ k → runHist A E1 j = runHist A E2 j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [runHist]
    split_ifs with h
    · rw [ih (by omega), hE ⟨j, h⟩ (by simp; omega)]
    · exact ih (by omega)

lemma loadAt_congr {n m : ℕ} (A : PolicyFn n) (E1 E2 : Fin m → Request n) (k : ℕ)
    (hE : ∀ t : Fin m, t.val < k → E1 t = E2 t) : loadAt A E1 k = loadAt A E2 k := by
  unfold loadAt
  apply sum_congr rfl
  intro t ht
  simp only [mem_filter, mem_univ, true_and] at ht
  unfold alloc
  rw [runHist_congr A E1 E2 k hE t.val ht.le, hE t ht]

lemma expLoadAt_congr {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → PolicyFn n) (E1 E2 : Fin m → Request n) (k : ℕ)
    (hE : ∀ t : Fin m, t.val < k → E1 t = E2 t) : expLoadAt μ A E1 k = expLoadAt μ A E2 k := by
  unfold expLoadAt
  funext i
  congr 1; funext ω
  rw [loadAt_congr (A ω) E1 E2 k hE]

/-! ## Truncation -/

def trunc {n m : ℕ} (E : Fin m → Request n) (k : ℕ) (hk : k ≤ m) : Fin k → Request n :=
  fun t => E (Fin.castLE hk t)

lemma runHist_trunc {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (k : ℕ) (hk : k ≤ m) :
    ∀ j, j ≤ k → runHist A (trunc E k hk) j = runHist A E j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [runHist]
    rw [dif_pos (show j < k by omega), dif_pos (show j < m by omega), ih (by omega)]
    rfl

lemma loadAt_eq_load_trunc {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (k : ℕ)
    (hk : k ≤ m) : loadAt A E k = load A (trunc E k hk) := by
  unfold loadAt load
  have hmap : (univ : Finset (Fin k)).map (Fin.castLEEmb hk) =
      univ.filter (fun t : Fin m => t.val < k) := by
    ext t
    simp only [mem_map, mem_univ, true_and, Fin.castLEEmb_apply, mem_filter]
    constructor
    · rintro ⟨a, rfl⟩; simp
    · intro h; exact ⟨⟨t.val, h⟩, by ext; simp⟩
  rw [← hmap, sum_map]
  apply sum_congr rfl
  intro t _
  unfold alloc
  rw [runHist_trunc A E k hk t.val t.isLt.le]
  rfl

lemma measurable_loadAt {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A) (E : Fin m → Request n) (k : ℕ) :
    Measurable (fun ω => loadAt (A ω) E k) := by
  by_cases hk : k ≤ m
  · simp_rw [fun ω => loadAt_eq_load_trunc (A ω) E k hk]
    exact hA.2 k (trunc E k hk)
  · simp_rw [fun ω => WFLib.loadAt_of_le (A ω) E k (by omega)]
    exact hA.2 m E

/-! ## Feasibility of runs -/

def Valid {n m : ℕ} (E : Fin m → Request n) : Prop := ∀ t, (E t).Valid

lemma alloc_mem {n m : ℕ} (A : PolicyFn n) (hA : IsPolicy A) (E : Fin m → Request n)
    (hE : Valid E) (t : Fin m) : alloc A E t ∈ feasibleSet (E t).N (E t).q :=
  hA _ _ (hE t)

lemma loadAt_apply {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (k : ℕ) (i : Fin n) :
    loadAt A E k i = ∑ t ∈ univ.filter (fun t : Fin m => t.val < k), alloc A E t i := by
  simp [loadAt, Finset.sum_apply]

lemma loadAt_nonneg {n m : ℕ} (A : PolicyFn n) (hA : IsPolicy A) (E : Fin m → Request n)
    (hE : Valid E) (k : ℕ) (i : Fin n) : 0 ≤ loadAt A E k i := by
  rw [loadAt_apply]; exact sum_nonneg fun t _ => (alloc_mem A hA E hE t).1 i

lemma loadAt_le {n m : ℕ} (A : PolicyFn n) (hA : IsPolicy A) (E : Fin m → Request n)
    (hE : Valid E) (k : ℕ) (i : Fin n) : loadAt A E k i ≤ ∑ t, (E t).q := by
  rw [loadAt_apply]
  calc ∑ t ∈ univ.filter (fun t : Fin m => t.val < k), alloc A E t i
      ≤ ∑ t, alloc A E t i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun t _ _ => (alloc_mem A hA E hE t).1 i
    _ ≤ ∑ t, (E t).q := sum_le_sum fun t _ => by
          have h := alloc_mem A hA E hE t
          rw [← h.2.2]
          exact single_le_sum (f := alloc A E t) (fun j _ => h.1 j) (mem_univ i)

/-! ## Expected loads -/

variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A) (E : Fin m → Request n) (hE : Valid E)

include hA hE in
lemma integrable_loadAt (k : ℕ) (i : Fin n) : Integrable (fun ω => loadAt (A ω) E k i) μ := by
  apply Integrable.of_bound (C := ∑ t, (E t).q)
  · exact ((measurable_pi_apply i).comp (measurable_loadAt μ A hA E k)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (loadAt_nonneg (A ω) (hA.1 ω) E hE k i)]
    exact loadAt_le (A ω) (hA.1 ω) E hE k i

include hA hE in
lemma expLoadAt_nonneg (k : ℕ) (i : Fin n) : 0 ≤ expLoadAt μ A E k i :=
  integral_nonneg fun ω => loadAt_nonneg (A ω) (hA.1 ω) E hE k i

include hA hE in
lemma expLoadAt_set_succ (t : Fin m) (X : Finset (Fin n)) (hX : (E t).N ⊆ X) :
    ∑ i ∈ X, expLoadAt μ A E (t.val + 1) i = ∑ i ∈ X, expLoadAt μ A E t.val i + (E t).q := by
  unfold expLoadAt
  rw [← integral_finsetSum _ (fun i _ => integrable_loadAt μ A hA E hE _ i),
    ← integral_finsetSum _ (fun i _ => integrable_loadAt μ A hA E hE _ i)]
  have hpt : ∀ ω, ∑ i ∈ X, loadAt (A ω) E (t.val + 1) i = ∑ i ∈ X, loadAt (A ω) E t.val i + (E t).q := by
    intro ω
    rw [WFLib.loadAt_succ (A ω) E t.val t.isLt]
    simp only [Pi.add_apply, sum_add_distrib]
    congr 1
    have h := alloc_mem (A ω) (hA.1 ω) E hE t
    rw [← h.2.2, ← sum_sdiff (subset_univ X)]
    have : ∑ i ∈ univ \ X, alloc (A ω) E ⟨t.val, t.isLt⟩ i = 0 := by
      apply sum_eq_zero; intro i hi
      simp only [mem_sdiff, mem_univ, true_and] at hi
      exact h.2.1 i (fun hiN => hi (hX hiN))
    rw [this, zero_add]
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ (fun i _ => integrable_loadAt μ A hA E hE _ i))
    (integrable_const _)]
  simp

include hA hE in
lemma expLoadAt_succ_out (t : Fin m) (i : Fin n) (hi : i ∉ (E t).N) :
    expLoadAt μ A E (t.val + 1) i = expLoadAt μ A E t.val i := by
  unfold expLoadAt
  congr 1; funext ω
  rw [WFLib.loadAt_succ (A ω) E t.val t.isLt]
  simp only [Pi.add_apply]
  rw [(alloc_mem (A ω) (hA.1 ω) E hE t).2.1 i hi, add_zero]

lemma expLoad_eq : expLoad μ A E = expLoadAt μ A E m := by
  unfold expLoad expLoadAt
  funext i; congr 1; funext ω
  rw [WFLib.loadAt_of_le (A ω) E m le_rfl]

end PL
end WaterFillingMinimax


open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax
namespace L2

/-! ## Finite-set helpers -/

/-- remove `r` smallest elements -/
lemma exists_remove {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℝ) :
    ∀ r, r ≤ S.card → ∃ T ⊆ S, (S \ T).card = r ∧ ∀ i ∈ S \ T, ∀ j ∈ T, v i ≤ v j := by
  intro r
  induction r with
  | zero => intro _; exact ⟨S, subset_rfl, by simp, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨T, hTS, hc, hv⟩ := ih (by omega)
    have hTne : T.Nonempty := by
      rw [← card_pos]
      have := card_sdiff_of_subset hTS
      omega
    obtain ⟨a, ha, hmin⟩ := T.exists_min_image v hTne
    refine ⟨T.erase a, (erase_subset a T).trans hTS, ?_, ?_⟩
    · have h1 : S \ T.erase a = insert a (S \ T) := by
        ext x; simp only [mem_sdiff, mem_erase, mem_insert]
        constructor
        · rintro ⟨hxS, hx⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hxS, fun hxT => hx ⟨hxa, hxT⟩⟩
        · rintro (rfl | ⟨hxS, hxT⟩)
          · exact ⟨hTS ha, fun h => h.1 rfl⟩
          · exact ⟨hxS, fun h => hxT h.2⟩
      rw [h1, card_insert_of_notMem (by simp [ha]), hc]
    · intro i hi j hj
      simp only [mem_sdiff, mem_erase] at hi hj
      by_cases hia : i = a
      · subst hia; exact hmin j hj.2
      · have hiT : i ∉ T := fun h => hi.2 ⟨hia, h⟩
        exact hv i (mem_sdiff.mpr ⟨hi.1, hiT⟩) j hj.2

/-- extend a top set to a top set of a prescribed size -/
lemma top_extend {n : ℕ} (P Q : Finset (Fin n)) (v : Fin n → ℝ) (hPQ : P ⊆ Q) (k : ℕ)
    (hk1 : P.card ≤ k) (hk2 : k ≤ Q.card) (htop : ∀ i ∈ Q \ P, ∀ j ∈ P, v i ≤ v j) :
    ∃ T, P ⊆ T ∧ T ⊆ Q ∧ T.card = k ∧ ∀ i ∈ Q \ T, ∀ j ∈ T, v i ≤ v j := by
  have hD : (Q \ P).card = Q.card - P.card := card_sdiff_of_subset hPQ
  obtain ⟨D', hD'D, hc, hv⟩ := exists_remove (Q \ P) v ((Q \ P).card - (k - P.card)) (by omega)
  have h2 := card_sdiff_of_subset hD'D
  have h3 : D'.card ≤ (Q \ P).card := card_le_card hD'D
  have hdisj : Disjoint P D' := by
    rw [disjoint_left]; intro x hxP hxD'
    have := hD'D hxD'; rw [mem_sdiff] at this; exact this.2 hxP
  refine ⟨P ∪ D', subset_union_left, union_subset hPQ (hD'D.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj]
    omega
  · intro i hi j hj
    simp only [mem_sdiff, mem_union, not_or] at hi
    have hiD : i ∈ (Q \ P) \ D' := by
      rw [mem_sdiff, mem_sdiff]; exact ⟨⟨hi.1, hi.2.1⟩, hi.2.2⟩
    rcases mem_union.mp hj with hjP | hjD
    · exact htop i (mem_sdiff.mpr ⟨hi.1, hi.2.1⟩) j hjP
    · exact hv i hiD j hjD

/-- averaging over a top subset -/
lemma top_avg {n : ℕ} (T Q : Finset (Fin n)) (v : Fin n → ℝ) (hTQ : T ⊆ Q)
    (htop : ∀ i ∈ Q \ T, ∀ j ∈ T, v i ≤ v j) :
    (T.card : ℝ) * ∑ i ∈ Q, v i ≤ (Q.card : ℝ) * ∑ i ∈ T, v i := by
  have h1 : 0 ≤ ∑ i ∈ Q \ T, ∑ j ∈ T, (v j - v i) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => sub_nonneg.mpr (htop i hi j hj)
  have e1 : ∑ i ∈ Q \ T, ∑ j ∈ T, (v j - v i) =
      ((Q \ T).card : ℝ) * ∑ j ∈ T, v j - (T.card : ℝ) * ∑ i ∈ Q \ T, v i := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
  rw [e1] at h1
  have hQ := sum_sdiff hTQ (f := v)
  have hc : ((Q.card : ℕ) : ℝ) = (Q \ T).card + T.card := by
    rw [card_sdiff_of_subset hTQ]; push_cast [card_le_card hTQ]; ring
  rw [← hQ, hc]
  nlinarith [h1]

/-- a downward closed predicate on `Fin m` is an initial segment -/
lemma initial_segment {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ s t : Fin m, s ≤ t → P t → P s) (t : Fin m) :
    P t ↔ t.val < (univ.filter P).card := by
  constructor
  · intro ht
    have hsub : univ.filter (fun s : Fin m => s ≤ t) ⊆ univ.filter P := by
      intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact hP s t hs ht
    have := card_le_card hsub
    have hc : (univ.filter (fun s : Fin m => s ≤ t)).card = t.val + 1 := by
      have : univ.filter (fun s : Fin m => s ≤ t) = univ.filter (fun s : Fin m => s.val < t.val + 1) := by
        refine Finset.ext fun s => ?_
        simp only [mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val]; omega
      rw [this]; have := @Fin.card_filter_val_lt m (t.val + 1); rw [this]; omega
    omega
  · intro ht
    by_contra hnt
    have hsub : univ.filter P ⊆ univ.filter (fun s : Fin m => s.val < t.val) := by
      intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢
      by_contra h; push Not at h
      exact hnt (hP t s (Fin.le_iff_val_le_val.mpr h) hs)
    have := card_le_card hsub
    have h2 := @Fin.card_filter_val_lt m t.val
    rw [h2] at this
    omega

/-! ## Nested sequences: last neighbours -/

lemma lastNbr_le {n m : ℕ} (E : Fin m → Request n) (i : Fin n) : lastNbr E i ≤ m := by
  unfold lastNbr
  apply Finset.sup_le; intro t _; exact t.isLt

lemma nested_mem_iff {n m : ℕ} (E : Fin m → Request n) (hn : IsNested E) (t : Fin m) (i : Fin n) :
    i ∈ (E t).N ↔ t.val < lastNbr E i := by
  constructor
  · intro hi
    have : t.val + 1 ≤ lastNbr E i :=
      Finset.le_sup (f := fun t : Fin m => t.val + 1) (by simp [Gamma, hi])
    omega
  · intro h
    unfold lastNbr at h
    obtain ⟨s, hs, hts⟩ := Finset.lt_sup_iff.mp h
    simp only [Gamma, mem_filter, mem_univ, true_and] at hs
    exact hn t s (Fin.le_iff_val_le_val.mpr (by omega)) hs

/-- the number of offline nodes alive after `t` rounds -/
def cnt {n m : ℕ} (E : Fin m → Request n) (t : ℕ) : ℕ := (univ.filter (fun i => t < lastNbr E i)).card

lemma cnt_succ {n m : ℕ} (E : Fin m → Request n) (t : ℕ) : cnt E t = cnt E (t + 1) + phi E (t + 1) := by
  unfold cnt phi
  rw [← card_union_of_disjoint]
  · congr 1; ext i; simp; omega
  · rw [disjoint_left]; intro i h1 h2; simp at h1 h2; omega

lemma cnt_eq_card {n m : ℕ} (E : Fin m → Request n) (hn : IsNested E) (t : Fin m) :
    cnt E t.val = (E t).N.card := by
  unfold cnt; congr 1; ext i; simp [nested_mem_iff E hn t i]

lemma cnt_ge {n m : ℕ} (E : Fin m → Request n) (t : ℕ) (ht : m ≤ t) : cnt E t = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i _; have := lastNbr_le E i; omega

/-! ## Structure of Algorithm 2 outputs -/

section Alg2
variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → PolicyFn n)
  (Et : Fin m → Request n) (S : ℕ → Finset (Fin n))

/-- the properties of the sets `S` in `IsAlg2Output` -/
def Alg2S : Prop :=
  S 0 = univ.filter (fun i => 0 < lastNbr Et i) ∧
    ∀ t : Fin m,
      S (t.val + 1) ⊆ S t.val ∧
      (S t.val \ S (t.val + 1)).card = phi Et (t.val + 1) ∧
      ∀ i ∈ S t.val \ S (t.val + 1), ∀ j ∈ S (t.val + 1),
        expLoadAt μ A (fun t => (⟨S t.val, (Et t).q⟩ : Request n)) (t.val + 1) i ≤
          expLoadAt μ A (fun t => (⟨S t.val, (Et t).q⟩ : Request n)) (t.val + 1) j

variable {μ A Et S}

lemma alg2_card (h : Alg2S μ A Et S) : ∀ t, t ≤ m → (S t).card = cnt Et t := by
  intro t
  induction t with
  | zero => intro _; rw [h.1]; rfl
  | succ t ih =>
    intro ht
    obtain ⟨hsub, hc, -⟩ := h.2 ⟨t, by omega⟩
    simp only at hsub hc
    have := card_sdiff_of_subset hsub
    have h2 := cnt_succ Et t
    have h3 := ih (by omega)
    have h4 := card_le_card hsub
    omega

lemma alg2_antitone (h : Alg2S μ A Et S) : ∀ s t, s ≤ t → t ≤ m → S t ⊆ S s := by
  intro s t hst htm
  induction t with
  | zero => have : s = 0 := by omega
            subst this; exact subset_rfl
  | succ t ih =>
    rcases Nat.lt_or_ge s (t + 1) with h1 | h1
    · exact ((h.2 ⟨t, by omega⟩).1).trans (ih (by omega) (by omega))
    · have : s = t + 1 := by omega
      subst this; exact subset_rfl

end Alg2

/-! ## Relabelling offline nodes -/

lemma perm_of_count {n : ℕ} (f g : Fin n → ℕ)
    (h : ∀ r, (univ.filter (fun i => r < f i)).card = (univ.filter (fun i => r < g i)).card) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, g (π i) = f i := by
  classical
  have hle : ∀ r, (univ.filter (fun i => r ≤ f i)).card = (univ.filter (fun i => r ≤ g i)).card := by
    intro r
    rcases r with _ | r
    · simp
    · have e1 : univ.filter (fun i => r + 1 ≤ f i) = univ.filter (fun i => r < f i) := by
        refine Finset.ext fun i => ?_; simp only [mem_filter, mem_univ, true_and]; omega
      have e2 : univ.filter (fun i => r + 1 ≤ g i) = univ.filter (fun i => r < g i) := by
        refine Finset.ext fun i => ?_; simp only [mem_filter, mem_univ, true_and]; omega
      rw [e1, e2, h r]
  have hfib : ∀ (φ : Fin n → ℕ) r, (univ.filter (fun i => φ i = r)).card =
      (univ.filter (fun i => r ≤ φ i)).card - (univ.filter (fun i => r + 1 ≤ φ i)).card := by
    intro φ r
    have hsub : univ.filter (fun i => r + 1 ≤ φ i) ⊆ univ.filter (fun i => r ≤ φ i) := by
      intro i; simp only [mem_filter, mem_univ, true_and]; omega
    rw [← card_sdiff_of_subset hsub]
    congr 1; refine Finset.ext fun i => ?_; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; omega
  have hcard : ∀ r, Fintype.card {i // f i = r} = Fintype.card {i // g i = r} := by
    intro r
    rw [Fintype.card_subtype, Fintype.card_subtype, hfib f r, hfib g r, hle r, hle (r + 1)]
  let e : ∀ r, {i // f i = r} ≃ {i // g i = r} := fun r => Fintype.equivOfCardEq (hcard r)
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

lemma loadSet_relabel {n m : ℕ} (E1 E2 : Fin m → Request n) (π : Equiv.Perm (Fin n))
    (hq : ∀ t, (E2 t).q = (E1 t).q) (hN : ∀ t i, i ∈ (E1 t).N ↔ π i ∈ (E2 t).N)
    (ℓ : Fin n → ℝ) (hℓ : ℓ ∈ loadSet E2) : ℓ ∘ π ∈ loadSet E1 := by
  obtain ⟨x, hx, rfl⟩ := hℓ
  refine ⟨fun t => x t ∘ π, ?_, ?_⟩
  · intro t
    refine ⟨fun i => (hx t).1 (π i), fun i hi => (hx t).2.1 (π i) (fun h => hi ((hN t i).mpr h)), ?_⟩
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp π (x t), (hx t).2.2, hq]
  · funext i; simp [Finset.sum_apply]

/-! ## Lemma 2 -/

section Main
variable {n m : ℕ} {q : ℝ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [IsProbabilityMeasure μ] (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A)
  (Et : Fin m → Request n) (hEt : Et ∈ nestClass n m q)

include hEt in
lemma cnt_pos (t : Fin m) : 0 < cnt Et t.val := by
  rw [cnt_eq_card Et hEt.2 t]; exact (hEt.1.1 t).1.card_pos

include hEt in
lemma output_props (S : ℕ → Finset (Fin n)) (hS : Alg2S μ A Et S) :
    (fun t => (⟨S t.val, (Et t).q⟩ : Request n)) ∈ nestClass n m q ∧
      ∀ t (i : Fin n), i ∈ (Et t).N ↔ False ∨ i ∈ (Et t).N := by
  refine ⟨⟨⟨fun t => ⟨?_, (hEt.1.1 t).2⟩, hEt.1.2⟩, ?_⟩, fun t i => by simp⟩
  · rw [← card_pos, alg2_card hS t.val t.isLt.le]; exact cnt_pos Et hEt t
  · intro s t hst
    exact alg2_antitone hS s.val t.val hst t.isLt.le

include hA hEt in
theorem main_maj (S : ℕ → Finset (Fin n)) (hS : Alg2S μ A Et S) :
    Majorized (WF Et) (expLoad μ A (fun t => (⟨S t.val, (Et t).q⟩ : Request n))) := by
  classical
  set E' : Fin m → Request n := fun t => ⟨S t.val, (Et t).q⟩ with hE'
  have hE'n : E' ∈ nestClass n m q := (output_props μ A Et hEt S hS).1
  have hV : PL.Valid E' := hE'n.1.1
  have hG : WFLib.Good Et := T3.good_of_seq hEt.1
  set a : ℕ → Fin n → ℝ := fun k => expLoadAt μ A E' k with ha
  set c : ℕ → ℕ := fun t => cnt Et t with hc
  have hcard : ∀ t, t ≤ m → (S t).card = c t := alg2_card hS
  set u : ℕ → ℝ := fun p => ∑ s ∈ univ.filter (fun s : Fin m => s.val < p), (Et s).q / c s.val with hu
  have hu_succ : ∀ t : Fin m, u (t.val + 1) = u t.val + (Et t).q / c t.val := by
    intro t
    simp only [hu]
    have : univ.filter (fun s : Fin m => s.val < t.val + 1) =
        insert t (univ.filter (fun s : Fin m => s.val < t.val)) := by
      ext s; simp [Fin.ext_iff]; omega
    rw [this, sum_insert (by simp)]; ring
  have hu0 : u 0 = 0 := by simp [hu]
  have hnn : ∀ k i, 0 ≤ a k i := fun k i => PL.expLoadAt_nonneg μ A hA E' hV k i
  have ha0 : ∀ i, a 0 i = 0 := by
    intro i; simp [ha, expLoadAt, WFLib.loadAt_zero]
  -- step identity
  have hstep : ∀ t : Fin m, ∀ X : Finset (Fin n), S t.val ⊆ X →
      ∑ i ∈ X, a (t.val + 1) i = ∑ i ∈ X, a t.val i + (Et t).q :=
    fun t X hX => PL.expLoadAt_set_succ μ A hA E' hV t X hX
  -- claim 1
  have claim1 : ∀ t, t ≤ m → (c t : ℝ) * u t ≤ ∑ i ∈ S t, a t i := by
    intro t
    induction t with
    | zero => intro _; rw [hu0, mul_zero]; exact sum_nonneg fun i _ => hnn 0 i
    | succ t ih =>
      intro ht
      set T : Fin m := ⟨t, by omega⟩
      have hct : (0 : ℝ) < c t := by exact_mod_cast cnt_pos Et hEt T
      have h1 := hstep T (S t) subset_rfl
      have h2 := ih (by omega)
      obtain ⟨hsub, -, htop⟩ := hS.2 T
      have h3 := top_avg (S (t + 1)) (S t) (a (t + 1)) hsub htop
      rw [hcard t (by omega), hcard (t + 1) ht] at h3
      have h4 := hu_succ T
      simp only [T] at h1
      have e : (c t : ℝ) * u (t + 1) = c t * u t + (Et T).q := by
        rw [show t + 1 = T.val + 1 from rfl, h4]
        show (c t : ℝ) * (u t + (Et T).q / (c t)) = _
        field_simp
      have h5 : (c t : ℝ) * u (t + 1) ≤ ∑ i ∈ S t, a (t + 1) i := by rw [e, h1]; linarith
      have h6 : (c t : ℝ) * ((c (t + 1) : ℝ) * u (t + 1)) ≤ c t * ∑ i ∈ S (t + 1), a (t + 1) i := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (c (t + 1))]
      exact le_of_mul_le_mul_left h6 hct
  -- claim 2
  have claim2 : ∀ p, p ≤ m → ∀ X : Finset (Fin n), S p ⊆ X →
      ∑ i ∈ X, a m i = ∑ i ∈ X, a p i + ∑ s ∈ univ.filter (fun s : Fin m => p ≤ s.val), (Et s).q := by
    intro p hp X hX
    have H : ∀ d, p + d ≤ m → ∑ i ∈ X, a (p + d) i = ∑ i ∈ X, a p i +
        ∑ s ∈ univ.filter (fun s : Fin m => p ≤ s.val ∧ s.val < p + d), (Et s).q := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [filter_eq_empty_iff.mpr (fun s _ => by omega)]
        simp
      | succ d ih =>
        intro hd
        set T : Fin m := ⟨p + d, by omega⟩
        have hTX : S T.val ⊆ X := (alg2_antitone hS p (p + d) (by omega) (by omega)).trans hX
        have h1 := hstep T X hTX
        simp only [T] at h1
        rw [show p + (d + 1) = p + d + 1 by ring, h1, ih (by omega)]
        have : univ.filter (fun s : Fin m => p ≤ s.val ∧ s.val < p + d + 1) =
            insert T (univ.filter (fun s : Fin m => p ≤ s.val ∧ s.val < p + d)) := by
          ext s; simp [T, Fin.ext_iff]; omega
        rw [this, sum_insert (by simp [T])]; ring
    have := H (m - p) (by omega)
    rw [show p + (m - p) = m by omega] at this
    rw [this]
    congr 2; refine Finset.ext fun s => ?_
    have := s.isLt
    simp only [mem_filter, mem_univ, true_and]; omega
  have hexp : expLoad μ A E' = a m := PL.expLoad_eq μ A E'
  rw [hexp]
  have hsumw : ∑ i, WF Et i = q := by
    rw [CM.loadSet_sum (ℓ := WF Et) ⟨fun t => wfAlloc Et t, fun t => WFLib.wfAlloc_mem Et hG t, rfl⟩,
      hEt.1.2]
  apply WFLib.majorized_of_sets
  · rw [hsumw, claim2 0 (by omega) univ (subset_univ _)]
    simp [ha0, hEt.1.2]
  intro R hR
  have hkn : R.card ≤ n := by simpa using R.card_le_univ
  set k := R.card with hk
  -- the index `p`
  set P : Fin m → Prop := fun t => k < (Et t).N.card with hP
  have hPdown : ∀ s t : Fin m, s ≤ t → P t → P s := by
    intro s t hst hPt
    simp only [hP] at hPt ⊢
    exact lt_of_lt_of_le hPt (card_le_card (hEt.2 s t hst))
  set p := (univ.filter P).card with hp
  have hpm : p ≤ m := by simpa using (univ.filter P).card_le_univ
  have hPiff : ∀ t : Fin m, P t ↔ t.val < p := initial_segment P hPdown
  -- left side
  have hL : ∑ i ∈ R, WF Et i = k * u p + ∑ s ∈ univ.filter (fun s : Fin m => p ≤ s.val), (Et s).q := by
    rw [WFLib.nested_WF_set Et hG hEt.2]
    rw [← sum_filter_add_sum_filter_not univ (fun s : Fin m => s.val < p)]
    congr 1
    · simp only [hu, mul_sum]
      apply sum_congr rfl; intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      rw [T3.top_inter_card Et hEt R hR s, ← hk, min_eq_right ((hPiff s).mpr hs).le,
        ← cnt_eq_card Et hEt.2 s]
      ring
    · apply sum_congr (by ext s; simp)
      intro s hs
      simp only [mem_filter, mem_univ, true_and, not_lt] at hs
      have hnP : ¬ P s := fun h => by have := (hPiff s).mp h; omega
      simp only [hP, not_lt] at hnP
      rw [T3.top_inter_card Et hEt R hR s, ← hk, min_eq_left hnP]
      have : (0 : ℝ) < (Et s).N.card := by exact_mod_cast (hEt.1.1 s).1.card_pos
      rw [mul_div_assoc, div_self (ne_of_gt this), mul_one]
  -- choose T
  have hSp : (S p).card ≤ k := by
    rw [hcard p hpm]
    rcases Nat.lt_or_ge p m with h | h
    · have hnP : ¬ P ⟨p, h⟩ := fun hh => by have := (hPiff ⟨p, h⟩).mp hh; simp at this
      simp only [hP, not_lt] at hnP
      rw [hc]; simp only; rw [cnt_eq_card Et hEt.2 ⟨p, h⟩]; exact hnP
    · rw [hc]; simp only; rw [cnt_ge Et p h]; omega
  obtain ⟨T, hpT, hTk, hTval⟩ : ∃ T, S p ⊆ T ∧ T.card = k ∧ (k : ℝ) * u p ≤ ∑ i ∈ T, a p i := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · obtain ⟨T, h1, -, h3, -⟩ := top_extend (S p) univ (a p) (subset_univ _) k hSp
        (by simpa using hkn) (by intro i _ j _; rw [hp0, ha0, ha0])
      refine ⟨T, h1, h3, ?_⟩
      rw [hp0, hu0, mul_zero]; exact sum_nonneg fun i _ => hnn 0 i
    · set t := p - 1 with ht
      set Tt : Fin m := ⟨t, by omega⟩
      have hPt : P Tt := (hPiff Tt).mpr (by simp [Tt]; omega)
      simp only [hP] at hPt
      have hct : (S t).card = (Et Tt).N.card := by
        rw [hcard t (by omega)]; exact cnt_eq_card Et hEt.2 Tt
      obtain ⟨hsub, -, htop⟩ := hS.2 Tt
      simp only [Tt] at hsub htop
      rw [show t + 1 = p by omega] at hsub htop
      obtain ⟨T, h1, h2, h3, h4⟩ := top_extend (S p) (S t) (a p) hsub k hSp
        (by rw [hct]; exact hPt.le) htop
      refine ⟨T, h1, h3, ?_⟩
      have havg := top_avg T (S t) (a p) h2 h4
      have hc1 := claim1 t (by omega)
      have hst := hstep Tt (S t) subset_rfl
      simp only [Tt] at hst
      rw [show t + 1 = p by omega] at hst
      have hus := hu_succ Tt
      simp only [Tt] at hus
      rw [show t + 1 = p by omega] at hus
      have hcpos : (0 : ℝ) < c t := by exact_mod_cast cnt_pos Et hEt Tt
      rw [h3, hcard t (by omega)] at havg
      have e : (c t : ℝ) * u p = c t * u t + (Et Tt).q := by
        rw [hus]
        show (c t : ℝ) * (u t + (Et Tt).q / c t) = _
        field_simp
      have h5 : (c t : ℝ) * u p ≤ ∑ i ∈ S t, a p i := by rw [e, hst]; linarith
      have h6 : (c t : ℝ) * ((k : ℝ) * u p) ≤ c t * ∑ i ∈ T, a p i := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact le_of_mul_le_mul_left h6 hcpos
  refine ⟨T, hTk, ?_⟩
  rw [hL, claim2 p hpm T hpT]
  linarith


include hEt in
theorem opt_equiv (S : ℕ → Finset (Fin n)) (hS : Alg2S μ A Et S) :
    MajEquiv (OPT Et) (OPT (fun t => (⟨S t.val, (Et t).q⟩ : Request n))) := by
  classical
  set E' : Fin m → Request n := fun t => ⟨S t.val, (Et t).q⟩ with hE'
  have hE'n : E' ∈ nestClass n m q := (output_props μ A Et hEt S hS).1
  set g : Fin n → ℕ := fun j => (univ.filter (fun t : Fin m => j ∈ S t.val)).card with hg
  have hgiff : ∀ (t : Fin m) j, j ∈ S t.val ↔ t.val < g j := by
    intro t j
    exact initial_segment (fun t : Fin m => j ∈ S t.val)
      (fun s t hst h => alg2_antitone hS s.val t.val hst t.isLt.le h) t
  have hgle : ∀ j, g j ≤ m := fun j => by simpa using (univ.filter (fun t : Fin m => j ∈ S t.val)).card_le_univ
  obtain ⟨π, hπ⟩ := perm_of_count (lastNbr Et) g (by
    intro r
    rcases Nat.lt_or_ge r m with hr | hr
    · have e : univ.filter (fun j => r < g j) = S r := by
        ext j; simp only [mem_filter, mem_univ, true_and]; exact (hgiff ⟨r, hr⟩ j).symm
      rw [e, alg2_card hS r hr.le]; rfl
    · have e1 : univ.filter (fun j => r < g j) = ∅ := by
        rw [filter_eq_empty_iff]; intro j _; have := hgle j; omega
      have e2 : univ.filter (fun i => r < lastNbr Et i) = ∅ := by
        rw [filter_eq_empty_iff]; intro i _; have := lastNbr_le Et i; omega
      rw [e1, e2])
  have hN : ∀ t i, i ∈ (Et t).N ↔ π i ∈ (E' t).N := by
    intro t i
    rw [nested_mem_iff Et hEt.2 t i, ← hπ i]
    exact (hgiff t (π i)).symm
  have hN' : ∀ t i, i ∈ (E' t).N ↔ π.symm i ∈ (Et t).N := by
    intro t i; rw [hN t (π.symm i)]; simp
  have hG : WFLib.Good Et := T3.good_of_seq hEt.1
  have hG' : WFLib.Good E' := T3.good_of_seq hE'n.1
  have hopt := CM.isOPT_OPT Et (F2.exists_isOPT Et hG)
  have hopt' := CM.isOPT_OPT E' (F2.exists_isOPT E' hG')
  constructor
  · have h := hopt.2 _ (loadSet_relabel Et E' π (fun t => rfl) hN _ hopt'.1)
    exact (WFLib.majorized_comp_right_iff π).mp h
  · have h := hopt'.2 _ (loadSet_relabel E' Et π.symm (fun t => rfl) hN' _ hopt.1)
    exact (WFLib.majorized_comp_right_iff π.symm).mp h

/-- remove `r` smallest elements (a choice) -/
noncomputable def rem (S : Finset (Fin n)) (r : ℕ) (v : Fin n → ℝ) : Finset (Fin n) :=
  if h : r ≤ S.card then Classical.choose (exists_remove S v r h) else S

omit [IsProbabilityMeasure μ] in
lemma rem_spec (S : Finset (Fin n)) (r : ℕ) (v : Fin n → ℝ) (h : r ≤ S.card) :
    rem S r v ⊆ S ∧ (S \ rem S r v).card = r ∧ ∀ i ∈ S \ rem S r v, ∀ j ∈ rem S r v, v i ≤ v j := by
  unfold rem; rw [dif_pos h]
  exact Classical.choose_spec (exists_remove S v r h)

/-- the sequence of a family of sets -/
def seqOf (S : ℕ → Finset (Fin n)) : Fin m → Request n := fun t => ⟨S t.val, (Et t).q⟩

/-- the recursive construction of Algorithm 2 -/
noncomputable def build : ℕ → ℕ → Finset (Fin n)
  | 0 => fun _ => univ.filter (fun i => 0 < lastNbr Et i)
  | t + 1 => Function.update (build t) (t + 1)
      (rem (build t t) (phi Et (t + 1)) (expLoadAt μ A (seqOf Et (build t)) (t + 1)))

omit [IsProbabilityMeasure μ] in
lemma build_stable : ∀ t j, j ≤ t → build μ A Et t j = build μ A Et j j := by
  intro t
  induction t with
  | zero => intro j hj; have : j = 0 := by omega
            subst this; rfl
  | succ t ih =>
    intro j hj
    rcases Nat.lt_or_ge j (t + 1) with h | h
    · simp only [build]; rw [Function.update_of_ne (by omega)]; exact ih j (by omega)
    · have : j = t + 1 := by omega
      subst this; rfl

include hEt in
theorem exists_output : ∃ E' : Fin m → Request n, IsAlg2Output μ A Et E' := by
  classical
  set S : ℕ → Finset (Fin n) := fun j => build μ A Et j j with hSdef
  have hS0 : S 0 = univ.filter (fun i => 0 < lastNbr Et i) := rfl
  have hexp : ∀ t, expLoadAt μ A (seqOf Et (build μ A Et t)) (t + 1) =
      expLoadAt μ A (seqOf Et S) (t + 1) := by
    intro t
    apply PL.expLoadAt_congr
    intro s hs
    simp only [seqOf, hSdef]
    rw [build_stable μ A Et t s.val (by omega)]
  have hSsucc : ∀ t, S (t + 1) = rem (S t) (phi Et (t + 1)) (expLoadAt μ A (seqOf Et S) (t + 1)) := by
    intro t
    simp only [hSdef, build]
    rw [Function.update_self, hexp t]
  have hcard : ∀ t, t ≤ m → (S t).card = cnt Et t := by
    intro t
    induction t with
    | zero => intro _; rw [hS0]; rfl
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hle : phi Et (t + 1) ≤ (S t).card := by rw [h1, cnt_succ Et t]; omega
      obtain ⟨hsub, hc, -⟩ := rem_spec (S t) (phi Et (t + 1)) (expLoadAt μ A (seqOf Et S) (t + 1)) hle
      rw [hSsucc t]
      have := card_sdiff_of_subset hsub
      have h2 := cnt_succ Et t
      have h3 := card_le_card hsub
      omega
  refine ⟨seqOf Et S, S, hS0, fun t => rfl, ?_⟩
  intro t
  have hle : phi Et (t.val + 1) ≤ (S t.val).card := by
    rw [hcard t.val t.isLt.le, cnt_succ Et t.val]; omega
  obtain ⟨hsub, hc, htop⟩ := rem_spec (S t.val) (phi Et (t.val + 1))
    (expLoadAt μ A (seqOf Et S) (t.val + 1)) hle
  rw [hSsucc t.val]
  exact ⟨hsub, hc, htop⟩

include hA hEt in
theorem lemma_2' :
    (∃ E' : Fin m → Request n, IsAlg2Output μ A Et E') ∧
    ∀ E' : Fin m → Request n, IsAlg2Output μ A Et E' →
      E' ∈ nestClass n m q ∧ Majorized (WF Et) (expLoad μ A E') ∧ MajEquiv (OPT Et) (OPT E') := by
  refine ⟨exists_output μ A Et hEt, ?_⟩
  rintro E' ⟨S, hS0, hE', hS⟩
  have hEq : E' = fun t => (⟨S t.val, (Et t).q⟩ : Request n) := funext hE'
  subst hEq
  have hS' : Alg2S μ A Et S := ⟨hS0, hS⟩
  exact ⟨(output_props μ A Et hEt S hS').1, main_maj μ A hA Et hEt S hS', opt_equiv μ A Et hEt S hS'⟩

end Main

end L2
end WaterFillingMinimax


open Finset RetailVariety.Fashion

namespace WaterFillingMinimax
namespace NS

section
variable {n m : ℕ} {q : ℝ} (E : Fin m → Request n)

/-- online nodes sorted by water level -/
noncomputable def tau : Equiv.Perm (Fin m) := Tuple.sort (WFLib.lev E)

/-- the sorted water levels -/
noncomputable def hh (u : Fin m) : ℝ := WFLib.lev E (tau E u)

lemma hh_mono : Monotone (hh E) := Tuple.monotone_sort (WFLib.lev E)

/-- the nested sequence: node `u` (in level order) is adjacent to every offline node whose final
water-filling load is at least its level -/
noncomputable def nestSeq : Fin m → Request n :=
  fun u => ⟨univ.filter (fun i => hh E u ≤ WF E i), (E (tau E u)).q⟩

lemma mem_nestSeq (u : Fin m) (i : Fin n) : i ∈ (nestSeq E u).N ↔ hh E u ≤ WF E i := by
  simp [nestSeq]

lemma nestSeq_nested : IsNested (nestSeq E) := by
  intro u v huv i hi
  rw [mem_nestSeq] at hi ⊢
  exact (hh_mono E huv).trans hi

lemma alloc_pos_le (t : Fin m) (i : Fin n) (h : 0 < wfAlloc E t i) : WFLib.lev E t ≤ WF E i := by
  rw [← (WFLib.wfload_succ_of_pos E t i h).2]
  exact WFLib.wfload_le_WF E _ i

variable {E}

lemma nestSeq_class (hE : E ∈ seqClass n m q) : nestSeq E ∈ nestClass n m q := by
  have hG : WFLib.Good E := T3.good_of_seq hE
  refine ⟨⟨fun u => ⟨?_, (hE.1 (tau E u)).2⟩, ?_⟩, nestSeq_nested E⟩
  · have hs := WFLib.wfAlloc_sum E hG (tau E u)
    have hq := (hE.1 (tau E u)).2
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < wfAlloc E (tau E u) i := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, wfAlloc E (tau E u) i ≤ 0 := sum_nonpos fun i hi => hcon i hi
      linarith
    exact ⟨i, (mem_nestSeq E u i).mpr (alloc_pos_le E _ i hi)⟩
  · simp only [nestSeq]
    rw [Equiv.sum_comp (tau E) (fun t => (E t).q)]
    exact hE.2

theorem opt_le (hE : E ∈ seqClass n m q) : Majorized (OPT (nestSeq E)) (OPT E) := by
  have hG : WFLib.Good E := T3.good_of_seq hE
  have hn := nestSeq_class hE
  have hopt := CM.isOPT_OPT E (F2.exists_isOPT E hG)
  have hopt' := CM.isOPT_OPT _ (F2.exists_isOPT _ (T3.good_of_seq hn.1))
  apply hopt'.2
  obtain ⟨x, hx, hxo⟩ := hopt.1
  refine ⟨fun u => x (tau E u), ?_, ?_⟩
  · intro u
    refine ⟨(hx (tau E u)).1, ?_, (hx (tau E u)).2.2⟩
    intro i hi
    rw [mem_nestSeq, not_le] at hi
    apply (hx (tau E u)).2.1 i
    intro hiN
    have := WFLib.lev_le_WF_of_mem E (tau E u) i hiN
    simp only [hh] at hi
    linarith
  · rw [hxo]; exact (Equiv.sum_comp (tau E) x).symm

end

section Key
variable {n m : ℕ} {q : ℝ} {E : Fin m → Request n} (hE : E ∈ seqClass n m q)

/-- `ũ_s` -/
noncomputable def ut (E : Fin m → Request n) (s : ℕ) : ℝ :=
  ∑ u ∈ univ.filter (fun u : Fin m => u.val < s), (nestSeq E u).q / (nestSeq E u).N.card

include hE in
lemma key : ∀ s, s ≤ m → ∀ X : Finset (Fin n),
    (∀ u : Fin m, u.val < s → X ⊆ (nestSeq E u).N) →
    (∀ u : Fin m, s ≤ u.val → (nestSeq E u).N ⊆ X) →
    ∑ u ∈ univ.filter (fun u : Fin m => u.val < s), ∑ i ∈ X, wfAlloc E (tau E u) i ≤
      X.card * ut E s := by
  have hG : WFLib.Good E := T3.good_of_seq hE
  have hn := nestSeq_class hE
  intro s
  induction s with
  | zero => intro _ X _ _; simp [ut]
  | succ s ih =>
    intro hs X h1 h2
    set U : Fin m := ⟨s, by omega⟩ with hU
    set Y := (nestSeq E U).N with hY
    have hcpos : (0 : ℝ) < Y.card := by exact_mod_cast (hn.1.1 U).1.card_pos
    have hIH := ih (by omega) Y
      (fun u hu => hn.2 u U (Fin.le_iff_val_le_val.mpr (by simp [U]; omega)))
      (fun u hu => hn.2 U u (Fin.le_iff_val_le_val.mpr (by simp [U]; omega)))
    set F := univ.filter (fun u : Fin m => u.val < s + 1) with hF
    have hFins : F = insert U (univ.filter (fun u : Fin m => u.val < s)) := by
      ext u; simp [hF, U, Fin.ext_iff]; omega
    set mass : Fin n → ℝ := fun i => ∑ u ∈ F, wfAlloc E (tau E u) i with hmass
    have hswap : ∀ Z : Finset (Fin n), ∑ u ∈ F, ∑ i ∈ Z, wfAlloc E (tau E u) i = ∑ i ∈ Z, mass i := by
      intro Z; rw [sum_comm]
    have hut : ut E (s + 1) = ut E s + (nestSeq E U).q / Y.card := by
      simp only [ut]
      have : univ.filter (fun u : Fin m => u.val < s + 1) =
          insert U (univ.filter (fun u : Fin m => u.val < s)) := hFins
      rw [this, sum_insert (by simp [U])]; ring
    -- total mass on `Y`
    have hM : ∑ i ∈ Y, mass i ≤ Y.card * ut E (s + 1) := by
      rw [← hswap, hFins, sum_insert (by simp [U])]
      have hq : ∑ i ∈ Y, wfAlloc E (tau E U) i ≤ (nestSeq E U).q := by
        rw [show (nestSeq E U).q = (E (tau E U)).q from rfl, ← WFLib.wfAlloc_sum E hG (tau E U)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => WFLib.wfAlloc_nonneg E _ i
      rw [hut, mul_add, mul_div_cancel₀ _ (ne_of_gt hcpos)]
      linarith
    -- every node receives at most the level `hh U`
    have hlam : 0 ≤ hh E U := WFLib.lev_nonneg E hG _
    have hmass_le : ∀ i, mass i ≤ hh E U := by
      intro i
      have hb := WFLib.mass_le_lam E i (hh E U) hlam m
      refine le_trans ?_ hb
      simp only [hmass]
      have e : ∑ u ∈ F, wfAlloc E (tau E u) i = ∑ t ∈ F.map (tau E).toEmbedding, wfAlloc E t i := by
        rw [sum_map]; rfl
      rw [e]
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        simp only [mem_map, Equiv.coe_toEmbedding, hF, mem_filter, mem_univ, true_and] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨(tau E u).isLt, hh_mono E (Fin.le_iff_val_le_val.mpr (by simp [U]; omega))⟩
      · intro t _ _; exact WFLib.wfAlloc_nonneg E t i
    -- nodes of `Y \ X` receive exactly their final load, at least `hh U`
    have hmass_ge : ∀ i ∈ Y \ X, hh E U ≤ mass i := by
      intro i hi
      rw [mem_sdiff] at hi
      have hiY := (mem_nestSeq E U i).mp hi.1
      have hlate : ∀ u : Fin m, s + 1 ≤ u.val → wfAlloc E (tau E u) i = 0 := by
        intro u hu
        rcases (WFLib.wfAlloc_nonneg E (tau E u) i).lt_or_eq with hp | hz
        · exfalso
          have hnot : i ∉ (nestSeq E u).N := fun h => hi.2 (h2 u hu h)
          rw [mem_nestSeq, not_le] at hnot
          have := alloc_pos_le E _ i hp
          simp only [hh] at hnot
          linarith
        · exact hz.symm
      have hw : WF E i = mass i := by
        rw [WFLib.WF_apply, ← Equiv.sum_comp (tau E) (fun t => wfAlloc E t i),
          ← sum_filter_add_sum_filter_not univ (fun u : Fin m => u.val < s + 1)]
        have : ∑ u ∈ univ.filter (fun u : Fin m => ¬ u.val < s + 1), wfAlloc E (tau E u) i = 0 :=
          sum_eq_zero fun u hu => by
            simp only [mem_filter, mem_univ, true_and, not_lt] at hu; exact hlate u hu
        rw [this, add_zero]
      rw [← hw]; exact hiY
    have hXY : X ⊆ Y := h1 U (by simp [U])
    rw [hswap]
    have hsplit := sum_sdiff hXY (f := mass)
    have hge : (Y \ X).card * hh E U ≤ ∑ i ∈ Y \ X, mass i := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hmass_ge
    have hMle : ∑ i ∈ Y, mass i ≤ Y.card * hh E U := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun i _ => hmass_le i
    have hcd : ((Y \ X).card : ℝ) = Y.card - X.card := by
      rw [card_sdiff_of_subset hXY]; push_cast [card_le_card hXY]; ring
    rw [hcd] at hge
    set M := ∑ i ∈ Y, mass i
    set c : ℝ := (Y.card : ℝ)
    set x : ℝ := (X.card : ℝ)
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have hxc : x ≤ c := by simp only [x, c]; exact_mod_cast card_le_card hXY
    -- c * Σ_X ≤ x * M
    have hA : c * ∑ i ∈ X, mass i ≤ x * M := by nlinarith
    have hB : x * M ≤ x * (c * ut E (s + 1)) := mul_le_mul_of_nonneg_left hM hx0
    have : c * ∑ i ∈ X, mass i ≤ c * (x * ut E (s + 1)) := by nlinarith
    exact le_of_mul_le_mul_left this hcpos

end Key

theorem wf_le {n m : ℕ} {q : ℝ} {E : Fin m → Request n} (hE : E ∈ seqClass n m q) :
    Majorized (WF E) (WF (nestSeq E)) := by
  classical
  have hG : WFLib.Good E := T3.good_of_seq hE
  have hn := nestSeq_class hE
  have hG' : WFLib.Good (nestSeq E) := T3.good_of_seq hn.1
  apply WFLib.majorized_of_sets
  · rw [CM.loadSet_sum (ℓ := WF E) ⟨fun t => wfAlloc E t, fun t => WFLib.wfAlloc_mem E hG t, rfl⟩,
      CM.loadSet_sum (ℓ := WF (nestSeq E))
        ⟨fun t => wfAlloc (nestSeq E) t, fun t => WFLib.wfAlloc_mem _ hG' t, rfl⟩, hE.2, hn.1.2]
  intro R hR
  refine ⟨R, rfl, ?_⟩
  rcases R.eq_empty_or_nonempty with h0 | hne
  · subst h0; simp
  obtain ⟨j0, hj0R, hj0⟩ := R.exists_mem_eq_inf' hne (WF E)
  set lam := R.inf' hne (WF E)
  set P : Fin m → Prop := fun u => hh E u ≤ lam with hP
  have hPdown : ∀ s t : Fin m, s ≤ t → P t → P s := fun s t hst h => (hh_mono E hst).trans h
  set s := (univ.filter P).card with hs
  have hsm : s ≤ m := by simpa using (univ.filter P).card_le_univ
  have hPiff : ∀ u : Fin m, P u ↔ u.val < s := L2.initial_segment P hPdown
  have hRsub : ∀ u : Fin m, u.val < s → R ⊆ (nestSeq E u).N := by
    intro u hu i hi
    rw [mem_nestSeq]
    exact ((hPiff u).mpr hu).trans (inf'_le _ hi)
  have hsupR : ∀ u : Fin m, s ≤ u.val → (nestSeq E u).N ⊆ R := by
    intro u hu i hi
    rw [mem_nestSeq] at hi
    have hnP : ¬ P u := fun h => by have := (hPiff u).mp h; omega
    simp only [hP, not_le] at hnP
    by_contra hiR
    have := hR j0 hj0R i hiR
    rw [← hj0] at this
    linarith
  -- right side
  have hRt : ∑ i ∈ R, WF (nestSeq E) i = R.card * ut E s +
      ∑ u ∈ univ.filter (fun u : Fin m => ¬ u.val < s), (nestSeq E u).q := by
    rw [WFLib.nested_WF_set _ hG' hn.2, ← sum_filter_add_sum_filter_not univ (fun u : Fin m => u.val < s)]
    congr 1
    · simp only [ut, mul_sum]
      apply sum_congr rfl; intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      rw [inter_eq_left.mpr (hRsub u hu)]; ring
    · apply sum_congr rfl; intro u hu
      simp only [mem_filter, mem_univ, true_and, not_lt] at hu
      rw [inter_eq_right.mpr (hsupR u hu)]
      have : (0 : ℝ) < (nestSeq E u).N.card := by exact_mod_cast (hn.1.1 u).1.card_pos
      rw [mul_div_assoc, div_self (ne_of_gt this), mul_one]
  -- left side
  have hLt : ∑ i ∈ R, WF E i = ∑ u, ∑ i ∈ R, wfAlloc E (tau E u) i := by
    simp_rw [WFLib.WF_apply]
    rw [sum_comm]
    exact (Equiv.sum_comp (tau E) (fun t => ∑ i ∈ R, wfAlloc E t i)).symm
  rw [hLt, hRt, ← sum_filter_add_sum_filter_not univ (fun u : Fin m => u.val < s)]
  have hk := key hE s hsm R hRsub hsupR
  have hlate : ∑ u ∈ univ.filter (fun u : Fin m => ¬ u.val < s), ∑ i ∈ R, wfAlloc E (tau E u) i ≤
      ∑ u ∈ univ.filter (fun u : Fin m => ¬ u.val < s), (nestSeq E u).q := by
    apply sum_le_sum; intro u _
    rw [show (nestSeq E u).q = (E (tau E u)).q from rfl, ← WFLib.wfAlloc_sum E hG (tau E u)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => WFLib.wfAlloc_nonneg E _ i
  linarith

theorem exists_nested {n m : ℕ} {q : ℝ} (E : Fin m → Request n) (hE : E ∈ seqClass n m q) :
    ∃ Et ∈ nestClass n m q, Majorized (WF E) (WF Et) ∧ Majorized (OPT Et) (OPT E) :=
  ⟨nestSeq E, nestSeq_class hE, wf_le hE, opt_le hE⟩

end NS
end WaterFillingMinimax


open Finset MeasureTheory RetailVariety.Fashion WaterFillingMinimax

theorem solution {n m : ℕ} {q : ℝ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A)
    (E : Fin m → Request n) (hE : E ∈ seqClass n m q) :
    ∃ E' ∈ nestClass n m q, Majorized (WF E) (expLoad μ A E') ∧ Majorized (OPT E') (OPT E) := by
  obtain ⟨Et, hEt, h1, h2⟩ := WaterFillingMinimax.NS.exists_nested E hE
  obtain ⟨⟨E', hE'⟩, hall⟩ := WaterFillingMinimax.L2.lemma_2' μ A hA Et hEt
  obtain ⟨hE'n, hmaj, heq⟩ := hall E' hE'
  exact ⟨E', hE'n, WFLib.majorized_trans h1 hmaj, WFLib.majorized_trans heq.2 h2⟩
