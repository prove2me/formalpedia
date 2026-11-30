-- Prove2me | solution 1 for SennottDP.BOR.optimal_stationary_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:41:19.731297+00:00
-- url     : https://prove2.me/submissions/2fd9b1b6-43b8-483e-a6ea-0d5b1bc08fb6

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix
import Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges
import Theorems.hex_d4.hex_42.Thm_SennottDP_BOR_chain_first_passage

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

open Classical

section Aux
variable {S : Type} [Countable S] {Act : Type} {M : SennottDP.Discounted.MDC S Act}
lemma stateProb_eq_pw (d : RandStationaryPolicy M) (i : S) (t : ℕ) (j : S) :
    stateProb d.toPolicy i t j = pw (kerG d ∅) t i j := (chain_bridges M d).1 i t j

lemma firstPassHit_eq_fh (d : RandStationaryPolicy M) (i : S) (G : Set S) (t : ℕ) (j : S) :
    firstPassHit d.toPolicy i G t j = fh d G i t j := (chain_bridges M d).2.1 i G t j

lemma expCost_eq_mc (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j := (chain_bridges M d).2.2.1 i t

lemma passageCost_eq_mc (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j :=
  (chain_bridges M d).2.2.2 i G

lemma hitProb_eq (d : RandStationaryPolicy M) (i : S) (G : Set S) :
    hitProb d.toPolicy i G = ∑' t, fp d G i t := (chain_first_passage M d).1 i G

lemma inR_of_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : ∑' t, sv d G i t ≠ ⊤) : InR d.toPolicy i G := (chain_first_passage M d).2.1 i G h

lemma meanPassage_eq_sum_sv (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h1 : hitProb d.toPolicy i G = 1) : meanPassage d.toPolicy i G = ∑' t, sv d G i t := by
  by_cases hs : ∑' t, sv d G i t = ⊤
  · rw [hs]
    by_contra hne
    have hlt : meanPassage d.toPolicy i G < ⊤ := lt_top_iff_ne_top.2 hne
    have := (chain_first_passage M d).2.2 i G ⟨h1, hlt⟩
    rw [this, hs] at hlt; exact lt_irrefl _ hlt
  · exact (chain_first_passage M d).2.2 i G (inR_of_sum_sv d i G hs)

lemma sum_sv_ne_top_of_inR (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : InR d.toPolicy i G) : ∑' t, sv d G i t ≠ ⊤ := by
  rw [← (chain_first_passage M d).2.2 i G h]; exact h.2.ne

lemma pw_add (p : S → S → ℝ≥0∞) (n : ℕ) : ∀ u i k,
    pw p (n+u) i k = ∑' j, pw p n i j * pw p u j k := by
  intro u
  induction u with
  | zero =>
    intro i k
    simp only [pw, Nat.add_zero]
    rw [tsum_eq_single k]
    · simp
    · intro j hj; simp [hj]
  | succ u ih =>
    intro i k
    rw [← Nat.add_assoc]
    simp only [pw]
    simp_rw [ih, ENNReal.tsum_mul_right.symm, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => tsum_congr (fun l => ?_))
    ring

lemma kerG_sum_one (d : RandStationaryPolicy M) (k : S) : ∑' j, kerG d ∅ k j = 1 := by
  simp only [kerG, Set.mem_empty_iff_false, if_false]
  rw [ENNReal.tsum_comm]
  calc ∑' a, ∑' j, d.dist k a * M.P k a j = ∑' a, d.dist k a * ∑' j, M.P k a j := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = ∑ a ∈ M.A k, d.dist k a * ∑' j, M.P k a j := by
        rw [tsum_eq_sum]
        intro a ha; simp [d.dist_supp k a ha]
    _ = ∑ a ∈ M.A k, d.dist k a := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [M.P_sum k a ha, mul_one]
    _ = 1 := d.dist_sum k

lemma kerG_eq (d : RandStationaryPolicy M) (G : Set S) (k j : S) :
    kerG d G k j = if j ∈ G then 0 else kerG d ∅ k j := by
  simp [kerG]

lemma pw_zero_apply (p : S → S → ℝ≥0∞) (i j : S) : pw p 0 i j = if i = j then 1 else 0 := rfl

lemma pw_succ_apply (p : S → S → ℝ≥0∞) (n : ℕ) (i j : S) :
    pw p (n+1) i j = ∑' k, pw p n i k * p k j := rfl

lemma tsum_pw_zero (p : S → S → ℝ≥0∞) (i : S) (g : S → ℝ≥0∞) :
    ∑' j, pw p 0 i j * g j = g i := by
  rw [tsum_eq_single i]
  · simp [pw]
  · intro j hj; simp [pw, Ne.symm hj]

lemma pw_sum_one (d : RandStationaryPolicy M) : ∀ t i, ∑' j, pw (kerG d ∅) t i j = 1 := by
  intro t
  induction t with
  | zero => intro i; simpa using tsum_pw_zero (kerG d ∅) i (fun _ => 1)
  | succ t ih =>
    intro i
    simp only [pw]
    rw [ENNReal.tsum_comm]
    calc ∑' k, ∑' j, pw (kerG d ∅) t i k * kerG d ∅ k j
        = ∑' k, pw (kerG d ∅) t i k * ∑' j, kerG d ∅ k j := by simp_rw [ENNReal.tsum_mul_left]
      _ = 1 := by simp_rw [kerG_sum_one, mul_one]; exact ih i

lemma pw_mul_le (p : S → S → ℝ≥0∞) (a b : ℕ) (i k x : S) :
    pw p a i k * pw p b k x ≤ pw p (a + b) i x := by
  rw [pw_add]
  exact ENNReal.le_tsum (f := fun j => pw p a i j * pw p b j x) k

/-! ### Survival and first passage on the matrix side -/

lemma fh_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (j : S) :
    fh d G i (t+1) j = if j ∈ G then ∑' k, pw (kerG d G) t i k * kerG d ∅ k j else 0 := rfl

lemma fh_zero (d : RandStationaryPolicy M) (G : Set S) (i j : S) : fh d G i 0 j = 0 := rfl

/-- One step: mass that survives `t` steps either enters `G` at `t+1` or survives `t+1` steps. -/
lemma step_split (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) (w : S → ℝ≥0∞) :
    ∑' k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, fh d G i (t+1) j * w j + ∑' j, pw (kerG d G) (t+1) i j * w j := by
  have e : ∀ k, pw (kerG d G) t i k * ∑' j, kerG d ∅ k j * w j =
      ∑' j, (if j ∈ G then pw (kerG d G) t i k * kerG d ∅ k j * w j else 0) +
      ∑' j, pw (kerG d G) t i k * kerG d G k j * w j := by
    intro k
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun j => ?_)
    rw [kerG_eq d G k j]
    by_cases hj : j ∈ G <;> simp [hj, mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_add]
  congr 1
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [fh_succ]
    by_cases hj : j ∈ G
    · simp only [hj, if_true]
      rw [ENNReal.tsum_mul_right]
    · simp [hj]
  · rw [ENNReal.tsum_comm]
    refine tsum_congr (fun j => ?_)
    rw [pw_succ_apply, ENNReal.tsum_mul_right]

lemma sv_succ (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) :
    sv d G i t = ∑' j, fh d G i (t+1) j + sv d G i (t+1) := by
  have := step_split d G i t (fun _ => 1)
  simp only [mul_one, kerG_sum_one] at this
  exact this

lemma sv_zero (d : RandStationaryPolicy M) (G : Set S) (i : S) : sv d G i 0 = 1 := by
  simpa [sv] using tsum_pw_zero (kerG d G) i (fun _ => 1)

lemma sv_add_partial (d : RandStationaryPolicy M) (G : Set S) (i : S) :
    ∀ t, sv d G i t + ∑ s ∈ Finset.range (t+1), fp d G i s = 1 := by
  intro t
  induction t with
  | zero => simp [sv_zero, fp, fh_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, sv_succ d G i t, fp]
    ring

lemma partial_fp_le_one (d : RandStationaryPolicy M) (G : Set S) (i : S) (t : ℕ) :
    ∑ s ∈ Finset.range t, fp d G i s ≤ 1 := by
  cases t with
  | zero => simp
  | succ t => rw [← sv_add_partial d G i t]; exact le_add_self

lemma tsum_fp_le_one (d : RandStationaryPolicy M) (G : Set S) (i : S) :
    ∑' t, fp d G i t ≤ 1 :=
  ENNReal.tsum_le_of_sum_range_le (fun t => partial_fp_le_one d G i t)

lemma ennsum_split (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' i, f i = ∑ i ∈ Finset.range k, f i + ∑' i, f (i + k) :=
  ((ENNReal.summable (f := fun n => f (n + k))).sum_add_tsum_nat_add').symm

/-! ### Bridges between history sums and matrix quantities -/

lemma sv_eq_tail (d : RandStationaryPolicy M) (i : S) (G : Set S) (h1 : hitProb d.toPolicy i G = 1)
    (N : ℕ) : sv d G i N = ∑' t, fp d G i (t + (N+1)) := by
  rw [hitProb_eq] at h1
  have e1 := sv_add_partial d G i N
  have e2 : ∑' t, fp d G i t = ∑ s ∈ Finset.range (N+1), fp d G i s + ∑' t, fp d G i (t + (N+1)) :=
    ennsum_split _ (N+1)
  rw [h1] at e2
  have hfin : ∑ s ∈ Finset.range (N+1), fp d G i s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (partial_fp_le_one d G i (N+1))
  have := e1.trans e2
  rw [add_comm (sv d G i N)] at this
  exact (ENNReal.add_right_inj hfin).1 this

lemma expCost_eq (d : RandStationaryPolicy M) (i : S) (t : ℕ) :
    expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j :=
  expCost_eq_mc d i t

lemma pw_succ_mem (d : RandStationaryPolicy M) (G : Set S) (t : ℕ) (i x : S) (hx : x ∈ G) :
    pw (kerG d G) (t+1) i x = 0 := by
  rw [pw_succ_apply]
  refine ENNReal.tsum_eq_zero.2 (fun l => ?_)
  simp [kerG, hx]

lemma pw_succ_not_mem (d : RandStationaryPolicy M) (G : Set S) (t : ℕ) (i x : S) (hx : x ∉ G) :
    pw (kerG d G) (t+1) i x = ∑' l, pw (kerG d G) t i l * kerG d ∅ l x := by
  rw [pw_succ_apply]
  refine tsum_congr (fun l => ?_)
  rw [kerG_eq d G l x, if_neg hx]

/-- Last exit decomposition (inequality): paths from `i` that visit `j` at time `s` and then avoid
`j` up to time `t`. -/
lemma last_exit_le (d : RandStationaryPolicy M) (i j : S) : ∀ (t : ℕ) (k : S),
    ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i j * pw (kerG d {j}) (t - s) j k ≤
      pw (kerG d ∅) t i k := by
  intro t
  induction t with
  | zero =>
    intro k
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self]
    by_cases hk : j = k
    · subst hk; simp [pw_zero_apply]
    · simp [pw_zero_apply, hk]
  | succ t ih =>
    intro k
    rw [Finset.sum_range_succ, Nat.sub_self]
    by_cases hk : k = j
    · subst hk
      have h0 : ∀ s ∈ Finset.range (t + 1),
          pw (kerG d ∅) s i k * pw (kerG d {k}) (t + 1 - s) k k = 0 := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [show t + 1 - s = (t - s) + 1 by omega, pw_succ_mem d {k} _ _ _ rfl, mul_zero]
      rw [Finset.sum_eq_zero h0]
      simp [pw_zero_apply]
    · have h0 : pw (kerG d {j}) 0 j k = 0 := by simp [pw_zero_apply, Ne.symm hk]
      rw [h0, mul_zero, add_zero]
      have hs : ∀ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i j * pw (kerG d {j}) (t + 1 - s) j k =
          ∑' m, pw (kerG d ∅) s i j * pw (kerG d {j}) (t - s) j m * kerG d ∅ m k := by
        intro s hs
        rw [Finset.mem_range] at hs
        rw [show t + 1 - s = (t - s) + 1 by omega, pw_succ_not_mem d {j} _ _ _ hk,
          ← ENNReal.tsum_mul_left]
        exact tsum_congr (fun m => by ring)
      rw [Finset.sum_congr rfl hs, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
        pw_succ_apply]
      refine ENNReal.tsum_le_tsum (fun m => ?_)
      rw [← Finset.sum_mul]
      gcongr
      exact ih m

/-- Last exit decomposition from the state `j` itself (reverse inequality). -/
lemma last_exit_ge (d : RandStationaryPolicy M) (j : S) : ∀ (n : ℕ) (k : S),
    pw (kerG d ∅) n j k ≤
      ∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n - m) j k := by
  intro n
  induction n with
  | zero => intro k; simp [pw_zero_apply]
  | succ n ih =>
    intro k
    rw [Finset.sum_range_succ, Nat.sub_self]
    by_cases hk : k = j
    · subst hk
      simp [pw_zero_apply]
    · rw [pw_succ_apply]
      calc ∑' l, pw (kerG d ∅) n j l * kerG d ∅ l k
          ≤ ∑' l, (∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n - m) j l) *
              kerG d ∅ l k := by gcongr with l; exact ih l
        _ = ∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n + 1 - m) j k := by
            simp_rw [Finset.sum_mul]
            rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
            refine Finset.sum_congr rfl (fun m hm => ?_)
            rw [Finset.mem_range] at hm
            rw [show n + 1 - m = (n - m) + 1 by omega, pw_succ_not_mem d {j} _ _ _ hk,
              ← ENNReal.tsum_mul_left]
            exact tsum_congr (fun l => by ring)
        _ ≤ _ := le_self_add

lemma sv_mul_le_one (d : RandStationaryPolicy M) (i k : S) (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * sv d {k} k (t - s) ≤ 1 := by
  calc ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * sv d {k} k (t - s)
      = ∑' x, ∑ s ∈ Finset.range (t + 1), pw (kerG d ∅) s i k * pw (kerG d {k}) (t - s) k x := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [sv, ENNReal.tsum_mul_left]
    _ ≤ ∑' x, pw (kerG d ∅) t i x := ENNReal.tsum_le_tsum (fun x => last_exit_le d i k t x)
    _ = 1 := pw_sum_one d t i

lemma cesaro_bound (d : RandStationaryPolicy M) (i k : S) (N n : ℕ) :
    (∑ m ∈ Finset.range N, sv d {k} k m) * ∑ u ∈ Finset.range n, pw (kerG d ∅) u i k ≤
      ((n + N : ℕ) : ℝ≥0∞) := by
  have hR : ∑ t ∈ Finset.range (n + N), ∑ m ∈ Finset.range (t + 1),
      sv d {k} k m * pw (kerG d ∅) (t - m) i k ≤ ((n + N : ℕ) : ℝ≥0∞) := by
    calc _ ≤ ∑ t ∈ Finset.range (n + N), (1 : ℝ≥0∞) := by
          gcongr with t
          have := sv_mul_le_one d i k t
          rw [← Finset.sum_range_reflect] at this
          refine le_trans (le_of_eq ?_) this
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [Finset.mem_range] at hm
          rw [mul_comm, show t - (t + 1 - 1 - m) = m by omega, show t + 1 - 1 - m = t - m by omega]
      _ = _ := by simp
  refine le_trans ?_ hR
  rw [Finset.sum_comm' (t' := Finset.range (n + N)) (s' := fun m => Finset.Ico m (n + N))
    (h := fun t m => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  rw [Finset.sum_mul]
  calc ∑ m ∈ Finset.range N, sv d {k} k m * ∑ u ∈ Finset.range n, pw (kerG d ∅) u i k
      ≤ ∑ m ∈ Finset.range (n + N), sv d {k} k m * ∑ u ∈ Finset.range (n + N - m),
          pw (kerG d ∅) u i k := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset
          (Finset.range_subset_range.2 (Nat.le_add_left N n)))
        gcongr with m hm
        rw [Finset.mem_range] at hm
        omega
    _ = _ := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        simp

lemma cesaro_tendsto_zero (d : RandStationaryPolicy M) (i k : S)
    (h : ∑' t, sv d {k} k t = ⊤) :
    Tendsto (fun n : ℕ => (∑ u ∈ Finset.range n, pw (kerG d ∅) u i k) / (n : ℝ≥0∞)) atTop
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall (fun _ => by rw [hεt]; exact le_top)
  have hpart : Tendsto (fun N => ∑ m ∈ Finset.range N, sv d {k} k m) atTop (𝓝 ⊤) := by
    rw [← h]; exact ENNReal.tendsto_nat_tsum _
  have h2 : (2 : ℝ≥0∞) * ε⁻¹ < ⊤ := ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.2 hε)
  obtain ⟨N, hN⟩ := (hpart.eventually (lt_mem_nhds h2)).exists
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  set U := ∑ u ∈ Finset.range n, pw (kerG d ∅) u i k
  have hb := cesaro_bound d i k N n
  have h3 : 2 * (ε⁻¹ * U) ≤ 2 * n := by
    calc 2 * (ε⁻¹ * U) = (2 * ε⁻¹) * U := by ring
      _ ≤ (∑ m ∈ Finset.range N, sv d {k} k m) * U := by gcongr
      _ ≤ ((n + N : ℕ) : ℝ≥0∞) := hb
      _ ≤ 2 * n := by
          rw [two_mul]; push_cast; gcongr
  have h4 : ε⁻¹ * U ≤ n := (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3
  apply ENNReal.div_le_of_le_mul
  have hε0 : ε ≠ 0 := hε.ne'
  calc U = (ε * ε⁻¹) * U := by rw [ENNReal.mul_inv_cancel hε0 hεt, one_mul]
    _ = ε * (ε⁻¹ * U) := by ring
    _ ≤ ε * n := by gcongr

lemma sv_tendsto_zero (d : RandStationaryPolicy M) (i : S) (G : Set S)
    (h : hitProb d.toPolicy i G = 1) : Tendsto (sv d G i) atTop (𝓝 0) := by
  have hf : ∑' t, fp d G i t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_fp_le_one d G i)
  have := (ENNReal.tendsto_sum_nat_add (fp d G i) hf).comp (tendsto_add_atTop_nat 1)
  refine this.congr (fun N => ?_)
  simp only [Function.comp]
  rw [sv_eq_tail d i G h N]

lemma pw_taboo_eq_of_no_reach (d : RandStationaryPolicy M) (j k : S)
    (h : ∀ n, pw (kerG d ∅) n k j = 0) : ∀ u x, pw (kerG d {j}) u k x = pw (kerG d ∅) u k x := by
  intro u
  induction u with
  | zero => intro x; rfl
  | succ u ih =>
    intro x
    by_cases hx : x = j
    · subst hx; rw [pw_succ_mem d {x} _ _ _ rfl, h]
    · rw [pw_succ_not_mem d {j} _ _ _ hx, pw_succ_apply]
      simp_rw [ih]

/-- If `j` is recurrent and `j` leads to `k`, then `k` leads to `j`. -/
lemma leads_back (d : RandStationaryPolicy M) (j k : S) (hrec : hitProb d.toPolicy j {j} = 1)
    (hjk : ∃ n, pw (kerG d ∅) n j k ≠ 0) : ∃ n, pw (kerG d ∅) n k j ≠ 0 := by
  by_contra hno
  push_neg at hno
  have hkj : k ≠ j := by
    rintro rfl; have := hno 0; simp [pw_zero_apply] at this
  obtain ⟨n, hn⟩ := hjk
  have hle := last_exit_ge d j n k
  have hsum : ∑ m ∈ Finset.range (n + 1), pw (kerG d ∅) m j j * pw (kerG d {j}) (n - m) j k ≠ 0 :=
    fun h0 => hn (le_antisymm (h0 ▸ hle) zero_le)
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : pw (kerG d {j}) (n - m) j k ≠ 0 := right_ne_zero_of_mul hm
  set r := n - m
  have hsv1 : ∀ t, sv d {j} k t = 1 := by
    intro t; rw [sv]; simp_rw [pw_taboo_eq_of_no_reach d j k hno t]; exact pw_sum_one d t k
  have hlow : ∀ t, pw (kerG d {j}) r j k ≤ sv d {j} j (r + t) := by
    intro t
    calc pw (kerG d {j}) r j k = pw (kerG d {j}) r j k * sv d {j} k t := by rw [hsv1, mul_one]
      _ = ∑' x, pw (kerG d {j}) r j k * pw (kerG d {j}) t k x := by
          rw [sv, ENNReal.tsum_mul_left]
      _ ≤ ∑' x, pw (kerG d {j}) (r + t) j x :=
          ENNReal.tsum_le_tsum (fun x => pw_mul_le _ r t j k x)
  have hlim := (sv_tendsto_zero d j {j} hrec).comp (tendsto_add_atTop_nat r)
  have : pw (kerG d {j}) r j k ≤ 0 := by
    refine ge_of_tendsto (hlim.congr (fun t => ?_)) (Eventually.of_forall hlow)
    simp [Function.comp, add_comm]
  exact hc (le_antisymm this zero_le)

lemma cst_toRand (e : StationaryPolicy M) (k : S) : cst e.toRand k = (M.C k (e.1 k) : ℝ≥0∞) := by
  unfold cst
  rw [Finset.sum_eq_single_of_mem (e.1 k) (e.2 k)]
  · simp [StationaryPolicy.toRand]
  · intro b _ hb; simp [StationaryPolicy.toRand, hb]

lemma leadsTo_iff (d : RandStationaryPolicy M) (i j : S) :
    LeadsTo d.toPolicy i j ↔ ∃ n, pw (kerG d ∅) n i j ≠ 0 := by
  simp [LeadsTo, stateProb_eq_pw]

lemma posRecurrent_iff (d : RandStationaryPolicy M) (j : S) :
    PosRecurrent d.toPolicy j ↔ ∑' t, sv d {j} j t ≠ ⊤ := by
  constructor
  · intro h; exact sum_sv_ne_top_of_inR d j {j} h
  · intro h; exact inR_of_sum_sv d j {j} h

lemma horizonCost_eq (d : RandStationaryPolicy M) (n : ℕ) (i : S) :
    horizonCost d.toPolicy n i = ∑ t ∈ Finset.range n, ∑' k, pw (kerG d ∅) t i k * cst d k := by
  simp [horizonCost, expCost_eq]

/-- If the time-average occupation of every state of a finite set `D` tends to zero, and every
state outside `D` costs at least `B`, then the average cost is at least `B`. -/
lemma avgCost_ge_of_cesaro (d : RandStationaryPolicy M) (i : S) (D : Set S) (hD : D.Finite)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (hc : ∀ k, k ∉ D → B ≤ cst d k)
    (hces : ∀ k ∈ D, Tendsto (fun n : ℕ => (∑ u ∈ Finset.range n, pw (kerG d ∅) u i k) / (n : ℝ≥0∞))
      atTop (𝓝 0)) :
    B ≤ avgCost d.toPolicy i := by
  set W : ℕ → ℝ≥0∞ := fun n => ∑ k ∈ hD.toFinset, ∑ u ∈ Finset.range n, pw (kerG d ∅) u i k
  have hW : Tendsto (fun n : ℕ => W n / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => ∑ k ∈ hD.toFinset,
        (∑ u ∈ Finset.range n, pw (kerG d ∅) u i k) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
      have := tendsto_finset_sum hD.toFinset (fun k hk => hces k (hD.mem_toFinset.1 hk))
      simpa using this
    refine this.congr (fun n => ?_)
    simp only [W, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  have hstep : ∀ t, B ≤ ∑' k, pw (kerG d ∅) t i k * cst d k +
      B * ∑ k ∈ hD.toFinset, pw (kerG d ∅) t i k := by
    intro t
    calc B = ∑' k, pw (kerG d ∅) t i k * B := by rw [ENNReal.tsum_mul_right, pw_sum_one, one_mul]
      _ ≤ ∑' k, (pw (kerG d ∅) t i k * cst d k + (if k ∈ D then pw (kerG d ∅) t i k * B else 0)) := by
          refine ENNReal.tsum_le_tsum (fun k => ?_)
          by_cases hk : k ∈ D
          · simp [hk]
          · simp only [hk, if_false, add_zero]; gcongr; exact hc k hk
      _ = _ := by
          rw [ENNReal.tsum_add]
          congr 1
          rw [Finset.mul_sum, tsum_eq_sum (s := hD.toFinset)
            (fun k hk => by rw [if_neg (by simpa using hk)])]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [if_pos (hD.mem_toFinset.1 hk), mul_comm]
  have hn : ∀ n : ℕ, 1 ≤ n → B - B * (W n / n) ≤ horizonCost d.toPolicy n i / n := by
    intro n hn
    rw [horizonCost_eq, tsub_le_iff_right]
    have hsum : B * n ≤ ∑ t ∈ Finset.range n, ∑' k, pw (kerG d ∅) t i k * cst d k + B * W n := by
      calc B * n = ∑ t ∈ Finset.range n, B := by simp [mul_comm]
        _ ≤ ∑ t ∈ Finset.range n, (∑' k, pw (kerG d ∅) t i k * cst d k +
              B * ∑ k ∈ hD.toFinset, pw (kerG d ∅) t i k) := Finset.sum_le_sum (fun t _ => hstep t)
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            exact Finset.sum_comm
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    calc B = B * n / n := by rw [ENNReal.mul_div_cancel_right hn0 hnt]
      _ ≤ (∑ t ∈ Finset.range n, ∑' k, pw (kerG d ∅) t i k * cst d k + B * W n) / n := by gcongr
      _ = _ := by rw [ENNReal.add_div, mul_div_assoc]
  have hlim : Tendsto (fun n : ℕ => B - B * (W n / n)) atTop (𝓝 (B - B * 0)) := by
    refine ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.Tendsto.const_mul hW (Or.inr hB))
      (Or.inl hB)
  rw [mul_zero, tsub_zero] at hlim
  unfold avgCost
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup (eventually_atTop.2 ⟨1, hn⟩)

lemma cesaro_zero_of_no_reach (d : RandStationaryPolicy M) (i k : S)
    (h : ∀ n, pw (kerG d ∅) n i k = 0) :
    Tendsto (fun n : ℕ => (∑ u ∈ Finset.range n, pw (kerG d ∅) u i k) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
  simp [h]

/-- If `j` is not positive recurrent and `k` leads to `j`, the time-average occupation of `k`
from `j` tends to zero. -/
lemma cesaro_zero_of_leads_to_null (d : RandStationaryPolicy M) (j k : S)
    (hnull : ∑' t, sv d {j} j t = ⊤) (hkj : ∃ b, pw (kerG d ∅) b k j ≠ 0) :
    Tendsto (fun n : ℕ => (∑ u ∈ Finset.range n, pw (kerG d ∅) u j k) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := hkj
  set c := pw (kerG d ∅) b k j
  have hc1 : c ≤ 1 := le_trans (ENNReal.le_tsum (f := fun x => pw (kerG d ∅) b k x) j)
    (pw_sum_one d b k).le
  have hbound : ∀ n : ℕ, (∑ u ∈ Finset.range n, pw (kerG d ∅) u j k) / n ≤
      c⁻¹ * ((∑ u ∈ Finset.range n, pw (kerG d ∅) u j j) / n + (b : ℝ≥0∞) / n) := by
    intro n
    have h1 : c * ∑ u ∈ Finset.range n, pw (kerG d ∅) u j k ≤
        ∑ u ∈ Finset.range n, pw (kerG d ∅) u j j + b := by
      calc c * ∑ u ∈ Finset.range n, pw (kerG d ∅) u j k
          = ∑ u ∈ Finset.range n, pw (kerG d ∅) u j k * c := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        _ ≤ ∑ u ∈ Finset.range n, pw (kerG d ∅) (u + b) j j :=
            Finset.sum_le_sum (fun u _ => pw_mul_le _ u b j k j)
        _ ≤ ∑ u ∈ Finset.range (n + b), pw (kerG d ∅) u j j := by
            rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
            rw [Finset.sum_Ico_add' (f := fun u => pw (kerG d ∅) u j j) 0 n b]
            refine Finset.sum_le_sum_of_subset (fun u hu => ?_)
            simp only [Finset.mem_Ico] at hu ⊢; omega
        _ = ∑ u ∈ Finset.range n, pw (kerG d ∅) u j j +
              ∑ u ∈ Finset.Ico n (n + b), pw (kerG d ∅) u j j := by
            rw [Finset.sum_range_add_sum_Ico _ (Nat.le_add_right n b)]
        _ ≤ ∑ u ∈ Finset.range n, pw (kerG d ∅) u j j + ∑ u ∈ Finset.Ico n (n + b), (1 : ℝ≥0∞) := by
            gcongr with u
            exact le_trans (ENNReal.le_tsum (f := fun x => pw (kerG d ∅) u j x) j)
              (pw_sum_one d u j).le
        _ = _ := by simp
    calc (∑ u ∈ Finset.range n, pw (kerG d ∅) u j k) / n
        = c⁻¹ * (c * ∑ u ∈ Finset.range n, pw (kerG d ∅) u j k) / n := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hb (ne_top_of_le_ne_top ENNReal.one_ne_top hc1),
            one_mul]
      _ ≤ c⁻¹ * (∑ u ∈ Finset.range n, pw (kerG d ∅) u j j + b) / n := by gcongr
      _ = _ := by rw [mul_div_assoc, ENNReal.add_div]
  have hlim : Tendsto (fun n : ℕ => c⁻¹ * ((∑ u ∈ Finset.range n, pw (kerG d ∅) u j j) / n +
      (b : ℝ≥0∞) / n)) atTop (𝓝 (c⁻¹ * (0 + 0))) := by
    refine ENNReal.Tendsto.const_mul ((cesaro_tendsto_zero d j j hnull).add ?_) (Or.inr ?_)
    · have := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (Or.inr (ENNReal.natCast_ne_top b))
      simpa [div_eq_mul_inv] using this
    · simpa using hb
  simp only [add_zero, mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hbound

lemma leadsTo_trans (d : RandStationaryPolicy M) {a b c : S} (h1 : LeadsTo d.toPolicy a b)
    (h2 : LeadsTo d.toPolicy b c) : LeadsTo d.toPolicy a c := by
  rw [leadsTo_iff] at *
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, fun h0 => (mul_ne_zero hn hm) (le_antisymm (h0 ▸ pw_mul_le _ n m a b c) zero_le)⟩

/-- Theorem 7.5.6(ii) (Sennott 1999, p. 145), for an average cost optimal stationary policy `e`
when the minimum average cost is a constant `J` and the set `D(e)` is finite. -/
theorem part_ii (J : ℝ) (hJ : ∀ i, avgValue M i = ENNReal.ofReal J) (ε : ℝ) (hε : 0 < ε)
    (e : StationaryPolicy M) (he : IsAvgOptimal e.toPolicy)
    (hfin : (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).Finite) (i0 : S) :
    (∃ j ∈ lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε), PosRecurrent e.toPolicy j) ∧
    (∀ F : Finset S, (∀ j ∈ F, PosRecurrent e.toPolicy j) →
      (∀ j ∈ F, ∀ k ∈ F, j ≠ k → ¬ Communicate e.toPolicy j k) →
      ((F.card : ℕ) : ℕ∞) ≤ (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).encard) ∧
    (∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j) := by
  set D := lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε) with hDdef
  set B := ENNReal.ofReal J + ENNReal.ofReal ε
  set d := e.toRand
  have hB : B ≠ ⊤ := by simp [B]
  have hc : ∀ k, k ∉ D → B ≤ cst d k := by
    intro k hk
    rw [cst_toRand]
    simp only [hDdef, lowCostSetOf, Set.mem_setOf_eq, not_le] at hk
    exact hk.le
  have hlt : ∀ i, avgCost e.toPolicy i < B := by
    intro i
    rw [he i, hJ i]
    exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (by simpa using hε)
  have hcontra : ∀ i, (∀ k ∈ D, Tendsto (fun n : ℕ =>
      (∑ u ∈ Finset.range n, pw (kerG d ∅) u i k) / (n : ℝ≥0∞)) atTop (𝓝 0)) → False := by
    intro i hces
    have := avgCost_ge_of_cesaro d i D hfin B hB hc hces
    exact (lt_irrefl _ (lt_of_le_of_lt this (hlt i)))
  have hrecpos : ∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j := by
    intro j hrec
    by_contra hnp
    have hnull : ∑' t, sv d {j} j t = ⊤ := by
      by_contra h; exact hnp ((posRecurrent_iff d j).2 h)
    refine hcontra j (fun k _ => ?_)
    by_cases hr : ∃ n, pw (kerG d ∅) n j k ≠ 0
    · exact cesaro_zero_of_leads_to_null d j k hnull (leads_back d j k hrec hr)
    · push_neg at hr
      exact cesaro_zero_of_no_reach d j k hr
  refine ⟨?_, ?_, hrecpos⟩
  · by_contra h
    push_neg at h
    refine hcontra i0 (fun k hk => ?_)
    have hnull : ∑' t, sv d {k} k t = ⊤ := by
      by_contra h'; exact h k hk ((posRecurrent_iff d k).2 h')
    exact cesaro_tendsto_zero d i0 k hnull
  · intro F hF hF'
    have key : ∀ j ∈ F, ∃ k ∈ D, LeadsTo e.toPolicy j k ∧ LeadsTo e.toPolicy k j := by
      intro j hj
      by_contra hno
      push_neg at hno
      refine hcontra j (fun k hk => ?_)
      have hr : ∀ n, pw (kerG d ∅) n j k = 0 := by
        by_contra hr
        push_neg at hr
        have hl : LeadsTo e.toPolicy j k := (leadsTo_iff d j k).2 hr
        exact hno k hk hl ((leadsTo_iff d k j).2 (leads_back d j k (hF j hj).1 hr))
      exact cesaro_zero_of_no_reach d j k hr
    choose! φ hφD hφ1 hφ2 using key
    rw [← Set.encard_coe_eq_coe_finsetCard]
    refine Set.encard_le_encard_of_injOn (f := φ) (fun j hj => hφD j hj) (fun j1 hj1 j2 hj2 h12 => ?_)
    by_contra hne
    refine hF' j1 hj1 j2 hj2 hne ⟨?_, ?_⟩
    · exact leadsTo_trans d (hφ1 j1 hj1) (h12 ▸ hφ2 j2 hj2)
    · exact leadsTo_trans d (hφ1 j2 hj2) (h12 ▸ hφ2 j1 hj1)

end Aux

end SennottDP.BOR

open SennottDP.BOR in
theorem solution {S Act : Type} [Countable S]
    (M : SennottDP.Discounted.MDC S Act) (J : ℝ) (hJ : ∀ i, avgValue M i = ENNReal.ofReal J)
    (ε : ℝ) (hε : 0 < ε) (e : StationaryPolicy M) (he : IsAvgOptimal e.toPolicy)
    (hfin : (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).Finite) (i0 : S) :
    (∃ j ∈ lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε), PosRecurrent e.toPolicy j) ∧
    (∀ F : Finset S, (∀ j ∈ F, PosRecurrent e.toPolicy j) →
      (∀ j ∈ F, ∀ k ∈ F, j ≠ k → ¬ Communicate e.toPolicy j k) →
      ((F.card : ℕ) : ℕ∞) ≤ (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).encard) ∧
    (∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j) :=
  part_ii J hJ ε hε e he hfin i0
