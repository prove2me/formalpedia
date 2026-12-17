-- Prove2me | solution 1 for Sennott1989.AvgCost.proposition_5_i
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-02T08:37:43.501153+00:00
-- url     : https://prove2.me/submissions/21c81355-e75b-43b5-a272-5cd24a843cf9

import Mathlib
import Definitions.hex_15.hex_4d.Def_Sennott1989_AvgCost_Assumptions
import Theorems.hex_f1.hex_f3.Thm_SennottDP_BOR_relValue_le_passageCost
import Theorems.hex_e4.hex_05.Thm_SennottDP_BOR_sen12_of_standard
import Theorems.hex_f2.hex_de.Thm_SennottDP_MarkovCost_lyapunov_criteria_z_standard
import Theorems.hex_6e.hex_87.Thm_SennottDP_MarkovCost_passage_cost_identities
import Theorems.hex_f7.hex_9e.Thm_SennottDP_MarkovCost_first_passage_identities
import Theorems.hex_e8.hex_e7.Thm_SennottDP_MarkovCost_lyapunov_return_cost_finite

open scoped ENNReal NNReal
open Filter Topology

namespace Sennott1989Prop5iAux

open SennottDP

variable {Act : Type}

/-- The BOR randomized stationary policy of a stationary policy `f`. -/
noncomputable def dOf {M : Discounted.MDC ℕ Act} (f : Discounted.StationaryPolicy M) :
    BOR.RandStationaryPolicy M :=
  BOR.StationaryPolicy.toRand (⟨f.1, f.2⟩ : BOR.StationaryPolicy M)

/-- The two `histProb` recursions agree. -/
theorem histProb_eq {M : Discounted.MDC ℕ Act} (θ : Discounted.Policy M) (i : ℕ) :
    ∀ n s as, Discounted.histProb M θ i n s as = BOR.histProb θ i n s as := by
  intro n
  induction n with
  | zero => intro s as; rfl
  | succ n ih =>
    intro s as
    simp only [Discounted.histProb, BOR.histProb, ih]

theorem valueFn_eq (M : Discounted.MDC ℕ Act) (α : ℝ≥0) (i : ℕ) :
    Discounted.valueFn M α i = BOR.valueFn M (α : ℝ) i := by
  unfold Discounted.valueFn BOR.valueFn
  congr 1
  funext θ
  unfold Discounted.discountedCost BOR.discCost Discounted.expCost BOR.expCost BOR.stepCost
  simp only [ENNReal.ofReal_coe_nnreal, histProb_eq]

section Bridge

open Classical

variable {M : Discounted.MDC ℕ Act} (f : Discounted.StationaryPolicy M)

theorem dist_apply (n : ℕ) (s : Fin (n + 1) → ℕ) (as : Fin n → Act) (a : Act) :
    (dOf f).toPolicy.dist n s as a = if a = f.1 (s (Fin.last n)) then 1 else 0 := rfl

theorem hist_collapse (i : ℕ) : ∀ (t : ℕ) (s : Fin (t + 1) → ℕ) (as : Fin t → Act),
    BOR.histProb (dOf f).toPolicy i t s as =
      if s 0 = i ∧ ∀ k : Fin t, as k = f.1 (s k.castSucc) then
        MarkovCost.pathProb (Sennott1989.AvgCost.inducedChain M f) s else 0 := by
  intro t
  induction t with
  | zero =>
    intro s as
    simp [BOR.histProb, MarkovCost.pathProb]
  | succ t ih =>
    intro s as
    rw [BOR.histProb, ih, dist_apply]
    have hp : MarkovCost.pathProb (Sennott1989.AvgCost.inducedChain M f) s =
        MarkovCost.pathProb (Sennott1989.AvgCost.inducedChain M f) (Fin.init s) *
          M.P (s (Fin.last t).castSucc) (f.1 (s (Fin.last t).castSucc)) (s (Fin.last (t + 1))) := by
      unfold MarkovCost.pathProb
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.init, Fin.succ_castSucc, Fin.succ_last]
      rfl
    rw [hp]
    have h0 : Fin.init s 0 = s 0 := rfl
    have hinit : ∀ k : Fin t, Fin.init s k.castSucc = s k.castSucc.castSucc := fun k => rfl
    have hlast : Fin.init s (Fin.last t) = s (Fin.last t).castSucc := rfl
    simp only [h0, hinit, hlast, Fin.init, Fin.forall_fin_succ' (P := fun k => as k = _)]
    by_cases hs0 : s 0 = i
    · by_cases hk : ∀ k : Fin t, as k.castSucc = f.1 (s k.castSucc.castSucc)
      · by_cases hl : as (Fin.last t) = f.1 (s (Fin.last t).castSucc)
        · simp [hs0, hk, hl]
        · simp [hs0, hk, hl]
      · simp [hs0, hk]
    · simp [hs0]

theorem sum_hist (i t : ℕ) (s : Fin (t + 1) → ℕ) :
    ∑' as : Fin t → Act, BOR.histProb (dOf f).toPolicy i t s as =
      if s 0 = i then MarkovCost.pathProb (Sennott1989.AvgCost.inducedChain M f) s else 0 := by
  simp_rw [hist_collapse f i]
  rw [tsum_eq_single (fun k => f.1 (s k.castSucc))]
  · simp
  · intro as has
    have : ¬ ∀ k : Fin t, as k = f.1 (s k.castSucc) := fun h => has (funext h)
    simp [this]

theorem stepCost_apply (t : ℕ) (s : Fin (t + 1) → ℕ) (as : Fin t → Act) :
    BOR.stepCost (dOf f).toPolicy t s as =
      (M.C (s (Fin.last t)) (f.1 (s (Fin.last t))) : ℝ≥0∞) := by
  unfold BOR.stepCost
  simp only [dist_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ _ _]
  simp [f.2 (s (Fin.last t))]

theorem firstPassProb_eq (i : ℕ) (G : Set ℕ) (t : ℕ) :
    BOR.firstPassProb (dOf f).toPolicy i G t =
      MarkovCost.firstPassProb (Sennott1989.AvgCost.inducedChain M f) G i t := by
  classical
  unfold BOR.firstPassProb BOR.firstPassHit MarkovCost.firstPassProb MarkovCost.taboo
  by_cases ht : t = 0
  · simp [ht]
  simp only [ht, if_false]
  congr 1
  funext j
  by_cases hj : j ∈ G
  · rw [if_pos hj]
    congr 1
    funext s
    by_cases hc : (∀ k : Fin (t + 1), 0 < k.val → k.val < t → s k ∉ G) ∧ s (Fin.last t) = j
    · have hc' : (∀ k : Fin (t + 1), 1 ≤ k.val → k.val < t → s k ∉ G) ∧ s (Fin.last t) ∈ G ∧
          s (Fin.last t) = j := ⟨hc.1, hc.2 ▸ hj, hc.2⟩
      simp_rw [if_pos hc']
      rw [sum_hist f i t s]
      by_cases h1 : s 0 = i
      · rw [if_pos h1, if_pos ⟨h1, hc.2, hc.1⟩]
      · rw [if_neg h1, if_neg (fun h => h1 h.1)]
    · have hc' : ¬ ((∀ k : Fin (t + 1), 1 ≤ k.val → k.val < t → s k ∉ G) ∧ s (Fin.last t) ∈ G ∧
          s (Fin.last t) = j) := fun h => hc ⟨h.1, h.2.2⟩
      simp_rw [if_neg hc']
      rw [tsum_zero, if_neg (fun h => hc ⟨h.2.2, h.2.1⟩)]
  · rw [if_neg hj]
    apply ENNReal.tsum_eq_zero.2
    intro s
    apply ENNReal.tsum_eq_zero.2
    intro as
    rw [if_neg]
    rintro ⟨-, h2, h3⟩
    exact hj (h3 ▸ h2)

/-- The policy-level first passage cost to `0`. -/
noncomputable abbrev BOR_pc (i : ℕ) : ℝ≥0∞ :=
  BOR.passageCost (dOf f).toPolicy i {0}

theorem meanPassage_eq (i : ℕ) (G : Set ℕ) :
    BOR.meanPassage (dOf f).toPolicy i G =
      MarkovCost.meanPassage (Sennott1989.AvgCost.inducedChain M f) G i := by
  unfold BOR.meanPassage MarkovCost.meanPassage BOR.hitProb MarkovCost.hitProb
  simp only [firstPassProb_eq]

theorem passageCost_eq_visits (i : ℕ) (G : Set ℕ) :
    BOR.passageCost (dOf f).toPolicy i G =
      ∑' k, (M.C k (f.1 k) : ℝ≥0∞) *
        MarkovCost.visits (Sennott1989.AvgCost.inducedChain M f) G i k := by
  classical
  unfold BOR.passageCost MarkovCost.visits MarkovCost.avoidProb
  simp_rw [← ENNReal.tsum_mul_left]
  conv_rhs => rw [ENNReal.tsum_comm]
  congr 1
  funext t
  simp_rw [mul_ite, mul_zero]
  conv_rhs => rw [ENNReal.tsum_comm]
  congr 1
  funext s
  have hl : ∑' as : Fin t → Act,
      (if ∀ k : Fin (t + 1), 1 ≤ k.val → s k ∉ G then
        BOR.histProb (dOf f).toPolicy i t s as * BOR.stepCost (dOf f).toPolicy t s as else 0) =
      if ∀ k : Fin (t + 1), 1 ≤ k.val → s k ∉ G then
        (if s 0 = i then MarkovCost.pathProb (Sennott1989.AvgCost.inducedChain M f) s else 0) *
          (M.C (s (Fin.last t)) (f.1 (s (Fin.last t))) : ℝ≥0∞) else 0 := by
    by_cases h : ∀ k : Fin (t + 1), 1 ≤ k.val → s k ∉ G
    · rw [if_pos h]
      simp_rw [if_pos h, stepCost_apply f]
      rw [ENNReal.tsum_mul_right, sum_hist f i t s]
    · rw [if_neg h]
      simp_rw [if_neg h]
      exact tsum_zero
  rw [hl]
  rw [tsum_eq_single (s (Fin.last t))]
  · by_cases h1 : s 0 = i <;>
      by_cases h3 : ∀ k : Fin (t + 1), 0 < k.val → s k ∉ G <;>
      simp [h1, h3, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero, mul_comm] at *
  · intro k hk
    have : ¬ s (Fin.last t) = k := fun h => hk h.symm
    simp [this]

end Bridge

theorem ereal_key (a b : ℝ≥0∞) (hb : b ≠ ⊤) (m : ℝ)
    (h : (a : EReal) - (b : EReal) ≤ (m : EReal)) : a ≠ ⊤ ∧ a.toReal - b.toReal ≤ m := by
  lift b to ℝ≥0 using hb
  cases a with
  | top =>
    exfalso
    rw [EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real, EReal.top_sub_coe] at h
    exact absurd h (by simp)
  | coe p =>
    refine ⟨ENNReal.coe_ne_top, ?_⟩
    rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h
    simpa using h

end Sennott1989Prop5iAux

open Sennott1989Prop5iAux in
theorem solution {Act : Type} (M : SennottDP.Discounted.MDC ℕ Act)
    (f : SennottDP.Discounted.StationaryPolicy M)
    (hf : Sennott1989.AvgCost.GoodPolicy M f) :
    Sennott1989.AvgCost.Assumption1 M ∧ ∃ Mb : ℕ → ℝ, Sennott1989.AvgCost.Assumption3 M Mb := by
  classical
  obtain ⟨⟨hirr, hpr⟩, hcost⟩ := hf
  -- the induced chain is `0` standard
  have hR : SennottDP.MarkovCost.IsPosRecClass (Sennott1989.AvgCost.inducedChain M f) Set.univ :=
    ⟨⟨0, by ext j; simp [SennottDP.MarkovCost.commClass, hirr 0 j]⟩, fun j _ => hpr j⟩
  have hm : ∀ i, SennottDP.MarkovCost.meanPassage (Sennott1989.AvgCost.inducedChain M f) {0} i < ⊤ :=
    fun i => (SennottDP.MarkovCost.first_passage_identities _ {0} ⟨0, rfl⟩).2.2.2.2 Set.univ hR
      i trivial 0 trivial
  have hc : ∀ i, SennottDP.MarkovCost.passageCost (Sennott1989.AvgCost.inducedChain M f)
      (fun k => M.C k (f.1 k)) {0} i < ⊤ := by
    rcases hcost with h1 | h2 | h3
    · have hz := (SennottDP.MarkovCost.lyapunov_criteria_z_standard
        (Sennott1989.AvgCost.inducedChain M f) (fun k => M.C k (f.1 k))).2 hirr hpr
        (by
          unfold SennottDP.MarkovCost.classAvgCost
          exact (tsum_univ (fun j => SennottDP.MarkovCost.steadyState
            (Sennott1989.AvgCost.inducedChain M f) j * (M.C j (f.1 j) : ℝ≥0∞))).trans_lt h1) 0
      exact fun i => (hz i).2
    · exact h2
    · obtain ⟨N, r, hN, hdr⟩ := h3
      obtain ⟨⟨F, hF⟩, -, h00⟩ := SennottDP.MarkovCost.lyapunov_return_cost_finite
        (Sennott1989.AvgCost.inducedChain M f) (fun k => M.C k (f.1 k)) 0 hm r
        (Finset.range (N + 1)) (by simp)
        (fun i hi => hN i (by simp at hi; omega)) (fun i hi => hdr i (by simp at hi; omega))
      intro i
      by_cases hi : i = 0
      · subst hi; exact h00
      · exact lt_of_le_of_lt (hF i hi)
          (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top (hm i)⟩)
  -- the same quantities for the policy `f`
  have hcP : ∀ i, BOR_pc f i = SennottDP.MarkovCost.passageCost
      (Sennott1989.AvgCost.inducedChain M f) (fun k => M.C k (f.1 k)) {0} i := by
    intro i
    unfold BOR_pc
    rw [passageCost_eq_visits]
    exact ((SennottDP.MarkovCost.passage_cost_identities _ _ {0} ⟨0, rfl⟩).1 i (hm i)).symm
  have hZ : SennottDP.BOR.IsZStandard (dOf f).toPolicy 0 := fun i =>
    ⟨by rw [meanPassage_eq]; exact hm i, by rw [← BOR_pc, hcP]; exact hc i⟩
  obtain ⟨⟨B, hB⟩, -⟩ := SennottDP.BOR.sen12_of_standard M 0 ⟨dOf f, hZ⟩
  have hV0 : ∀ α : ℝ, 0 < α → α < 1 → SennottDP.BOR.valueFn M α 0 < ⊤ := by
    intro α h0 h1
    have hb := hB α h0 h1
    by_contra hV
    rw [not_lt, top_le_iff] at hV
    rw [hV, ENNReal.mul_top (by simp; linarith)] at hb
    exact absurd hb (by simp)
  have hRS : ∀ i, i ≠ 0 → SennottDP.BOR.InRStar (dOf f).toPolicy i {0} := by
    intro i _
    refine ⟨⟨?_, (hZ i).1⟩, (hZ i).2⟩
    have h := (hZ i).1
    unfold SennottDP.BOR.meanPassage at h
    split_ifs at h with hh
    · exact hh
    · exact absurd h (lt_irrefl _)
  obtain ⟨hMf0, hMf⟩ := (SennottDP.BOR.relValue_le_passageCost M 0).2 hV0
    (fun _ => (dOf f).toPolicy) hRS
  set Mf : ℕ → ℝ := fun i => if i = 0 then 0 else (SennottDP.BOR.passageCost (dOf f).toPolicy i {0}).toReal
    with hMfdef
  have hkey : ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ i,
      SennottDP.Discounted.valueFn M α i ≠ ⊤ ∧
        (SennottDP.Discounted.valueFn M α i).toReal - (SennottDP.Discounted.valueFn M α 0).toReal
          ≤ Mf i := by
    intro α h0 h1 i
    have h0' : (0 : ℝ) < α := by exact_mod_cast h0
    have h1' : (α : ℝ) < 1 := by exact_mod_cast h1
    rw [valueFn_eq, valueFn_eq]
    exact ereal_key _ _ (hV0 α h0' h1').ne _ (hMf α h0' h1' i)
  refine ⟨fun α h0 h1 i => lt_top_iff_ne_top.2 (hkey α h0 h1 i).1, Mf, hMf0, ?_, ?_⟩
  · intro α h0 h1 i
    exact (hkey α h0 h1 i).2
  · intro i
    refine ⟨f.1 i, f.2 i, ?_⟩
    have hid := (SennottDP.MarkovCost.passage_cost_identities (Sennott1989.AvgCost.inducedChain M f)
      (fun k => M.C k (f.1 k)) {0} ⟨0, rfl⟩).2.1 i (hm i)
    have heq : ∑' j, M.P i (f.1 i) j * ENNReal.ofReal (Mf j) =
        ∑' j : ↥({0}ᶜ : Set ℕ), (Sennott1989.AvgCost.inducedChain M f).P i j *
          SennottDP.MarkovCost.passageCost (Sennott1989.AvgCost.inducedChain M f)
            (fun k => M.C k (f.1 k)) {0} j := by
      rw [tsum_subtype ({0}ᶜ : Set ℕ) (fun j => (Sennott1989.AvgCost.inducedChain M f).P i j *
          SennottDP.MarkovCost.passageCost (Sennott1989.AvgCost.inducedChain M f)
            (fun k => M.C k (f.1 k)) {0} j)]
      congr 1
      funext j
      by_cases hj : j = 0
      · simp [hj, hMfdef]
      · have hjm : j ∈ ({0}ᶜ : Set ℕ) := hj
        rw [Set.indicator_of_mem hjm]
        simp only [hMfdef, hj, if_false]
        rw [← BOR_pc, hcP j, ENNReal.ofReal_toReal (hc j).ne]
        rfl
    rw [heq]
    exact lt_of_le_of_lt (le_add_self.trans_eq hid.symm) (hc i)
