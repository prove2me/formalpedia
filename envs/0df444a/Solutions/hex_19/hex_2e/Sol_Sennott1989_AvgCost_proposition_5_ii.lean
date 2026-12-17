-- Prove2me | solution 1 for Sennott1989.AvgCost.proposition_5_ii
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-02T08:43:06.174871+00:00
-- url     : https://prove2.me/submissions/b9f0c717-9020-4c22-82a0-969553113a8e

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

namespace Sennott1989Prop5iiAux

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


section Good

variable {M : Discounted.MDC ℕ Act} (f : Discounted.StationaryPolicy M)
  (hf : Sennott1989.AvgCost.GoodPolicy M f)
include hf

theorem chain_std :
    (∀ i, MarkovCost.meanPassage (Sennott1989.AvgCost.inducedChain M f) {0} i < ⊤) ∧
    (∀ i, MarkovCost.passageCost (Sennott1989.AvgCost.inducedChain M f)
      (fun k => M.C k (f.1 k)) {0} i < ⊤) := by
  obtain ⟨⟨hirr, hpr⟩, hcost⟩ := hf
  have hR : MarkovCost.IsPosRecClass (Sennott1989.AvgCost.inducedChain M f) Set.univ :=
    ⟨⟨0, by ext j; simp [MarkovCost.commClass, hirr 0 j]⟩, fun j _ => hpr j⟩
  have hm : ∀ i, MarkovCost.meanPassage (Sennott1989.AvgCost.inducedChain M f) {0} i < ⊤ :=
    fun i => (MarkovCost.first_passage_identities _ {0} ⟨0, rfl⟩).2.2.2.2 Set.univ hR
      i trivial 0 trivial
  refine ⟨hm, ?_⟩
  rcases hcost with h1 | h2 | h3
  · have hz := (MarkovCost.lyapunov_criteria_z_standard
      (Sennott1989.AvgCost.inducedChain M f) (fun k => M.C k (f.1 k))).2 hirr hpr
      (by
        unfold MarkovCost.classAvgCost
        exact (tsum_univ (fun j => MarkovCost.steadyState
          (Sennott1989.AvgCost.inducedChain M f) j * (M.C j (f.1 j) : ℝ≥0∞))).trans_lt h1) 0
    exact fun i => (hz i).2
  · exact h2
  · obtain ⟨N, r, hN, hdr⟩ := h3
    obtain ⟨⟨F, hF⟩, -, h00⟩ := MarkovCost.lyapunov_return_cost_finite
      (Sennott1989.AvgCost.inducedChain M f) (fun k => M.C k (f.1 k)) 0 hm r
      (Finset.range (N + 1)) (by simp)
      (fun i hi => hN i (by simp at hi; omega)) (fun i hi => hdr i (by simp at hi; omega))
    intro i
    by_cases hi : i = 0
    · subst hi; exact h00
    · exact lt_of_le_of_lt (hF i hi)
        (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.mul_lt_top ENNReal.coe_lt_top (hm i)⟩)

theorem pc_eq (i : ℕ) : BOR_pc f i = MarkovCost.passageCost
    (Sennott1989.AvgCost.inducedChain M f) (fun k => M.C k (f.1 k)) {0} i := by
  unfold BOR_pc
  rw [passageCost_eq_visits]
  exact ((MarkovCost.passage_cost_identities _ _ {0} ⟨0, rfl⟩).1 i ((chain_std f hf).1 i)).symm

theorem pol_std : BOR.IsZStandard (dOf f).toPolicy 0 := fun i =>
  ⟨by rw [meanPassage_eq]; exact (chain_std f hf).1 i,
   by rw [← BOR_pc, pc_eq f hf]; exact (chain_std f hf).2 i⟩

theorem V0_fin : ∀ α : ℝ, 0 < α → α < 1 → BOR.valueFn M α 0 < ⊤ := by
  obtain ⟨⟨B, hB⟩, -⟩ := BOR.sen12_of_standard M 0 ⟨dOf f, pol_std f hf⟩
  intro α h0 h1
  have hb := hB α h0 h1
  by_contra hV
  rw [not_lt, top_le_iff] at hV
  rw [hV, ENNReal.mul_top (by simp; linarith)] at hb
  exact absurd hb (by simp)

theorem inRStar (i : ℕ) : BOR.InRStar (dOf f).toPolicy i {0} := by
  have hZ := pol_std f hf
  refine ⟨⟨?_, (hZ i).1⟩, (hZ i).2⟩
  have h := (hZ i).1
  unfold BOR.meanPassage at h
  split_ifs at h with hh
  · exact hh
  · exact absurd h (lt_irrefl _)

/-- The one-step bound: `∑_{j ≠ 0} P_{ij}(f(i)) c_{j0}(f) < ∞`. -/
theorem step_fin (i : ℕ) :
    ∑' j : ↥({0}ᶜ : Set ℕ), M.P i (f.1 i) j * BOR_pc f j < ⊤ := by
  have hid := (MarkovCost.passage_cost_identities (Sennott1989.AvgCost.inducedChain M f)
    (fun k => M.C k (f.1 k)) {0} ⟨0, rfl⟩).2.1 i ((chain_std f hf).1 i)
  have heq : ∑' j : ↥({0}ᶜ : Set ℕ), M.P i (f.1 i) j * BOR_pc f j =
      ∑' j : ↥({0}ᶜ : Set ℕ), (Sennott1989.AvgCost.inducedChain M f).P i j *
        MarkovCost.passageCost (Sennott1989.AvgCost.inducedChain M f)
          (fun k => M.C k (f.1 k)) {0} j := by
    congr 1
    funext j
    rw [pc_eq f hf]
    rfl
  rw [heq]
  exact lt_of_le_of_lt (le_add_self.trans_eq hid.symm) ((chain_std f hf).2 i)

end Good

end Sennott1989Prop5iiAux

open Sennott1989Prop5iiAux in
theorem solution {Act : Type} (M : SennottDP.Discounted.MDC ℕ Act)
    (hfa : ∀ i : ℕ, ∀ a ∈ M.A i, ∃ f : SennottDP.Discounted.StationaryPolicy M,
      f.1 i = a ∧ Sennott1989.AvgCost.GoodPolicy M f) :
    Sennott1989.AvgCost.Assumption1 M ∧ ∃ Mb : ℕ → ℝ, Sennott1989.AvgCost.Assumption3Star M Mb := by
  classical
  choose F hFi hFg using hfa
  -- the countable family of good policies `f_{i,a}`
  let fam : {p : ℕ × Act // p.2 ∈ M.A p.1} → SennottDP.Discounted.StationaryPolicy M :=
    fun p => F p.1.1 p.1.2 p.2
  have hg : ∀ p, Sennott1989.AvgCost.GoodPolicy M (fam p) := fun p => hFg _ _ _
  obtain ⟨a0, ha0⟩ := M.A_nonempty 0
  let p0 : {p : ℕ × Act // p.2 ∈ M.A p.1} := ⟨(0, a0), ha0⟩
  have hpcfin : ∀ p j, BOR_pc (fam p) j ≠ ⊤ := fun p j => by
    rw [pc_eq _ (hg p)]; exact ((chain_std _ (hg p)).2 j).ne
  -- the common bound: the smallest first passage cost to `0` over the family
  set X : ℕ → ℝ≥0∞ := fun j => ⨅ p, BOR_pc (fam p) j with hXdef
  have hX : ∀ j, X j ≠ ⊤ := fun j => ne_top_of_le_ne_top (hpcfin p0 j) (iInf_le _ p0)
  set Mb : ℕ → ℝ := fun j => if j = 0 then 0 else (X j).toReal with hMb
  have hV0 := V0_fin (fam p0) (hg p0)
  have hkey : ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ j,
      SennottDP.Discounted.valueFn M α j ≠ ⊤ ∧
        (SennottDP.Discounted.valueFn M α j).toReal -
          (SennottDP.Discounted.valueFn M α 0).toReal ≤ Mb j := by
    intro α h0 h1 j
    have h0' : (0 : ℝ) < α := by exact_mod_cast h0
    have h1' : (α : ℝ) < 1 := by exact_mod_cast h1
    rw [valueFn_eq, valueFn_eq]
    by_cases hj : j = 0
    · subst hj
      exact ⟨(hV0 α h0' h1').ne, by simp [hMb]⟩
    · have hp : ∀ p, SennottDP.BOR.valueFn M α j ≠ ⊤ ∧
          (SennottDP.BOR.valueFn M α j).toReal - (SennottDP.BOR.valueFn M α 0).toReal ≤
            (BOR_pc (fam p) j).toReal := by
        intro p
        have h := (SennottDP.BOR.relValue_le_passageCost M 0).1 α h0' h1' (hV0 α h0' h1') j hj
          (dOf (fam p)).toPolicy (inRStar _ (hg p) j)
        rw [← EReal.coe_ennreal_toReal (hpcfin p j)] at h
        exact ereal_key _ _ (hV0 α h0' h1').ne _ h
      refine ⟨(hp p0).1, ?_⟩
      simp only [hMb, hj, if_false]
      have hle : ENNReal.ofReal ((SennottDP.BOR.valueFn M α j).toReal -
          (SennottDP.BOR.valueFn M α 0).toReal) ≤ X j := by
        refine le_iInf fun p => ?_
        rw [← ENNReal.ofReal_toReal (hpcfin p j)]
        exact ENNReal.ofReal_le_ofReal (hp p).2
      calc _ ≤ (ENNReal.ofReal ((SennottDP.BOR.valueFn M α j).toReal -
              (SennottDP.BOR.valueFn M α 0).toReal)).toReal := by
            rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
        _ ≤ (X j).toReal := ENNReal.toReal_mono (hX j) hle
  have hstar : ∀ i, ∀ a ∈ M.A i, ∑' j, M.P i a j * ENNReal.ofReal (Mb j) < ⊤ := by
    intro i a ha
    let p : {p : ℕ × Act // p.2 ∈ M.A p.1} := ⟨(i, a), ha⟩
    have hfi : (fam p).1 i = a := hFi i a ha
    have hs := step_fin (fam p) (hg p) i
    rw [hfi] at hs
    refine lt_of_le_of_lt ?_ hs
    rw [tsum_subtype ({0}ᶜ : Set ℕ) (fun j => M.P i a j * BOR_pc (fam p) j)]
    apply ENNReal.tsum_le_tsum
    intro j
    by_cases hj : j = 0
    · simp [hj, hMb]
    · rw [Set.indicator_of_mem (show j ∈ ({0}ᶜ : Set ℕ) from hj)]
      simp only [hMb, hj, if_false]
      rw [ENNReal.ofReal_toReal (hX j)]
      exact mul_le_mul_right (iInf_le _ p) _
  refine ⟨fun α h0 h1 i => lt_top_iff_ne_top.2 (hkey α h0 h1 i).1, Mb,
    ⟨fun i => ?_, fun α h0 h1 i => (hkey α h0 h1 i).2, fun i => ?_⟩, hstar⟩
  · simp only [hMb]
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  · obtain ⟨a, ha⟩ := M.A_nonempty i
    exact ⟨a, ha, hstar i a ha⟩
