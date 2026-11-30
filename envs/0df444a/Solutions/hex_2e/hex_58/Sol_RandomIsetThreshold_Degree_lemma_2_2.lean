-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:34:37.882671+00:00
-- url     : https://prove2.me/submissions/71bc9a5e-2c92-4f63-b96f-1a48a17dce1a

import Mathlib
import Definitions.hex_cc.hex_d7.Def_RandomIsetThreshold_Degree_Hypergraph
import Theorems.hex_09.hex_d9.Thm_RandomIsetThreshold_Degree_eq_75
import Theorems.hex_3b.hex_43.Thm_RandomIsetThreshold_Degree_claim_4_7
section
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
variable {n r : ℕ}
theorem graphLaw_allFalse (p : unitInterval) (E : Finset (Edge n r)) :
    (graphLaw n r p).real {G : Cube n r | ∀ e ∈ E, G e = false} = (1 - (p : ℝ)) ^ E.card := by
  classical
  have hset : {G : Cube n r | ∀ e ∈ E, G e = false} =
      Set.pi Set.univ (fun e => if e ∈ E then ({false} : Set Bool) else Set.univ) := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h e; split_ifs with he
      · simp [h e he]
      · trivial
    · intro h e he; have := h e; simp [he] at this; exact this
  rw [hset, graphLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have : ∀ e, (ProbabilityTheory.bernoulliMeasure true false p
      (if e ∈ E then ({false} : Set Bool) else Set.univ)).toReal =
      if e ∈ E then 1 - (p : ℝ) else 1 := by
    intro e; split_ifs with he
    · have := ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false)
        p (s := ({false} : Set Bool)) (measurableSet_singleton _) (by simp) (by simp)
      simpa [measureReal_def] using this
    · simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
def edgesIn (S : Finset (Fin n)) : Finset (Edge n r) := Finset.univ.filter (fun e => e.val ⊆ S)
theorem independent_iff (G : Cube n r) (S : Finset (Fin n)) :
    Independent G S ↔ ∀ e ∈ edgesIn (r := r) S, G e = false := by
  unfold Independent edgesIn
  constructor
  · intro h e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_contra hc
    exact h e (by simpa using hc) he
  · intro h e he hsub
    have := h e (by simp [hsub])
    simp [this] at he
theorem card_edgesIn (S : Finset (Fin n)) : (edgesIn (r := r) S).card = S.card.choose r := by
  classical
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_powersetCard.2 ⟨he, e.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 ht
    exact ⟨⟨t, h2⟩, by simp [edgesIn, h1], rfl⟩
theorem edgesIn_inter (S T : Finset (Fin n)) :
    edgesIn (r := r) S ∩ edgesIn T = edgesIn (S ∩ T) := by
  ext e; simp [edgesIn, Finset.subset_inter_iff]
theorem prob_indep (p : unitInterval) (S : Finset (Fin n)) :
    (graphLaw n r p).real {G : Cube n r | Independent G S} = (1 - (p : ℝ)) ^ (S.card.choose r) := by
  rw [← card_edgesIn, ← graphLaw_allFalse]
  congr 1; ext G; exact independent_iff G S
theorem prob_indep_pair (p : unitInterval) (S T : Finset (Fin n)) :
    (graphLaw n r p).real {G : Cube n r | Independent G S ∧ Independent G T} =
      (1 - (p : ℝ)) ^ (S.card.choose r + T.card.choose r - (S ∩ T).card.choose r) := by
  classical
  have : {G : Cube n r | Independent G S ∧ Independent G T} =
      {G : Cube n r | ∀ e ∈ edgesIn (r := r) S ∪ edgesIn T, G e = false} := by
    ext G; simp only [Set.mem_ofPred_eq, independent_iff, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ e (he | he); exacts [h1 e he, h2 e he]
    · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  rw [this, graphLaw_allFalse]
  congr 1
  have h := Finset.card_union_add_card_inter (edgesIn (r := r) S) (edgesIn T)
  rw [edgesIn_inter, card_edgesIn, card_edgesIn, card_edgesIn] at h
  omega
theorem indep_mono {G : Cube n r} {S T : Finset (Fin n)} (h : Independent G S) (hT : T ⊆ S) :
    Independent G T := fun e he hs => h e he (hs.trans hT)
theorem indep_empty (hr : 1 ≤ r) (G : Cube n r) : Independent G ∅ := by
  intro e _ hs
  have := Finset.subset_empty.1 hs
  have h2 := e.2; rw [this] at h2; simp at h2; omega
theorem alpha_spec (hr : 1 ≤ r) (G : Cube n r) :
    (∃ S, Independent G S ∧ S.card = independenceNumber G) ∧
      ∀ S, Independent G S → S.card ≤ independenceNumber G := by
  classical
  set s := (Finset.univ.filter (Independent G)).image Finset.card with hs
  have hne : s.Nonempty := ⟨0, Finset.mem_image.2 ⟨∅, by simp [indep_empty hr G], by simp⟩⟩
  have hα : independenceNumber G = s.max' hne := by
    unfold independenceNumber
    rw [← Finset.coe_max' hne]; rfl
  constructor
  · have := s.max'_mem hne
    obtain ⟨S, hS, hc⟩ := Finset.mem_image.1 this
    exact ⟨S, (Finset.mem_filter.1 hS).2, by rw [hα, hc]⟩
  · intro S hS
    rw [hα]
    exact s.le_max' _ (Finset.mem_image.2 ⟨S, by simp [hS], rfl⟩)
theorem le_alpha_iff (hr : 1 ≤ r) (G : Cube n r) (k : ℕ) :
    k ≤ independenceNumber G ↔ ∃ S : Finset (Fin n), S.card = k ∧ Independent G S := by
  constructor
  · intro hk
    obtain ⟨S, hS, hc⟩ := (alpha_spec hr G).1
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := k) (by omega)
    exact ⟨T, hTc, indep_mono hS hT⟩
  · rintro ⟨S, hc, hS⟩
    exact hc ▸ (alpha_spec hr G).2 S hS
end L22
end RandomIsetThreshold.Degree
end
section
open scoped BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
theorem descFact_mul_le (n k : ℕ) (hkn : k ≤ n) (u : ℕ) :
    k.descFactorial u * n ^ u ≤ n.descFactorial u * k ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (k - u) * n ≤ (n - u) * k := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm k n]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left u hkn) _
    calc (k - u) * k.descFactorial u * (n ^ u * n)
        = (k.descFactorial u * n ^ u) * ((k - u) * n) := by ring
      _ ≤ (n.descFactorial u * k ^ u) * ((n - u) * k) := Nat.mul_le_mul ih h1
      _ = (n - u) * n.descFactorial u * (k ^ u * k) := by ring
theorem choose_mul_pow_le (n k : ℕ) (hkn : k ≤ n) (u : ℕ) :
    k.choose u * n ^ u ≤ n.choose u * k ^ u := by
  have h := descFact_mul_le n k hkn u
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hf := Nat.factorial_pos u
  nlinarith [h]
theorem choose_sub_le (n k u : ℕ) (hu : u ≤ k) (hkn : k ≤ n) (hn : 0 < n) :
    ((n - u).choose (k - u) : ℝ) ≤ (n.choose k : ℝ) * ((k : ℝ) / n) ^ u := by
  have h1 := Nat.choose_mul (n := n) (k := k) (s := u) hu
  have h2 := choose_mul_pow_le n k hkn u
  have hnu : 0 < n.choose u := Nat.choose_pos (hu.trans hkn)
  have h1r : (n.choose k : ℝ) * (k.choose u) = (n.choose u) * ((n - u).choose (k - u)) := by
    exact_mod_cast h1
  have h2r : (k.choose u : ℝ) * (n : ℝ) ^ u ≤ (n.choose u) * (k : ℝ) ^ u := by exact_mod_cast h2
  have hnpos : (0 : ℝ) < (n : ℝ) ^ u := by positivity
  have hnu' : (0 : ℝ) < n.choose u := by exact_mod_cast hnu
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hnpos]
  have : ((n - u).choose (k - u) : ℝ) * n ^ u * (n.choose u) ≤ (n.choose k) * k ^ u * (n.choose u) := by
    calc ((n - u).choose (k - u) : ℝ) * n ^ u * (n.choose u)
        = (n.choose k : ℝ) * ((k.choose u) * n ^ u) := by linear_combination (-(n:ℝ)^u) * h1r
      _ ≤ (n.choose k) * ((n.choose u) * k ^ u) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hnu'
theorem card_superset (n k : ℕ) (U : Finset (Fin n)) (hu : U.card ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun T => U ⊆ T)).card =
      (n - U.card).choose (k - U.card) := by
  classical
  have hc : (Finset.univ \ U).card = n - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun T _ => T \ U) (fun V _ => V ∪ U) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hT.2, hT.1.2]
  · intro V hV
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hV ⊢
    have hd : Disjoint V U := by
      rw [Finset.disjoint_left]; intro a ha haU
      have := hV.1 ha; simp [haU] at this
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hd, hV.2]; omega
  · intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.sdiff_union_of_subset hT.2
  · intro V hV
    simp only [Finset.mem_powersetCard] at hV
    have hd : Disjoint V U := by
      rw [Finset.disjoint_left]; intro a ha haU
      have := hV.1 ha; simp [haU] at this
    exact Finset.union_sdiff_cancel_right hd
theorem overlap_sum_le (n k : ℕ) (hkn : k ≤ n) (hn : 0 < n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : ℝ) (hc : 1 ≤ c) :
    ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), c ^ (S ∩ T).card ≤
      (n.choose k : ℝ) * (1 + (c - 1) * k / n) ^ k := by
  classical
  have hexp : ∀ A : Finset (Fin n), c ^ A.card = ∑ U ∈ A.powerset, (c - 1) ^ U.card := by
    intro A
    have := Finset.sum_pow_mul_eq_add_pow (c - 1) (1 : ℝ) A
    simp only [one_pow, mul_one, sub_add_cancel] at this
    exact this.symm
  simp_rw [hexp]
  have hswap : ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      ∑ U ∈ (S ∩ T).powerset, (c - 1) ^ U.card =
      ∑ U ∈ S.powerset, (c - 1) ^ U.card *
        (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun T => U ⊆ T)).card : ℝ) := by
    have : ∀ T : Finset (Fin n), ∑ U ∈ (S ∩ T).powerset, (c - 1) ^ U.card =
        ∑ U ∈ S.powerset, if U ⊆ T then (c - 1) ^ U.card else 0 := by
      intro T
      rw [← Finset.sum_filter]
      congr 1; ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hc0 : 0 ≤ c - 1 := by linarith
  calc ∑ U ∈ S.powerset, (c - 1) ^ U.card *
        (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun T => U ⊆ T)).card : ℝ)
      ≤ ∑ U ∈ S.powerset, (c - 1) ^ U.card * ((n.choose k : ℝ) * ((k : ℝ) / n) ^ U.card) := by
        refine Finset.sum_le_sum (fun U hU => ?_)
        have hUk : U.card ≤ k := hS ▸ Finset.card_le_card (Finset.mem_powerset.1 hU)
        gcongr
        rw [card_superset n k U hUk]
        exact choose_sub_le n k U.card hUk hkn hn
    _ = (n.choose k : ℝ) * ∑ U ∈ S.powerset, ((c - 1) * k / n) ^ U.card * 1 ^ (S.card - U.card) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun U _ => ?_)
        rw [one_pow, mul_one, mul_div_assoc, mul_pow]; ring
    _ = (n.choose k : ℝ) * (1 + (c - 1) * k / n) ^ k := by
        rw [Finset.sum_pow_mul_eq_add_pow, hS, add_comm]
end L22
end RandomIsetThreshold.Degree
end
section
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
variable {n r : ℕ}
noncomputable def wt (p : unitInterval) (G : Cube n r) : ℝ := (graphLaw n r p).real {G}
theorem wt_nonneg (p : unitInterval) (G : Cube n r) : 0 ≤ wt p G := measureReal_nonneg
theorem ex_ind (p : unitInterval) (P : Cube n r → Prop) [DecidablePred P] :
    ∑ G, wt p G * (if P G then 1 else 0) = (graphLaw n r p).real {G | P G} := by
  classical
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold wt
  rw [sum_measureReal_singleton]
  congr 1; ext G; simp
theorem first_moment (hr : 1 ≤ r) (p : unitInterval) (k : ℕ) :
    (graphLaw n r p).real {G : Cube n r | k ≤ independenceNumber G} ≤
      (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose r) := by
  classical
  have hset : {G : Cube n r | k ≤ independenceNumber G} =
      ⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), {G | Independent G S} := by
    ext G
    simp only [Set.mem_ofPred_eq, le_alpha_iff hr, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, exists_prop]
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl (fun S hS => by
    rw [prob_indep, (Finset.mem_powersetCard.1 hS).2]), Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem pz (p : unitInterval) (X : Cube n r → ℝ) (hX : ∀ G, 0 ≤ X G) :
    (∑ G, wt p G * X G) ^ 2 ≤
      (graphLaw n r p).real {G | 0 < X G} * ∑ G, wt p G * X G ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun G => Real.sqrt (wt p G) * (if 0 < X G then 1 else 0)) (fun G => Real.sqrt (wt p G) * X G)
  have e1 : ∀ G, Real.sqrt (wt p G) * (if 0 < X G then 1 else 0) * (Real.sqrt (wt p G) * X G)
      = wt p G * X G := by
    intro G
    have hs := Real.mul_self_sqrt (wt_nonneg p G)
    split_ifs with h0
    · rw [mul_one, ← mul_assoc, hs]
    · have : X G = 0 := le_antisymm (not_lt.1 h0) (hX G)
      simp [this]
  have e2 : ∀ G, (Real.sqrt (wt p G) * (if 0 < X G then 1 else 0)) ^ 2 =
      wt p G * (if 0 < X G then 1 else 0) := by
    intro G; rw [mul_pow, Real.sq_sqrt (wt_nonneg p G)]; split_ifs <;> simp
  have e3 : ∀ G, (Real.sqrt (wt p G) * X G) ^ 2 = wt p G * X G ^ 2 := by
    intro G; rw [mul_pow, Real.sq_sqrt (wt_nonneg p G)]
  simp_rw [e1, e2, e3] at h
  rw [ex_ind] at h
  exact h
noncomputable def countIndep (k : ℕ) (G : Cube n r) : ℝ := by
  classical
  exact ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    if Independent G S then (1 : ℝ) else 0
theorem countIndep_nonneg (k : ℕ) (G : Cube n r) : 0 ≤ countIndep k G := by
  unfold countIndep; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
theorem countIndep_pos_iff (hr : 1 ≤ r) (k : ℕ) (G : Cube n r) :
    0 < countIndep k G ↔ k ≤ independenceNumber G := by
  classical
  rw [le_alpha_iff hr]
  unfold countIndep
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (if Independent G S then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun S hS => by
        rw [if_neg (hc S (Finset.mem_powersetCard.1 hS).2)])
    linarith
  · rintro ⟨S, hc, hS⟩
    have hmem : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hc⟩
    have := Finset.single_le_sum (f := fun S => if Independent G S then (1 : ℝ) else 0)
      (fun T _ => by split_ifs <;> norm_num) hmem
    simp only [if_pos hS] at this
    linarith
theorem mean_count (p : unitInterval) (k : ℕ) :
    ∑ G, wt p G * countIndep (n := n) (r := r) k G =
      (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose r) := by
  classical
  unfold countIndep
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun S hS => by
    rw [ex_ind, prob_indep, (Finset.mem_powersetCard.1 hS).2]), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem second_count (p : unitInterval) (k : ℕ) :
    ∑ G, wt p G * countIndep (n := n) (r := r) k G ^ 2 =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (1 - (p : ℝ)) ^ (S.card.choose r + T.card.choose r - (S ∩ T).card.choose r) := by
  classical
  unfold countIndep
  have : ∀ G : Cube n r, (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      if Independent G S then (1 : ℝ) else 0) ^ 2 =
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          if Independent G S ∧ Independent G T then (1 : ℝ) else 0 := by
    intro G
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun T _ => ?_))
    by_cases h1 : Independent G S <;> by_cases h2 : Independent G T <;> simp [h1, h2]
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [ex_ind, prob_indep_pair]
theorem second_moment_le (p : unitInterval) (hp : (p : ℝ) < 1) (k : ℕ) (hkn : k ≤ n) (hn : 0 < n)
    (c : ℝ) (hc1 : 1 ≤ c) (hc : ∀ i ≤ k, (1 - (p : ℝ))⁻¹ ^ (i.choose r) ≤ c ^ i) :
    ∑ G, wt p G * countIndep (n := n) (r := r) k G ^ 2 ≤
      ((n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose r)) ^ 2 * (1 + (c - 1) * k / n) ^ k := by
  classical
  rw [second_count]
  set q : ℝ := 1 - (p : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  set P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hterm : ∀ S ∈ P, ∀ T ∈ P, q ^ (S.card.choose r + T.card.choose r - (S ∩ T).card.choose r)
      ≤ q ^ (2 * k.choose r) * c ^ (S ∩ T).card := by
    intro S hS T hT
    have hSc := (Finset.mem_powersetCard.1 hS).2
    have hTc := (Finset.mem_powersetCard.1 hT).2
    have hi : (S ∩ T).card ≤ k := hSc ▸ Finset.card_le_card Finset.inter_subset_left
    have hj : (S ∩ T).card.choose r ≤ k.choose r := Nat.choose_le_choose r hi
    rw [hSc, hTc]
    have : q ^ (k.choose r + k.choose r - (S ∩ T).card.choose r) =
        q ^ (2 * k.choose r) * q⁻¹ ^ ((S ∩ T).card.choose r) := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
      congr 1; omega
    rw [this]
    gcongr
    exact hc _ hi
  calc ∑ S ∈ P, ∑ T ∈ P, q ^ (S.card.choose r + T.card.choose r - (S ∩ T).card.choose r)
      ≤ ∑ S ∈ P, ∑ T ∈ P, q ^ (2 * k.choose r) * c ^ (S ∩ T).card :=
        Finset.sum_le_sum (fun S hS => Finset.sum_le_sum (fun T hT => hterm S hS T hT))
    _ ≤ ∑ S ∈ P, q ^ (2 * k.choose r) * ((n.choose k : ℝ) * (1 + (c - 1) * k / n) ^ k) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        rw [← Finset.mul_sum]
        gcongr
        exact overlap_sum_le n k hkn hn S (Finset.mem_powersetCard.1 hS).2 c hc1
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
theorem second_moment_lower (hr : 1 ≤ r) (p : unitInterval) (hp : (p : ℝ) < 1) (k : ℕ)
    (hkn : k ≤ n) (hn : 0 < n)
    (c : ℝ) (hc1 : 1 ≤ c) (hc : ∀ i ≤ k, (1 - (p : ℝ))⁻¹ ^ (i.choose r) ≤ c ^ i) :
    Real.exp (-((k : ℝ) ^ 2 * c / n)) ≤
      (graphLaw n r p).real {G : Cube n r | k ≤ independenceNumber G} := by
  classical
  have hPZ := pz p (countIndep (n := n) (r := r) k) (countIndep_nonneg k)
  rw [mean_count] at hPZ
  have hset : {G : Cube n r | 0 < countIndep k G} = {G | k ≤ independenceNumber G} := by
    ext G; simp [countIndep_pos_iff hr]
  rw [hset] at hPZ
  have h2 := second_moment_le p hp k hkn hn c hc1 hc
  set m : ℝ := (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k.choose r)
  set A : ℝ := (1 + (c - 1) * k / n) ^ k
  set P := (graphLaw n r p).real {G : Cube n r | k ≤ independenceNumber G}
  have hm : 0 < m := by
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
    have : (0 : ℝ) < 1 - (p : ℝ) := by linarith
    positivity
  have hP0 : 0 ≤ P := measureReal_nonneg
  have hA : 0 < A := by
    have : (0 : ℝ) ≤ (c - 1) * k / n := by
      have : (0:ℝ) ≤ c - 1 := by linarith
      positivity
    positivity
  have key : 1 ≤ P * A := by
    have h3 : m ^ 2 ≤ P * (m ^ 2 * A) := hPZ.trans (mul_le_mul_of_nonneg_left h2 hP0)
    have hm2 : 0 < m ^ 2 := by positivity
    nlinarith
  have hAexp : A ≤ Real.exp ((k : ℝ) ^ 2 * c / n) := by
    have hx : 0 ≤ (c - 1) * k / n := by
      have : (0:ℝ) ≤ c - 1 := by linarith
      positivity
    calc A ≤ (Real.exp ((c - 1) * k / n)) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp ((c - 1) * k / n)]
      _ = Real.exp (k * ((c - 1) * k / n)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((k : ℝ) ^ 2 * c / n) := by
          apply Real.exp_le_exp.2
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [show (k:ℝ) * ((c - 1) * k / n) = ((k:ℝ)^2 * c - (k:ℝ)^2) / n by ring]
          gcongr
          nlinarith [sq_nonneg (k:ℝ)]
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) ≤ P * A := key
    _ ≤ P * Real.exp ((k : ℝ) ^ 2 * c / n) := mul_le_mul_of_nonneg_left hAexp hP0
end L22
end RandomIsetThreshold.Degree
end
section
open scoped BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
theorem descFact_lower (a r : ℕ) (hr : 1 ≤ r) (har : r ≤ a) :
    a * (a + 1 - r) ^ (r - 1) ≤ a.choose r * r.factorial := by
  rw [mul_comm (a.choose r), ← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.succ_descFactorial_succ]
  have := Nat.pow_sub_le_descFactorial j s
  simp only [Nat.add_sub_cancel]
  have e : j + 1 + 1 - (s + 1) = j + 1 - s := by omega
  rw [e]
  exact Nat.mul_le_mul_left _ this
theorem descFact_upper (i k r : ℕ) (hr : 1 ≤ r) (hik : i ≤ k) :
    i.choose r * r.factorial ≤ i * (k - 1) ^ (r - 1) := by
  rw [mul_comm (i.choose r), ← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rcases i with _ | j
  · simp
  · rw [Nat.succ_descFactorial_succ]
    simp only [Nat.add_sub_cancel]
    refine Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow j s).trans ?_)
    exact Nat.pow_le_pow_left (by omega) _
theorem rpow_inv_pow (r : ℕ) (hr : 2 ≤ r) (X : ℝ) (hX : 0 ≤ X) :
    (X ^ (1 / ((r : ℝ) - 1))) ^ (r - 1) = X := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  have : (1 / ((r : ℝ) - 1)) * (((r - 1 : ℕ)) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    field_simp
  rw [this, Real.rpow_one]
theorem rpow_inv_nonneg (r : ℕ) (X : ℝ) (hX : 0 ≤ X) : 0 ≤ X ^ (1 / ((r : ℝ) - 1)) :=
  Real.rpow_nonneg hX _
theorem le_of_pow_le (r : ℕ) (hr : 2 ≤ r) {a b : ℝ} (hb : 0 ≤ b) (h : a ^ (r - 1) ≤ b ^ (r - 1)) :
    a ≤ b := by
  by_contra hc
  push Not at hc
  have := pow_lt_pow_left₀ hc hb (by omega : r - 1 ≠ 0)
  linarith
theorem choose_le_nq (n a : ℕ) (q : ℝ) (hq : 0 < q) (ha : Real.exp 1 / q ≤ a) :
    (n.choose a : ℝ) ≤ ((n : ℝ) * q) ^ a := by
  have h1 : (n.choose a : ℝ) ≤ (n : ℝ) ^ a / a.factorial := Nat.choose_le_pow_div a n
  have hapos : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) ha
  have h2 := Real.pow_div_factorial_le_exp (x := (a : ℝ)) hapos.le a
  have hf : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have h3 : (1 : ℝ) / a.factorial ≤ Real.exp a / (a : ℝ) ^ a := by
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2; linarith
  have h4 : Real.exp (a : ℝ) / (a : ℝ) ^ a ≤ q ^ a := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    have : Real.exp (a : ℝ) = Real.exp 1 ^ a := by rw [← Real.exp_nat_mul, mul_one]
    rw [this]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hq] at ha; linarith
  calc (n.choose a : ℝ) ≤ (n : ℝ) ^ a * (1 / a.factorial) := by rw [mul_one_div]; exact h1
    _ ≤ (n : ℝ) ^ a * q ^ a := by
        apply mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = ((n : ℝ) * q) ^ a := (mul_pow _ _ _).symm
end L22
end RandomIsetThreshold.Degree
end
section
open scoped BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
theorem upper_scalar (r n a : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (η B y q ρL : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hB : 0 < B) (hy : 1 ≤ y) (hq0 : 0 < q) (hq1 : q ≤ 1) (hyq : y = Real.log (n * q))
    (hkey : B * ρL ^ (r - 1) = (r.factorial : ℝ) * y)
    (ha : (1 + η) * ρL ≤ a) (hρL : (r : ℝ) ≤ η / 2 * ρL) (haq : Real.exp 1 / q ≤ a) :
    (n.choose a : ℝ) * Real.exp (-(B * a.choose r)) ≤ Real.exp (-(η / 2) * Real.log n) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hρL0 : 0 ≤ ρL := by nlinarith
  have hρLr : (r : ℝ) ≤ ρL := by nlinarith
  have har : (r : ℝ) ≤ a := by nlinarith
  have har' : r ≤ a := by exact_mod_cast har
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hd := descFact_lower a r (by omega) har'
  have hdR : (a : ℝ) * ((a : ℝ) + 1 - r) ^ (r - 1) ≤ (a.choose r : ℝ) * r.factorial := by
    have : ((a + 1 - r : ℕ) : ℝ) = (a : ℝ) + 1 - r := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hd
  have h1 : (1 + η / 2) * ρL ≤ (a : ℝ) + 1 - r := by nlinarith
  have h2 : (1 + η / 2) * ρL ^ (r - 1) ≤ ((a : ℝ) + 1 - r) ^ (r - 1) := by
    calc (1 + η / 2) * ρL ^ (r - 1) ≤ (1 + η / 2) ^ (r - 1) * ρL ^ (r - 1) := by
          gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = ((1 + η / 2) * ρL) ^ (r - 1) := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 _
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hBC : (a : ℝ) * (1 + η / 2) * y ≤ B * a.choose r := by
    have : (a : ℝ) * (1 + η / 2) * ((r.factorial : ℝ) * y) ≤ (B * a.choose r) * r.factorial := by
      rw [← hkey]
      calc (a : ℝ) * (1 + η / 2) * (B * ρL ^ (r - 1)) = B * (a * ((1 + η / 2) * ρL ^ (r - 1))) := by ring
        _ ≤ B * (a * ((a : ℝ) + 1 - r) ^ (r - 1)) := by gcongr
        _ ≤ B * ((a.choose r : ℝ) * r.factorial) := by gcongr
        _ = _ := by ring
    nlinarith
  have hC := choose_le_nq n a q hq0 haq
  have hnq : (0 : ℝ) < n * q := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hexp : ((n : ℝ) * q) ^ a = Real.exp (a * y) := by
    rw [hyq, ← Real.exp_log hnq, ← Real.exp_nat_mul, Real.log_exp]
  have hay : Real.log n ≤ a * y := by
    have hlogq : Real.log (n * q) = Real.log n + Real.log q := by
      rw [Real.log_mul (by positivity) hq0.ne']
    have hlq : -Real.log q ≤ 1 / q - 1 := by
      have := Real.log_le_sub_one_of_pos (x := 1 / q) (by positivity)
      rw [Real.log_div (by norm_num) hq0.ne', Real.log_one] at this; linarith
    have hq' : 1 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
    have ha1 : 1 / q ≤ a := by
      refine le_trans ?_ haq
      rw [div_le_div_iff_of_pos_right hq0]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have : y / q ≤ a * y := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right ha1 (by linarith)
    have : y * (1 / q - 1) ≥ 1 / q - 1 := by nlinarith
    have hyd : y / q = y + y * (1 / q - 1) := by field_simp; ring
    have hy' : y = Real.log n + Real.log q := by rw [hyq, hlogq]
    linarith
  calc (n.choose a : ℝ) * Real.exp (-(B * a.choose r))
      ≤ Real.exp (a * y) * Real.exp (-((a : ℝ) * (1 + η / 2) * y)) := by
        refine mul_le_mul (hexp ▸ hC) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (Real.exp_pos _).le
    _ = Real.exp (-(η / 2) * (a * y)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(η / 2) * Real.log n) := by
        apply Real.exp_le_exp.2
        have : 0 ≤ η / 2 := by linarith
        nlinarith
theorem lower_c (r k : ℕ) (hr : 2 ≤ r) (η B y ρL : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hB : 0 ≤ B)
    (hρL : 0 ≤ ρL) (hkey : B * ρL ^ (r - 1) = (r.factorial : ℝ) * y)
    (hk : (k : ℝ) - 1 ≤ (1 - η / 2) * ρL) :
    1 ≤ Real.exp (B * ((k - 1 : ℕ) : ℝ) ^ (r - 1) / r.factorial) ∧
    (∀ i ≤ k, Real.exp B ^ (i.choose r) ≤
        Real.exp (B * ((k - 1 : ℕ) : ℝ) ^ (r - 1) / r.factorial) ^ i) ∧
    Real.exp (B * ((k - 1 : ℕ) : ℝ) ^ (r - 1) / r.factorial) ≤ Real.exp ((1 - η / 2) * y) := by
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.one_le_exp_iff]; positivity
  · intro i hi
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have h := descFact_upper i k r (by omega) hi
    have hR : (i.choose r : ℝ) * r.factorial ≤ i * ((k - 1 : ℕ) : ℝ) ^ (r - 1) := by exact_mod_cast h
    rw [mul_div_assoc', le_div_iff₀ hfact]
    nlinarith
  · apply Real.exp_le_exp.2
    rw [div_le_iff₀ hfact]
    have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (1 - η / 2) * ρL := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp; nlinarith
      · rw [Nat.cast_sub h0]; push_cast; linarith
    have hp1 : ((k - 1 : ℕ) : ℝ) ^ (r - 1) ≤ (1 - η / 2) * ρL ^ (r - 1) := by
      calc ((k - 1 : ℕ) : ℝ) ^ (r - 1) ≤ ((1 - η / 2) * ρL) ^ (r - 1) :=
            pow_le_pow_left₀ (by positivity) hk1 _
        _ = (1 - η / 2) ^ (r - 1) * ρL ^ (r - 1) := mul_pow _ _ _
        _ ≤ (1 - η / 2) * ρL ^ (r - 1) := by
            gcongr; exact pow_le_of_le_one (by linarith) (by linarith) (by omega)
    calc B * ((k - 1 : ℕ) : ℝ) ^ (r - 1) ≤ B * ((1 - η / 2) * ρL ^ (r - 1)) := by gcongr
      _ = (1 - η / 2) * (B * ρL ^ (r - 1)) := by ring
      _ = (1 - η / 2) * y * r.factorial := by rw [hkey]; ring
end L22
end RandomIsetThreshold.Degree
end
section
open scoped BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
theorem y_small (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (hη : 0 < η) (y : ℝ)
    (hy : (4 / η) * Real.log ((r.factorial : ℝ) * (4 / η) * (256 / η ^ 2) ^ (r - 1)) ≤ y) :
    (r.factorial : ℝ) * y * Real.exp (-(η / 2) * y) ≤ (η ^ 2 / 256) ^ (r - 1) := by
  set Θ : ℝ := (r.factorial : ℝ) * (4 / η) * (256 / η ^ 2) ^ (r - 1) with hΘ
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hΘ0 : 0 < Θ := by positivity
  have h1 : y * Real.exp (-(η / 2) * y) ≤ (4 / η) * Real.exp (-(η / 4) * y) := by
    have := Real.add_one_le_exp (η / 4 * y)
    have hy' : y ≤ (4 / η) * Real.exp (η / 4 * y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]; nlinarith [Real.exp_pos (η / 4 * y)]
    calc y * Real.exp (-(η / 2) * y) ≤ (4 / η) * Real.exp (η / 4 * y) * Real.exp (-(η / 2) * y) :=
          mul_le_mul_of_nonneg_right hy' (Real.exp_pos _).le
      _ = (4 / η) * Real.exp (-(η / 4) * y) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : Real.exp (-(η / 4) * y) ≤ Θ⁻¹ := by
    rw [← Real.exp_log hΘ0, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have : Real.log Θ ≤ η / 4 * y := by
      have := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ η / 4)
      rw [← mul_assoc, show η / 4 * (4 / η) = 1 by field_simp, one_mul] at this; exact this
    linarith
  calc (r.factorial : ℝ) * y * Real.exp (-(η / 2) * y)
      = (r.factorial : ℝ) * (y * Real.exp (-(η / 2) * y)) := by ring
    _ ≤ (r.factorial : ℝ) * ((4 / η) * Θ⁻¹) := by
        exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hfact.le
    _ = (η ^ 2 / 256) ^ (r - 1) := by
        rw [hΘ]; field_simp; rw [div_pow, div_pow, div_mul_div_comm, mul_comm (256 ^ (r - 1) : ℝ),
          div_self (by positivity)]
theorem regime_facts (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hy0 : 0 ≤ Real.log ((n : ℝ) * (p : ℝ) ^ (1 / ((r : ℝ) - 1)))) :
    let q := (p : ℝ) ^ (1 / ((r : ℝ) - 1))
    let y := Real.log ((n : ℝ) * q)
    let B := -Real.log (1 - (p : ℝ))
    0 < q ∧ q ≤ 1 ∧ (p : ℝ) ≤ q ∧ ((n : ℝ) * q) ^ (r - 1) = (n : ℝ) ^ (r - 1) * p ∧
    (p : ℝ) ≤ B ∧ 0 < B ∧ Real.exp (-B) = 1 - (p : ℝ) ∧
    0 ≤ scale n r p ∧ scale n r p ^ (r - 1) = ((r - 1).factorial : ℝ) * y / B ∧
    1 ≤ rootFactor r ∧ B * (rootFactor r * scale n r p) ^ (r - 1) = (r.factorial : ℝ) * y := by
  intro q y B
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one hp0.le hp1.le (by
    have : (0:ℝ) < (r:ℝ) - 1 := by linarith
    positivity)
  have hqr : q ^ (r - 1) = p := rpow_inv_pow r hr _ hp0.le
  have hpq : (p : ℝ) ≤ q := by
    rw [← hqr]; exact pow_le_of_le_one hq0.le hq1 (by omega)
  have hnq : ((n : ℝ) * q) ^ (r - 1) = (n : ℝ) ^ (r - 1) * p := by rw [mul_pow, hqr]
  have hlog1 : Real.log (1 - (p : ℝ)) ≤ -(p : ℝ) := by
    have := Real.log_le_sub_one_of_pos (x := 1 - (p : ℝ)) (by linarith); linarith
  have hB : (p : ℝ) ≤ B := by simp only [B]; linarith
  have hB0 : 0 < B := lt_of_lt_of_le hp0 hB
  have hexpB : Real.exp (-B) = 1 - (p : ℝ) := by
    simp only [B, neg_neg]; exact Real.exp_log (by linarith)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam : Real.log ((n : ℝ) ^ (r - 1) * p) = ((r - 1 : ℕ) : ℝ) * y := by
    rw [← hnq, Real.log_pow]
  have hfac : ((r - 1).factorial : ℝ) = ((r - 1 : ℕ) : ℝ) * (r - 2).factorial := by
    have := Nat.mul_factorial_pred (n := r - 1) (by omega)
    rw [show r - 1 - 1 = r - 2 by omega] at this
    exact_mod_cast this.symm
  have hbase : ((r - 2).factorial : ℝ) * Real.log ((n : ℝ) ^ (r - 1) * p) / (-Real.log (1 - (p : ℝ)))
      = ((r - 1).factorial : ℝ) * y / B := by
    rw [hlam, hfac]; ring
  have hbase0 : 0 ≤ ((r - 1).factorial : ℝ) * y / B := by positivity
  have hscale : scale n r p = (((r - 1).factorial : ℝ) * y / B) ^ (1 / ((r : ℝ) - 1)) := by
    unfold scale; rw [hbase]; rfl
  have hL0 : 0 ≤ scale n r p := by rw [hscale]; exact Real.rpow_nonneg hbase0 _
  have hLp : scale n r p ^ (r - 1) = ((r - 1).factorial : ℝ) * y / B := by
    rw [hscale]; exact rpow_inv_pow r hr _ hbase0
  have hρ : rootFactor r ^ (r - 1) = r := by
    unfold rootFactor; exact rpow_inv_pow r hr _ (by positivity)
  have hρ1 : 1 ≤ rootFactor r := by
    unfold rootFactor; exact Real.one_le_rpow (by linarith) (by
      have : (0:ℝ) < (r:ℝ) - 1 := by linarith
      positivity)
  refine ⟨hq0, hq1, hpq, hnq, hB, hB0, hexpB, hL0, hLp, hρ1, ?_⟩
  rw [mul_pow, hρ, hLp]
  have hrf : (r.factorial : ℝ) = r * (r - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred (n := r) (by omega)).symm
  rw [hrf]; field_simp
end L22
end RandomIsetThreshold.Degree
end
section
open scoped BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
noncomputable def Cst2 (r : ℕ) (η : ℝ) : ℝ :=
  16 * rootFactor r * ((r - 1).factorial : ℝ) / η + rootFactor r + 1
noncomputable def g1 (η : ℝ) (n : ℕ) : ℝ := Real.exp (-(η / 2) * Real.log n)
noncomputable def g2 (r : ℕ) (η : ℝ) (n : ℕ) : ℝ := Cst2 r η ^ 2 * Real.exp (-(η / 4) * Real.log n)
noncomputable def g3 (r : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(η ^ 2 / 64) * (Real.log n / 2) ^ (1 / ((r : ℝ) - 1)))
noncomputable def Ythr (r : ℕ) (η : ℝ) : ℝ :=
  max 1 ((4 / η) * Real.log ((r.factorial : ℝ) * (4 / η) * (256 / η ^ 2) ^ (r - 1)))
theorem rhoLc_le (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (η p q y B ρL c : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) (hp0 : 0 < p) (hpB : p ≤ B) (hρL : 0 ≤ ρL) (hy : Ythr r η ≤ y)
    (hnq : Real.exp y ^ (r - 1) = (n : ℝ) ^ (r - 1) * p)
    (hkey : B * ρL ^ (r - 1) = (r.factorial : ℝ) * y) (hc0 : 0 ≤ c)
    (hc : c ≤ Real.exp ((1 - η / 2) * y)) :
    ρL * c ≤ n * (η ^ 2 / 256) := by
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hys := y_small r hr η hη y (le_trans (le_max_right _ _) hy)
  have hB0 : 0 < B := lt_of_lt_of_le hp0 hpB
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_pow_le r hr (by positivity)
  have h1 : ρL ^ (r - 1) ≤ (r.factorial : ℝ) * y / p := by
    rw [le_div_iff₀ hp0, ← hkey]
    have : 0 ≤ ρL ^ (r - 1) := by positivity
    nlinarith
  have h2 : c ^ (r - 1) ≤ Real.exp ((1 - η / 2) * y) ^ (r - 1) := pow_le_pow_left₀ hc0 hc _
  have hr1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h3 : Real.exp ((1 - η / 2) * y) ^ (r - 1) * Real.exp (-(η / 2) * y)
      ≥ Real.exp y ^ (r - 1) * (Real.exp ((1 - η / 2) * y) ^ (r - 1) / Real.exp y ^ (r - 1)) *
        Real.exp (-(η / 2) * y) := by
    rw [mul_div_cancel₀ _ (by positivity)]
  have hexp : Real.exp ((1 - η / 2) * y) ^ (r - 1) / Real.exp y ^ (r - 1) ≤ Real.exp (-(η / 2) * y) := by
    rw [← div_pow, ← Real.exp_sub, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (1 - η / 2) * y - y = -(η / 2) * y := by ring
    rw [this]
    have : 0 ≤ η / 2 * y := by positivity
    nlinarith
  calc (ρL * c) ^ (r - 1) = ρL ^ (r - 1) * c ^ (r - 1) := mul_pow _ _ _
    _ ≤ ((r.factorial : ℝ) * y / p) * Real.exp ((1 - η / 2) * y) ^ (r - 1) := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (n : ℝ) ^ (r - 1) * ((r.factorial : ℝ) * y) *
          (Real.exp ((1 - η / 2) * y) ^ (r - 1) / Real.exp y ^ (r - 1)) := by
        rw [hnq]; field_simp
    _ ≤ (n : ℝ) ^ (r - 1) * ((r.factorial : ℝ) * y) * Real.exp (-(η / 2) * y) := by
        gcongr
    _ = (n : ℝ) ^ (r - 1) * ((r.factorial : ℝ) * y * Real.exp (-(η / 2) * y)) := by ring
    _ ≤ (n : ℝ) ^ (r - 1) * (η ^ 2 / 256) ^ (r - 1) := by gcongr
    _ = (n * (η ^ 2 / 256)) ^ (r - 1) := (mul_pow _ _ _).symm
theorem dense_scalar (r n k : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (η y B L c : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hL1 : 1 ≤ L) (hLp : L ^ (r - 1) = ((r - 1).factorial : ℝ) * y / B) (hB : Real.log 2 ≤ B)
    (hy0 : 0 ≤ y) (hyn : y ≤ Real.log n) (hc0 : 0 ≤ c) (hc : c ≤ Real.exp ((1 - η / 2) * y))
    (hk : (k : ℝ) ≤ rootFactor r * L + 1) (hρ : 1 ≤ rootFactor r) :
    (k : ℝ) ^ 2 * c / n ≤ g2 r η n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 < B := by linarith
  have hfact : (1 : ℝ) ≤ (r - 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  set ρ := rootFactor r
  set F : ℝ := ((r - 1).factorial : ℝ)
  have hL : L ≤ 2 * F * Real.log n := by
    calc L ≤ L ^ (r - 1) := le_self_pow₀ hL1 (by omega)
      _ = F * y / B := hLp
      _ ≤ F * Real.log n / Real.log 2 := by
          gcongr
      _ ≤ 2 * F * Real.log n := by
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ F * Real.log n := by positivity
          nlinarith
  set E := Real.exp (η / 8 * Real.log n)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hlogE : Real.log n ≤ (8 / η) * E := by
    have := Real.log_le_rpow_div (x := (n : ℝ)) hn'.le (by positivity : (0 : ℝ) < η / 8)
    rw [Real.rpow_def_of_pos hn', mul_comm (Real.log n)] at this
    calc Real.log n ≤ E / (η / 8) := this
      _ = (8 / η) * E := by field_simp
  have hkE : (k : ℝ) ≤ Cst2 r η * E := by
    unfold Cst2
    have h1 : ρ * L ≤ ρ * (2 * F * ((8 / η) * E)) := by
      gcongr; linarith [mul_le_mul_of_nonneg_left hlogE (by positivity : (0 : ℝ) ≤ 2 * F)]
    have h2 : ρ * (2 * F * ((8 / η) * E)) = 16 * ρ * F / η * E := by field_simp; ring
    have h3 : (1 : ℝ) ≤ (ρ + 1) * E := by nlinarith
    calc (k : ℝ) ≤ ρ * L + 1 := hk
      _ ≤ 16 * ρ * F / η * E + (ρ + 1) * E := by linarith
      _ = (16 * ρ * F / η + ρ + 1) * E := by ring
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk2 : (k : ℝ) ^ 2 ≤ Cst2 r η ^ 2 * Real.exp (η / 4 * Real.log n) := by
    have : E ^ 2 = Real.exp (η / 4 * Real.log n) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← this, ← mul_pow]
    exact pow_le_pow_left₀ hk0 hkE 2
  have hcn : c / n ≤ Real.exp (-(η / 2) * Real.log n) := by
    rw [div_le_iff₀ hn']
    calc c ≤ Real.exp ((1 - η / 2) * y) := hc
      _ ≤ Real.exp ((1 - η / 2) * Real.log n) := by
          apply Real.exp_le_exp.2; apply mul_le_mul_of_nonneg_left hyn; linarith
      _ = Real.exp (-(η / 2) * Real.log n) * n := by
          rw [show (n : ℝ) = Real.exp (Real.log n) from (Real.exp_log hn').symm]
          rw [Real.log_exp, ← Real.exp_add]; congr 1; ring
  unfold g2
  calc (k : ℝ) ^ 2 * c / n = (k : ℝ) ^ 2 * (c / n) := by ring
    _ ≤ (Cst2 r η ^ 2 * Real.exp (η / 4 * Real.log n)) * Real.exp (-(η / 2) * Real.log n) :=
        mul_le_mul hk2 hcn (by positivity) (by positivity)
    _ = Cst2 r η ^ 2 * Real.exp (-(η / 4) * Real.log n) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
theorem sparse_L (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (p q y B L : ℝ) (hp0 : 0 < p)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hpq : p ≤ q) (hy1 : 1 ≤ y) (hyq : y = Real.log (n * q))
    (hB2 : B ≤ 2 * p) (hB0 : 0 < B) (hL0 : 0 ≤ L)
    (hLp : L ^ (r - 1) = ((r - 1).factorial : ℝ) * y / B) :
    (Real.log n / 2) ^ (1 / ((r : ℝ) - 1)) ≤ L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hfact : (1 : ℝ) ≤ (r - 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  apply le_of_pow_le r hr hL0
  rw [rpow_inv_pow r hr _ (by positivity), hLp]
  have hy' : y = Real.log n + Real.log q := by rw [hyq, Real.log_mul hn'.ne' hq0.ne']
  have hlq : -Real.log q ≤ 1 / q - 1 := by
    have := Real.log_le_sub_one_of_pos (x := 1 / q) (by positivity)
    rw [Real.log_div (by norm_num) hq0.ne', Real.log_one] at this; linarith
  have hq' : 1 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
  have hyq' : Real.log n ≤ y / q := by
    have hyd : y / q = y + y * (1 / q - 1) := by field_simp; ring
    have : y * (1 / q - 1) ≥ 1 / q - 1 := by nlinarith
    linarith
  calc Real.log n / 2 ≤ y / q / 2 := by linarith
    _ ≤ y / p / 2 := by gcongr
    _ = y / (2 * p) := by ring
    _ ≤ y / B := by gcongr
    _ ≤ ((r - 1).factorial : ℝ) * y / B := by
        rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) hfact
end L22
end RandomIsetThreshold.Degree
end
section
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
theorem upper_tail (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (p : unitInterval) (q y B L ρ : ℝ) (hB0 : 0 < B) (hy1 : 1 ≤ y) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hyq : y = Real.log (n * q)) (hexpB : Real.exp (-B) = 1 - (p : ℝ))
    (hkey : B * (ρ * L) ^ (r - 1) = (r.factorial : ℝ) * y)
    (hL0 : 0 ≤ L) (hρ1 : 1 ≤ ρ)
    (hLq : 4 * Real.exp 1 * (r : ℝ) / q ≤ L) (hηLq : 4 * Real.exp 1 * (r : ℝ) / q ≤ η * L) :
    (graphLaw n r p).real {G : Cube n r | (1 + η) * (ρ * L) < independenceNumber G}
      ≤ g1 η n := by
  classical
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLρ : L ≤ ρ * L := le_mul_of_one_le_left hL0 hρ1
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4er : 4 * Real.exp 1 * (r : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) / q :=
    le_div_self (by positivity) hq0 hq1
  have her : 2 * (r : ℝ) ≤ Real.exp 1 * r := mul_le_mul_of_nonneg_right he (by positivity)
  have hρL0 : 0 ≤ ρ * L := by linarith
  set a := ⌈(1 + η) * (ρ * L)⌉₊
  have hsub : {G : Cube n r | (1 + η) * (ρ * L) < independenceNumber G} ⊆
      {G : Cube n r | a ≤ independenceNumber G} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    exact Nat.ceil_le.2 hG.le
  refine (measureReal_mono hsub).trans ((first_moment (by omega) p a).trans ?_)
  have hpow : (1 - (p : ℝ)) ^ (a.choose r) = Real.exp (-(B * a.choose r)) := by
    rw [← hexpB, ← Real.exp_nat_mul]; ring_nf
  rw [hpow]
  have ha : (1 + η) * (ρ * L) ≤ a := Nat.le_ceil _
  clear_value a
  refine upper_scalar r n a hr hn η B y q (ρ * L) hη0 (by linarith) hB0 hy1 hq0 hq1 hyq hkey ha
    ?_ ?_
  · have h8 : 4 * Real.exp 1 * (r : ℝ) ≤ η * L := h4er.trans hηLq
    have : η / 2 * L ≤ η / 2 * (ρ * L) := mul_le_mul_of_nonneg_left hLρ (by linarith)
    linarith
  · have : Real.exp 1 / q ≤ 4 * Real.exp 1 * (r : ℝ) / q :=
      div_le_div_of_nonneg_right (by
        have := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ 4 * r) (Real.exp_pos 1).le
        linarith) hq0.le
    have : 0 ≤ η * (ρ * L) := mul_nonneg hη0.le hρL0
    linarith
theorem lower_dense (r n k : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (p : unitInterval) (hdense : (1 / 2 : ℝ) ≤ p) (hp1 : (p : ℝ) < 1)
    (q y B L ρ c : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hρ1 : 1 ≤ ρ) (hy1 : 1 ≤ y) (hyq : y = Real.log (n * q))
    (hB : B = -Real.log (1 - (p : ℝ))) (hL1 : 1 ≤ L)
    (hLp : L ^ (r - 1) = ((r - 1).factorial : ℝ) * y / B) (hρ : ρ = rootFactor r)
    (hc0 : 0 ≤ c) (hcy : c ≤ Real.exp ((1 - η / 2) * y)) (hk : (k : ℝ) ≤ ρ * L + 1)
    (hSM : Real.exp (-((k : ℝ) ^ 2 * c / n)) ≤
      (graphLaw n r p).real {G : Cube n r | k ≤ independenceNumber G})
    (hsub2 : {G : Cube n r | (independenceNumber G : ℝ) < (1 - η) * (ρ * L)} ⊆
      {G : Cube n r | k ≤ independenceNumber G}ᶜ) :
    (graphLaw n r p).real {G : Cube n r | (independenceNumber G : ℝ) < (1 - η) * (ρ * L)}
      ≤ g2 r η n := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (measureReal_mono hsub2).trans ?_
  rw [measureReal_compl (by measurability), probReal_univ]
  have h1 : 1 - Real.exp (-((k : ℝ) ^ 2 * c / n)) ≤ (k : ℝ) ^ 2 * c / n := by
    linarith [Real.add_one_le_exp (-((k : ℝ) ^ 2 * c / n))]
  have hBl : Real.log 2 ≤ B := by
    rw [hB, ← Real.log_inv]
    apply Real.log_le_log (by norm_num)
    rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have hyn : y ≤ Real.log n := by
    rw [hyq]; exact Real.log_le_log (by positivity) (mul_le_of_le_one_right hn'.le hq1)
  have hd := dense_scalar r n k hr hn η y B L c hη0 (by linarith) hL1 hLp hBl (by linarith) hyn
    hc0 hcy (by rw [← hρ]; exact hk) (hρ ▸ hρ1)
  linarith
theorem lower_sparse (r n k : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hdense : (p : ℝ) < 1 / 2)
    (hp1 : (p : ℝ) < 1)
    (q y B L ρ c : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hpq : (p : ℝ) ≤ q) (hy1 : 1 ≤ y)
    (hyq : y = Real.log (n * q)) (hB : B = -Real.log (1 - (p : ℝ))) (hB0 : 0 < B)
    (hL0 : 0 ≤ L) (hLp : L ^ (r - 1) = ((r - 1).factorial : ℝ) * y / B) (hLρ : L ≤ ρ * L)
    (hρL1 : 1 ≤ ρ * L)
    (hk_ge : (1 - η / 2) * (ρ * L) ≤ k) (hk2 : (k : ℝ) ≤ 2 * (ρ * L))
    (hc0 : 0 ≤ c) (hρLc : ρ * L * c ≤ n * (η ^ 2 / 256))
    (hSM : Real.exp (-((k : ℝ) ^ 2 * c / n)) ≤
      (graphLaw n r p).real {G : Cube n r | k ≤ independenceNumber G}) :
    (graphLaw n r p).real {G : Cube n r | (independenceNumber G : ℝ) < (1 - η) * (ρ * L)}
      ≤ g3 r η n := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hρL0 : 0 ≤ ρ * L := by linarith
  have hηρL : 0 < η / 2 * (ρ * L) := mul_pos (by linarith) (by linarith)
  obtain ⟨s, hsk⟩ : ∃ s : ℝ, s = (k : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, huk⟩ : ∃ u : ℝ, u = (k : ℝ) - (1 - η) * (ρ * L) := ⟨_, rfl⟩
  have hs : 0 < s := by
    have : 0 < (1 - η / 2) * (ρ * L) := mul_pos (by linarith) (by linarith)
    rw [hsk]; linarith
  have hu : η / 2 * (ρ * L) ≤ u := by rw [huk]; linarith
  have hu0 : 0 < u := by linarith
  have hT := eq_75 n r hr p ⟨hp0, hp1⟩ s u hs hu0
  have hsu : s - u = (1 - η) * (ρ * L) := by rw [hsk, huk]; ring
  have hsub3 : {G : Cube n r | (independenceNumber G : ℝ) < (1 - η) * (ρ * L)} ⊆
      {G : Cube n r | (independenceNumber G : ℝ) ≤ s - u} := by
    intro G hG; simp only [Set.mem_ofPred_eq] at hG ⊢; rw [hsu]; exact hG.le
  have hPs : (graphLaw n r p).real {G : Cube n r | s ≤ (independenceNumber G : ℝ)} =
      (graphLaw n r p).real {G : Cube n r | k ≤ independenceNumber G} := by
    congr 1; ext G; simp only [Set.mem_ofPred_eq, hsk, Nat.cast_le]
  rw [hPs] at hT
  have hPpos : 0 < (graphLaw n r p).real {G : Cube n r | k ≤ independenceNumber G} :=
    lt_of_lt_of_le (Real.exp_pos _) hSM
  have hA : (graphLaw n r p).real {G : Cube n r | (independenceNumber G : ℝ) ≤ s - u} ≤
      Real.exp (-u ^ 2 / (4 * s)) * Real.exp ((k : ℝ) ^ 2 * c / n) := by
    rw [← le_div_iff₀ hPpos] at hT
    refine hT.trans ?_
    rw [div_le_iff₀ hPpos]
    calc Real.exp (-u ^ 2 / (4 * s)) = Real.exp (-u ^ 2 / (4 * s)) *
          (Real.exp ((k : ℝ) ^ 2 * c / n) * Real.exp (-((k : ℝ) ^ 2 * c / n))) := by
            rw [← Real.exp_add]; simp
      _ ≤ _ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hSM (by positivity)
  refine (measureReal_mono hsub3).trans (hA.trans ?_)
  rw [← Real.exp_add]
  unfold g3
  apply Real.exp_le_exp.2
  have e1 : η ^ 2 * (ρ * L) / 32 ≤ u ^ 2 / (4 * s) := by
    rw [le_div_iff₀ (by positivity)]
    have hu2 : (η / 2 * (ρ * L)) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hηρL.le hu 2
    have h4s : 4 * s ≤ 8 * (ρ * L) := by rw [hsk]; linarith
    have := mul_le_mul_of_nonneg_left h4s (by positivity : (0 : ℝ) ≤ η ^ 2 * (ρ * L) / 32)
    have e : η ^ 2 * (ρ * L) / 32 * (8 * (ρ * L)) = (η / 2 * (ρ * L)) ^ 2 := by ring
    linarith
  have e2 : (k : ℝ) ^ 2 * c / n ≤ η ^ 2 * (ρ * L) / 64 := by
    rw [div_le_iff₀ hn']
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hkk : (k : ℝ) ^ 2 ≤ (2 * (ρ * L)) ^ 2 := pow_le_pow_left₀ hk0 hk2 2
    calc (k : ℝ) ^ 2 * c ≤ (2 * (ρ * L)) ^ 2 * c := mul_le_mul_of_nonneg_right hkk hc0
      _ = 4 * (ρ * L) * (ρ * L * c) := by ring
      _ ≤ 4 * (ρ * L) * (n * (η ^ 2 / 256)) := mul_le_mul_of_nonneg_left hρLc (by positivity)
      _ = η ^ 2 * (ρ * L) / 64 * n := by ring
  have hB2 : B ≤ 2 * p := by
    have h1 := Real.one_sub_inv_le_log_of_pos (x := 1 - (p : ℝ)) (by linarith)
    have h2 : (1 - (p : ℝ))⁻¹ ≤ 1 + 2 * p := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      have := mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * p)
      linarith
    rw [hB]; linarith
  have hLl := sparse_L r n hr hn p q y B L hp0 hq0 hq1 hpq hy1 hyq hB2 hB0 hL0 hLp
  have : η ^ 2 / 64 * (Real.log n / 2) ^ (1 / ((r : ℝ) - 1)) ≤ η ^ 2 / 64 * (ρ * L) :=
    mul_le_mul_of_nonneg_left (hLl.trans hLρ) (by positivity)
  have e3 : -u ^ 2 / (4 * s) = -(u ^ 2 / (4 * s)) := by ring
  rw [e3]
  linarith
theorem core (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 2) (n : ℕ) (hn : 1 ≤ n)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hy : Ythr r η ≤ Real.log ((n : ℝ) * (p : ℝ) ^ (1 / ((r : ℝ) - 1))))
    (h47 : 4 * Real.exp 1 * (r : ℝ) / Real.rpow (p : ℝ) (1 / ((r : ℝ) - 1)) ≤
      min (scale n r p) (η * scale n r p)) :
    (graphLaw n r p).real {G : Cube n r | (independenceNumber G : ℝ) ∉ Set.Icc
        ((1 - η) * rootFactor r * scale n r p) ((1 + η) * rootFactor r * scale n r p)} ≤
      g1 η n + g2 r η n + g3 r η n := by
  classical
  obtain ⟨hη0, hη1⟩ := hη
  have hy1 : 1 ≤ Real.log ((n : ℝ) * (p : ℝ) ^ (1 / ((r : ℝ) - 1))) := le_trans (le_max_left _ _) hy
  obtain ⟨hq0, hq1, hpq, hnq, hpB, hB0, hexpB, hL0, hLp, hρ1, hkey⟩ :=
    regime_facts n r hr hn p hp0 hp1 (by linarith)
  set q := (p : ℝ) ^ (1 / ((r : ℝ) - 1)) with hq
  set y := Real.log ((n : ℝ) * q) with hyq
  set B := -Real.log (1 - (p : ℝ)) with hB
  set L := scale n r p with hL
  set ρ := rootFactor r with hρ
  have hmin := h47
  rw [le_min_iff] at hmin
  obtain ⟨hLq, hηLq⟩ := hmin
  change 4 * Real.exp 1 * (r : ℝ) / q ≤ L at hLq
  change 4 * Real.exp 1 * (r : ℝ) / q ≤ η * L at hηLq
  clear_value q y B L ρ
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hLρ : L ≤ ρ * L := le_mul_of_one_le_left hL0 hρ1
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4er : 4 * Real.exp 1 * (r : ℝ) ≤ 4 * Real.exp 1 * (r : ℝ) / q :=
    le_div_self (by positivity) hq0 hq1
  have h4 : (2 : ℝ) * 2 ≤ Real.exp 1 * r := mul_le_mul he hr' (by norm_num) (by positivity)
  have hL1 : 1 ≤ L := by linarith
  have hρL1 : 1 ≤ ρ * L := one_le_mul_of_one_le_of_one_le hρ1 hL1
  have hρL0 : 0 ≤ ρ * L := by linarith
  have hnqexp : Real.exp y ^ (r - 1) = (n : ℝ) ^ (r - 1) * p := by
    rw [hyq, Real.exp_log (by positivity), hnq]
  have hsplit : {G : Cube n r | (independenceNumber G : ℝ) ∉ Set.Icc
        ((1 - η) * ρ * L) ((1 + η) * ρ * L)} ⊆
      {G : Cube n r | (1 + η) * (ρ * L) < independenceNumber G} ∪
      {G : Cube n r | (independenceNumber G : ℝ) < (1 - η) * (ρ * L)} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le] at hG
    rcases hG with h | h
    · right; simp only [Set.mem_ofPred_eq]; linarith [mul_assoc (1 - η) ρ L]
    · left; simp only [Set.mem_ofPred_eq]; linarith [mul_assoc (1 + η) ρ L]
  refine (measureReal_mono hsplit).trans ((measureReal_union_le _ _).trans ?_)
  have hup := upper_tail r n hr hn η hη0 hη1 p q y B L ρ hB0 hy1 hq0 hq1 hyq hexpB hkey hL0 hρ1
    hLq hηLq
  set k := ⌈(1 - η / 2) * (ρ * L)⌉₊ with hkdef
  have hk_ge : (1 - η / 2) * (ρ * L) ≤ k := Nat.le_ceil _
  have hk_le : (k : ℝ) < (1 - η / 2) * (ρ * L) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) hρL0)
  set c := Real.exp (B * ((k - 1 : ℕ) : ℝ) ^ (r - 1) / r.factorial) with hcdef
  obtain ⟨hc1, hci, hcy⟩ := lower_c r k hr η B y (ρ * L) hη0 (by linarith) hB0.le hρL0 hkey
    (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hρLc := rhoLc_le r n hr hn η p q y B (ρ * L) c hη0 (by linarith) hp0 hpB hρL0 hy hnqexp
    hkey hc0 hcy
  have hηρL : 0 ≤ η / 2 * (ρ * L) := mul_nonneg (by linarith) hρL0
  have hk2 : (k : ℝ) ≤ 2 * (ρ * L) := by linarith
  have hkn : k ≤ n := by
    have h1 : ρ * L ≤ n * (η ^ 2 / 256) := le_trans (le_mul_of_one_le_right hρL0 hc1) hρLc
    have hη2 : η ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hη0.le hη1 2
    have : (n : ℝ) * (η ^ 2 / 256) ≤ n * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hn'.le
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hci' : ∀ i ≤ k, (1 - (p : ℝ))⁻¹ ^ (i.choose r) ≤ c ^ i := by
    intro i hi
    rw [← hexpB, ← Real.exp_neg, neg_neg]; exact hci i hi
  have hSM := second_moment_lower (by omega : 1 ≤ r) p hp1 k hkn (by omega) c hc1 hci'
  have hsub2 : {G : Cube n r | (independenceNumber G : ℝ) < (1 - η) * (ρ * L)} ⊆
      {G : Cube n r | k ≤ independenceNumber G}ᶜ := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hG ⊢
    intro hk
    have : (k : ℝ) ≤ independenceNumber G := by exact_mod_cast hk
    linarith
  have hg3 : 0 ≤ g3 r η n := (Real.exp_pos _).le
  have hg2 : 0 ≤ g2 r η n := by unfold g2; positivity
  have hlow : (graphLaw n r p).real
      {G : Cube n r | (independenceNumber G : ℝ) < (1 - η) * (ρ * L)} ≤ g2 r η n + g3 r η n := by
    by_cases hdense : (1 / 2 : ℝ) ≤ p
    · exact le_trans (lower_dense r n k hr hn η hη0 hη1 p hdense hp1 q y B L ρ c hq0 hq1 hρ1 hy1
        hyq hB hL1 hLp hρ hc0 hcy (by linarith) hSM hsub2) (le_add_of_nonneg_right hg3)
    · push Not at hdense
      exact le_trans (lower_sparse r n k hr hn η hη0 hη1 p hp0 hdense hp1 q y B L ρ c hq0 hq1 hpq
        hy1 hyq hB hB0 hL0 hLp hLρ hρL1 hk_ge hk2 hc0 hρLc hSM) (le_add_of_nonneg_left hg2)
  linarith
end L22
end RandomIsetThreshold.Degree
end
section
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L22
theorem logn_tendsto : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem g_tendsto (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (hη0 : 0 < η) :
    Filter.Tendsto (fun n : ℕ => g1 η n + g2 r η n + g3 r η n) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => g1 η n) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (logn_tendsto.const_mul_atTop_of_neg (by linarith))
  have h2' : Filter.Tendsto (fun n : ℕ => Real.exp (-(η / 4) * Real.log n)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (logn_tendsto.const_mul_atTop_of_neg (by linarith))
  have h2 : Filter.Tendsto (fun n : ℕ => g2 r η n) Filter.atTop (nhds 0) := by
    have := h2'.const_mul (Cst2 r η ^ 2)
    rw [mul_zero] at this
    exact this
  have hr' : (0 : ℝ) < 1 / ((r : ℝ) - 1) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    apply div_pos one_pos; linarith
  have h3 : Filter.Tendsto (fun n : ℕ => g3 r η n) Filter.atTop (nhds 0) := by
    have hA : Filter.Tendsto (fun n : ℕ => (Real.log n / 2) ^ (1 / ((r : ℝ) - 1)))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hr').comp (logn_tendsto.atTop_div_const (by norm_num))
    exact Real.tendsto_exp_atBot.comp (hA.const_mul_atTop_of_neg (by nlinarith))
  have := (h1.add h2).add h3
  simpa using this
theorem main (r : ℕ) (hr : 2 ≤ r) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 2) :
    ∃ d ξ : ℝ, 0 < d ∧ 0 < ξ ∧ ∃ err : ℕ → ℝ,
      (∀ n, 0 ≤ err n) ∧ Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, r ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
        (graphLaw n r p).real {G |
          (independenceNumber G : ℝ) ∉ Set.Icc
            ((1 - η) * rootFactor r * scale n r p)
            ((1 + η) * rootFactor r * scale n r p)} ≤ err n := by
  classical
  obtain ⟨d₀, hd₀, ξ₀, hξ₀, n₀, hn₀, h47⟩ := claim_4_7 r hr η hη.1
  set d₁ := Real.exp (((r - 1 : ℕ) : ℝ) * Ythr r η)
  have hd1 : 0 < d₁ := Real.exp_pos _
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨max d₀ d₁, ξ₀, lt_of_lt_of_le hd1 (le_max_right _ _), hξ₀,
    fun n => if n₀ ≤ n then g1 η n + g2 r η n + g3 r η n else 1, ?_, ?_, ?_⟩
  · intro n
    beta_reduce
    split_ifs
    · unfold g1 g2 g3; positivity
    · norm_num
  · refine (g_tendsto r hr η hη.1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    simp [hn]
  · intro n hrn p hreg
    beta_reduce
    split_ifs with hn
    swap
    · exact measureReal_le_one
    have hn1 : 1 ≤ n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨hreg1, hreg2⟩ := hreg
    have hdpos : 0 < max d₀ d₁ := lt_of_lt_of_le hd1 (le_max_right _ _)
    have hnr : (0 : ℝ) < (n : ℝ) ^ (r - 1) := by positivity
    have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le (div_pos hdpos hnr) hreg1
    have hp1 : (p : ℝ) < 1 := by
      have : 0 < Real.rpow (n : ℝ) (-ξ₀) := Real.rpow_pos_of_pos hn' _
      linarith
    have hdp : max d₀ d₁ ≤ (n : ℝ) ^ (r - 1) * p := by
      rw [div_le_iff₀ hnr] at hreg1; linarith
    have hpow : ((n : ℝ) * (p : ℝ) ^ (1 / ((r : ℝ) - 1))) ^ (r - 1) = (n : ℝ) ^ (r - 1) * p := by
      rw [mul_pow, rpow_inv_pow r hr _ hp0.le]
    have hq0 : 0 < (p : ℝ) ^ (1 / ((r : ℝ) - 1)) := Real.rpow_pos_of_pos hp0 _
    have hy : Ythr r η ≤ Real.log ((n : ℝ) * (p : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
      have hlog : Real.log d₁ ≤ Real.log ((n : ℝ) ^ (r - 1) * p) :=
        Real.log_le_log hd1 ((le_max_right _ _).trans hdp)
      rw [Real.log_exp, ← hpow, Real.log_pow] at hlog
      have hr1 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
        have : 1 ≤ r - 1 := by omega
        exact_mod_cast this
      exact le_of_mul_le_mul_left hlog hr1
    exact core r hr η hη n hn1 p hp0 hp1 hy
      (h47 (max d₀ d₁) ξ₀ (le_max_left _ _) hξ₀ le_rfl n hn p ⟨hreg1, hreg2⟩)
end L22
end RandomIsetThreshold.Degree
end
theorem solution
(r : ℕ) (hr : 2 ≤ r) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 2) :
    ∃ d ξ : ℝ, 0 < d ∧ 0 < ξ ∧ ∃ err : ℕ → ℝ,
      (∀ n, 0 ≤ err n) ∧ Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, r ≤ n → ∀ p : unitInterval, RandomIsetThreshold.Degree.Regime n r p d ξ →
        (RandomIsetThreshold.Degree.graphLaw n r p).real {G |
          (RandomIsetThreshold.Degree.independenceNumber G : ℝ) ∉ Set.Icc
            ((1 - η) * RandomIsetThreshold.Degree.rootFactor r * RandomIsetThreshold.Degree.scale n r p)
            ((1 + η) * RandomIsetThreshold.Degree.rootFactor r * RandomIsetThreshold.Degree.scale n r p)}
          ≤ err n :=
  RandomIsetThreshold.Degree.L22.main r hr η hη
