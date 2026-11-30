-- Prove2me | Definitions.hex_64.hex_1e.Def_SecondBestMatch_LibFB
-- name    : SecondBestMatch_LibFB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:56.109128+00:00
-- url     : https://prove2.me/theorems/641eecaa-7f0a-4792-9f8e-310a1bac09bd
-- title:
--   First-best and product-prior support library
-- statement:
--   A support library about the tie-broken first-best matching and product priors, used throughout the formalization of *Second-Best Gains from Trade in Matching Markets*.
--
--   For a valid market (a nonempty downward-closed family $\mathcal F$ of matchings and type laws) and an injective tie-breaking rank on $\mathcal F$, the file proves that the tie-broken maximizer of any extended-real score exists, lies in $\mathcal F$, maximizes the score, and is the unique such maximizer of least rank; that every feasible matching has welfare at most that of the first-best matching $M^*(t)$; that every edge of $M^*(t)$ has nonnegative surplus; and the monotonicity of Lemma 4.1 of the paper: if buyer $i$ is matched by $M^*(t)$ and her report rises (or a matched seller's report falls), then $M^*$ does not change.
--
--   On the measure side it records that the product prior $\pi$ is a probability measure whose coordinate maps push it to the marginals, that overwriting one coordinate of a $\pi$-distributed profile by an independent draw from that coordinate's law preserves $\pi$ (so $\int f\,d\pi=\int\!\int f(t_{-i},x)\,dF_i(x)\,d\pi(t)$), that the events $\{M^*(t)=M\}$ are measurable, and that the first-best welfare is integrable.
--
--   **Formalization Note** The declarations are lemmas (no new definitions); they are extracted from the proofs of the companion mission *A Tight e-Approximation for Gains from Trade in Matching Markets* and live in the namespaces `MatchingGFT.TightE.Comb`, `MatchingGFT.TightE.Meas`, `MatchingGFT.TightE.WBB` and `MatchingGFT.TightE.Decomp`.
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724, §2.3 p.9 and Lemma 4.1 p.12

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Definitions.hex_63.hex_f4.Def_SecondBestMatch_LibQ


/-! Combinatorics of the tie-broken maximizer, monotonicity of first best / GSOM / GBOM in one
agent's report, and the sign of selected edges. -/

open MeasureTheory Set

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MatchingGFT.TightE.Comb

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
variable (m : Market B S) (rank : Finset (B × S) → ℕ)

namespace AuxC

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem add_ne_top' {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all
  all_goals (rw [← EReal.coe_add]; exact EReal.coe_ne_top _)

theorem sum_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal) (h : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_ne_top' (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_shift {ι α : Type*} [AddCommMonoid α] [DecidableEq ι] (M : Finset ι) (p : ι → Prop)
    (huniq : ∀ e ∈ M, ∀ e' ∈ M, p e → p e' → e = e') (w w' : ι → α) (d : α)
    (hw : ∀ e ∈ M, ¬ p e → w' e = w e) (hw' : ∀ e ∈ M, p e → w' e = w e + d) :
    ((∃ e ∈ M, p e) → ∑ e ∈ M, w' e = (∑ e ∈ M, w e) + d) ∧
    ((¬ ∃ e ∈ M, p e) → ∑ e ∈ M, w' e = ∑ e ∈ M, w e) := by
  constructor
  · rintro ⟨e0, he0, hp0⟩
    have hM : M = insert e0 (M.erase e0) := (Finset.insert_erase he0).symm
    have hrest : ∀ e ∈ M.erase e0, ¬ p e := by
      intro e he hpe
      exact (Finset.ne_of_mem_erase he) (huniq e (Finset.mem_of_mem_erase he) e0 he0 hpe hp0)
    have h1 : ∑ e ∈ M.erase e0, w' e = ∑ e ∈ M.erase e0, w e :=
      Finset.sum_congr rfl fun e he => hw e (Finset.mem_of_mem_erase he) (hrest e he)
    rw [hM, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert (Finset.notMem_erase _ _),
      h1, hw' e0 he0 hp0]
    abel
  · intro hex
    exact Finset.sum_congr rfl fun e he => hw e he fun hp => hex ⟨e, he, hp⟩

theorem shift_id1 (a b c : ℝ) :
    ((b : EReal) - (c : EReal)) = ((a : EReal) - (c : EReal)) + ((b - a : ℝ) : EReal) := by
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring

theorem shift_id2 (φ : EReal) (c x : ℝ) :
    φ - (x : EReal) = (φ - (c : EReal)) + ((c - x : ℝ) : EReal) := by
  induction φ using EReal.rec
  · simp
  · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  · simp [-EReal.coe_sub]

theorem shift_id3 (ψ : EReal) (v x : ℝ) :
    (x : EReal) - ψ = ((v : EReal) - ψ) + ((x - v : ℝ) : EReal) := by
  induction ψ using EReal.rec
  · simp [-EReal.coe_sub]
  · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  · simp

end AuxC

theorem tbm_spec (hm : m.IsValid) (hrank : IsTieOrder m rank) (score : Finset (B × S) → EReal) :
    tieBrokenMax m rank score ∈ m.family ∧
    (∀ M' ∈ m.family, score M' ≤ score (tieBrokenMax m rank score)) ∧
    ∀ M' ∈ m.family, score M' = score (tieBrokenMax m rank score) →
      rank (tieBrokenMax m rank score) ≤ rank M' := by
  classical
  have hex : ∃ M, M ∈ m.family ∧ (∀ M' ∈ m.family, score M' ≤ score M) ∧
      ∀ M' ∈ m.family, score M' = score M → rank M ≤ rank M' := by
    obtain ⟨M1, hM1, hmax⟩ := m.family.exists_max_image score hm.family_nonempty
    have hT : (m.family.filter (fun M => score M = score M1)).Nonempty :=
      ⟨M1, Finset.mem_filter.2 ⟨hM1, rfl⟩⟩
    obtain ⟨M2, hM2, hmin⟩ := (m.family.filter (fun M => score M = score M1)).exists_min_image rank hT
    rw [Finset.mem_filter] at hM2
    refine ⟨M2, hM2.1, fun M' hM' => hM2.2 ▸ hmax M' hM', fun M' hM' heq => ?_⟩
    exact hmin M' (Finset.mem_filter.2 ⟨hM', heq.trans hM2.2⟩)
  exact Classical.epsilon_spec hex

theorem tbm_eq_of (hm : m.IsValid) (hrank : IsTieOrder m rank) (score : Finset (B × S) → EReal)
    (M : Finset (B × S)) (hM : M ∈ m.family) (hmax : ∀ M' ∈ m.family, score M' ≤ score M)
    (hrk : ∀ M' ∈ m.family, score M' = score M → rank M ≤ rank M') :
    tieBrokenMax m rank score = M := by
  obtain ⟨h1, h2, h3⟩ := tbm_spec m rank hm hrank score
  have he : score M = score (tieBrokenMax m rank score) := le_antisymm (h2 M hM) (hmax _ h1)
  exact hrank (Finset.mem_coe.2 h1) (Finset.mem_coe.2 hM)
    (le_antisymm (h3 M hM he) (hrk _ h1 he.symm))

/-- Stability: if the old maximizer is still a maximizer of the new score and every new tie with
it was an old tie, the tie-broken maximizer is unchanged. -/
theorem tbm_stable (hm : m.IsValid) (hrank : IsTieOrder m rank) (s s' : Finset (B × S) → EReal)
    (h1 : ∀ M ∈ m.family, s' M ≤ s' (tieBrokenMax m rank s))
    (h2 : ∀ M ∈ m.family, s' M = s' (tieBrokenMax m rank s) → s M = s (tieBrokenMax m rank s)) :
    tieBrokenMax m rank s' = tieBrokenMax m rank s := by
  obtain ⟨h0, -, h3⟩ := tbm_spec m rank hm hrank s
  refine tbm_eq_of m rank hm hrank s' _ h0 h1 ?_
  intro M' hM' heq
  exact h3 M' hM' (h2 M' hM' heq)

theorem family_subset_edges (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family) :
    M ⊆ m.edges := by
  exact (hm.family_matching M hM).1

/-- In a feasible allocation every buyer is on at most one edge, and every seller too. -/
theorem family_unique (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family) :
    (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') := by
  have h := (hm.family_matching M hM).2
  exact ⟨fun e he e' he' h1 => h e he e' he' (Or.inl h1), fun e he e' he' h2 => h e he e' he' (Or.inr h2)⟩

namespace AuxC

theorem empty_mem (hm : m.IsValid) : (∅ : Finset (B × S)) ∈ m.family := by
  obtain ⟨M, hM⟩ := hm.family_nonempty
  exact hm.family_downward M hM ∅ (Finset.empty_subset _)

theorem tbm_shift (hm : m.IsValid) (hrank : IsTieOrder m rank) (s s' : Finset (B × S) → EReal)
    (P : Finset (B × S) → Prop) (d : ℝ) (hd : 0 ≤ d) (hP0 : P (tieBrokenMax m rank s))
    (hshift : ∀ M ∈ m.family, (P M → s' M = s M + (d : EReal)) ∧ (¬ P M → s' M = s M)) :
    tieBrokenMax m rank s' = tieBrokenMax m rank s := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank s
  have hs0 : s' (tieBrokenMax m rank s) = s (tieBrokenMax m rank s) + d := (hshift _ h0).1 hP0
  have hd' : (0 : EReal) ≤ (d : EReal) := by exact_mod_cast hd
  apply tbm_stable m rank hm hrank s s'
  · intro M hM
    rw [hs0]
    by_cases hP : P M
    · rw [(hshift M hM).1 hP]
      have := hmax M hM
      gcongr
    · rw [(hshift M hM).2 hP]
      exact (hmax M hM).trans (le_add_of_nonneg_right hd')
  · intro M hM heq
    rw [hs0] at heq
    by_cases hP : P M
    · rw [(hshift M hM).1 hP] at heq
      have := congrArg (fun x => x - (d : EReal)) heq
      simpa [EReal.add_sub_cancel_right] using this
    · rw [(hshift M hM).2 hP] at heq
      exact le_antisymm (hmax M hM) (heq ▸ le_add_of_nonneg_right hd')

theorem edge_core (hm : m.IsValid) (w : B × S → EReal) (hw : ∀ e, w e ≠ ⊤) (M0 : Finset (B × S))
    (h0 : M0 ∈ m.family) (hmax : ∀ M' ∈ m.family, ∑ e ∈ M', w e ≤ ∑ e ∈ M0, w e)
    (e : B × S) (he : e ∈ M0) : w e ≠ ⊥ ∧ 0 ≤ w e := by
  classical
  have hnn : (0 : EReal) ≤ ∑ e ∈ M0, w e := by simpa using hmax ∅ (empty_mem m hm)
  have hle := hmax _ (hm.family_downward _ h0 _ (Finset.erase_subset e M0))
  rw [← Finset.add_sum_erase _ _ he] at hnn hle
  have hr : ∑ x ∈ M0.erase e, w x ≠ ⊤ := sum_ne_top _ _ (fun i _ => hw i)
  have hwb : w e ≠ ⊥ := by
    intro hb; rw [hb, EReal.bot_add] at hnn; simp at hnn
  have hrb : ∑ x ∈ M0.erase e, w x ≠ ⊥ := by
    intro hb; rw [hb, EReal.add_bot] at hnn; simp at hnn
  refine ⟨hwb, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, w e = a := ⟨(w e).toReal, (EReal.coe_toReal (hw e) hwb).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∑ x ∈ M0.erase e, w x = b :=
    ⟨_, (EReal.coe_toReal hr hrb).symm⟩
  rw [ha, hb] at hle
  rw [ha]
  rw [← EReal.coe_add] at hle
  norm_cast at hle ⊢
  linarith

end AuxC

theorem firstBest_edge (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {e : B × S} (he : e ∈ firstBest m rank t) : t.2 e.2 ≤ t.1 e.1 := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank (fun M => (gft M t : EReal))
  have := AuxC.edge_core m hm (fun e => ((t.1 e.1 - t.2 e.2 : ℝ) : EReal)) (fun _ => EReal.coe_ne_top _)
    (firstBest m rank t) h0 (fun M' hM' => by
      have key : ∀ M : Finset (B × S), ((gft M t : ℝ) : EReal) =
          ∑ e ∈ M, ((t.1 e.1 - t.2 e.2 : ℝ) : EReal) := fun M => AuxC.coe_sum _ _
      rw [← key, ← key]; exact hmax M' hM') e he
  have h2 := this.2
  norm_cast at h2
  linarith

theorem firstBest_buyer_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (i : B)
    (x : ℝ) (hi : buyerMatched (firstBest m rank t) i) (hx : t.1 i ≤ x) :
    firstBest m rank (updateBuyer t i x) = firstBest m rank t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank _ _ (fun M => buyerMatched M i) (x - t.1 i) (by linarith) hi ?_
  intro M hM
  have hu := family_unique m hm hM
  have key := AuxC.sum_shift M (fun e => e.1 = i)
    (fun e he e' he' h1 h2 => hu.1 e he e' he' (h1.trans h2.symm))
    (fun e => t.1 e.1 - t.2 e.2)
    (fun e => (updateBuyer t i x).1 e.1 - (updateBuyer t i x).2 e.2) (x - t.1 i)
    (fun e _ hne => by simp [updateBuyer, Function.update_apply, hne])
    (fun e _ heq => by simp [updateBuyer, Function.update_apply, heq])
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · show ((gft M (updateBuyer t i x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal) + _
    rw [← EReal.coe_add]; congr 1; exact key.1 hP
  · show ((gft M (updateBuyer t i x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal)
    congr 1; exact key.2 hP

theorem firstBest_seller_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (j : S)
    (x : ℝ) (hj : sellerMatched (firstBest m rank t) j) (hx : x ≤ t.2 j) :
    firstBest m rank (updateSeller t j x) = firstBest m rank t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank _ _ (fun M => sellerMatched M j) (t.2 j - x) (by linarith) hj ?_
  intro M hM
  have hu := family_unique m hm hM
  have key := AuxC.sum_shift M (fun e => e.2 = j)
    (fun e he e' he' h1 h2 => hu.2 e he e' he' (h1.trans h2.symm))
    (fun e => t.1 e.1 - t.2 e.2)
    (fun e => (updateSeller t j x).1 e.1 - (updateSeller t j x).2 e.2) (t.2 j - x)
    (fun e _ hne => by simp [updateSeller, Function.update_apply, hne])
    (fun e _ heq => by simp [updateSeller, Function.update_apply, heq])
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · show ((gft M (updateSeller t j x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal) + _
    rw [← EReal.coe_add]; congr 1; exact key.1 hP
  · show ((gft M (updateSeller t j x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal)
    congr 1; exact key.2 hP

/-- First best dominates every feasible allocation. -/
theorem gft_le_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {M : Finset (B × S)} (hM : M ∈ m.family) : gft M t ≤ gft (firstBest m rank t) t := by
  obtain ⟨-, hmax, -⟩ := tbm_spec m rank hm hrank (fun M => (gft M t : EReal))
  exact_mod_cast hmax M hM

end MatchingGFT.TightE.Comb


/-! Measurability of the allocation rules and payments, and integrability under the type law. -/

open MeasureTheory Set

namespace MatchingGFT.TightE.Meas

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
variable (m : Market B S) (rank : Finset (B × S) → ℕ)

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

theorem AuxM.sellerMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (sellerMeasure m) := by
  haveI := fun j => (hm.sellerLaw_valid j).1
  unfold sellerMeasure; infer_instance

theorem AuxM.buyerMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (buyerMeasure m) := by
  haveI := fun i => (hm.buyerLaw_valid i).1
  unfold buyerMeasure; infer_instance

theorem typeMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (typeMeasure m) := by
  haveI := AuxM.sellerMeasure_isProb m hm
  haveI := AuxM.buyerMeasure_isProb m hm
  unfold typeMeasure; infer_instance

theorem AuxM.mp_buyer (hm : m.IsValid) (i : B) :
    MeasurePreserving (fun t : Profile B S => t.1 i) (typeMeasure m) (m.buyerLaw i) := by
  haveI := AuxM.sellerMeasure_isProb m hm
  haveI := fun i => (hm.buyerLaw_valid i).1
  have h1 : MeasurePreserving Prod.fst ((buyerMeasure m).prod (sellerMeasure m)) (buyerMeasure m) :=
    measurePreserving_fst
  have h2 : MeasurePreserving (Function.eval i) (buyerMeasure m) (m.buyerLaw i) :=
    measurePreserving_eval _ i
  exact h2.comp h1

theorem AuxM.mp_seller (hm : m.IsValid) (j : S) :
    MeasurePreserving (fun t : Profile B S => t.2 j) (typeMeasure m) (m.sellerLaw j) := by
  haveI := AuxM.buyerMeasure_isProb m hm
  haveI := AuxM.sellerMeasure_isProb m hm
  haveI := fun j => (hm.sellerLaw_valid j).1
  have h1 : MeasurePreserving Prod.snd ((buyerMeasure m).prod (sellerMeasure m)) (sellerMeasure m) :=
    measurePreserving_snd
  have h2 : MeasurePreserving (Function.eval j) (sellerMeasure m) (m.sellerLaw j) :=
    measurePreserving_eval _ j
  exact h2.comp h1

theorem ae_nonneg (hm : m.IsValid) : ∀ᵐ t ∂(typeMeasure m), IsNonnegProfile t := by
  have hb : ∀ i, ∀ᵐ t ∂(typeMeasure m), 0 ≤ t.1 i := by
    intro i
    have : ∀ᵐ x ∂(m.buyerLaw i), 0 ≤ x := by
      rw [ae_iff]
      show m.buyerLaw i {x | ¬ 0 ≤ x} = 0
      simp only [not_le]; exact (hm.buyerLaw_valid i).2.1
    exact (AuxM.mp_buyer m hm i).quasiMeasurePreserving.ae this
  have hs : ∀ j, ∀ᵐ t ∂(typeMeasure m), 0 ≤ t.2 j := by
    intro j
    have : ∀ᵐ x ∂(m.sellerLaw j), 0 ≤ x := by
      rw [ae_iff]
      show m.sellerLaw j {x | ¬ 0 ≤ x} = 0
      simp only [not_le]; exact (hm.sellerLaw_valid j).2.1
    exact (AuxM.mp_seller m hm j).quasiMeasurePreserving.ae this
  filter_upwards [ae_all_iff.2 hb, ae_all_iff.2 hs] with t h1 h2 using ⟨h1, h2⟩

theorem integrable_buyer (hm : m.IsValid) (i : B) :
    Integrable (fun t : Profile B S => t.1 i) (typeMeasure m) :=
  (AuxM.mp_buyer m hm i).integrable_comp_of_integrable (g := fun x : ℝ => x) (hm.buyerLaw_valid i).2.2

theorem integrable_seller (hm : m.IsValid) (j : S) :
    Integrable (fun t : Profile B S => t.2 j) (typeMeasure m) :=
  (AuxM.mp_seller m hm j).integrable_comp_of_integrable (g := fun x : ℝ => x) (hm.sellerLaw_valid j).2.2

/-- The fibres of a tie-broken maximizer with measurable (extended-real) scores are measurable. -/
theorem measurableSet_tbm (hm : m.IsValid) (hrank : IsTieOrder m rank)
    (score : Profile B S → Finset (B × S) → EReal) (hs : ∀ M, Measurable fun t => score t M)
    (M : Finset (B × S)) : MeasurableSet {t | tieBrokenMax m rank (score t) = M} := by
  have key : {t | tieBrokenMax m rank (score t) = M} = {t | M ∈ m.family ∧ ∀ M' ∈ m.family,
      score t M' ≤ score t M ∧ (score t M' = score t M → rank M ≤ rank M')} := by
    ext t; simp only [mem_ofPred_eq]; constructor
    · rintro rfl
      obtain ⟨h1, h2, h3⟩ := Comb.tbm_spec m rank hm hrank (score t)
      exact ⟨h1, fun M' hM' => ⟨h2 M' hM', h3 M' hM'⟩⟩
    · rintro ⟨h1, h2⟩
      exact Comb.tbm_eq_of m rank hm hrank (score t) M h1 (fun M' hM' => (h2 M' hM').1)
        (fun M' hM' => (h2 M' hM').2)
  rw [key]
  by_cases hM : M ∈ m.family
  · simp only [hM, true_and]
    have : {t | ∀ M' ∈ m.family, score t M' ≤ score t M ∧ (score t M' = score t M → rank M ≤ rank M')}
        = ⋂ M' ∈ m.family, ({t | score t M' ≤ score t M} ∩
          ({t | score t M' ≤ score t M ∧ score t M ≤ score t M'}ᶜ ∪ {_t | rank M ≤ rank M'})) := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff]
      constructor
      · intro h M' hM'
        refine ⟨(h M' hM').1, ?_⟩
        by_cases hr : rank M ≤ rank M'
        · exact Or.inr hr
        · left; rintro ⟨a, b⟩; exact hr ((h M' hM').2 (le_antisymm a b))
      · intro h M' hM'
        refine ⟨(h M' hM').1, fun heq => ?_⟩
        rcases (h M' hM').2 with h' | h'
        · exact absurd ⟨heq.le, heq.ge⟩ h'
        · exact h'
    rw [this]
    refine Finset.measurableSet_biInter _ fun M' _ => ?_
    exact (measurableSet_le (hs M') (hs M)).inter
      (((measurableSet_le (hs M') (hs M)).inter (measurableSet_le (hs M) (hs M'))).compl.union
        (MeasurableSet.const _))
  · simp [hM]

theorem AuxM.measurable_gft (M : Finset (B × S)) : Measurable fun t : Profile B S => gft M t := by
  unfold gft
  exact Finset.measurable_sum M fun e _ =>
    ((measurable_pi_apply e.1).comp measurable_fst).sub ((measurable_pi_apply e.2).comp measurable_snd)

theorem AuxM.measurable_ereal_sub {α : Type*} [MeasurableSpace α] {f g : α → EReal}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x - g x := by
  simp_rw [sub_eq_add_neg]; exact hf.add (continuous_neg.measurable.comp hg)

theorem measurableSet_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) (M : Finset (B × S)) :
    MeasurableSet {t | firstBest m rank t = M} :=
  measurableSet_tbm m rank hm hrank (fun t M => ((gft M t : ℝ) : EReal))
    (fun M => (AuxM.measurable_gft M).coe_real_ereal) M

/-- A function of the profile that is measurable on each fibre of a family-valued allocation with
measurable fibres. -/
theorem measurable_of_alloc (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (f : Finset (B × S) → Profile B S → ℝ)
    (hf : ∀ M, Measurable (f M)) : Measurable fun t => f (alloc t) t := by
  intro U hU
  have : (fun t => f (alloc t) t) ⁻¹' U = ⋃ M : Finset (B × S), {t | alloc t = M} ∩ (f M) ⁻¹' U := by
    ext t; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
  rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (hf M hU)

theorem integrable_gft_alloc (hm : m.IsValid) (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (hfam : ∀ t, alloc t ∈ m.family) :
    Integrable (fun t => gft (alloc t) t) (typeMeasure m) := by
  have hg : Integrable (fun t : Profile B S => ∑ e ∈ m.edges, (|t.1 e.1| + |t.2 e.2|))
      (typeMeasure m) :=
    integrable_finsetSum _ fun e _ => (integrable_buyer m hm e.1).abs.add (integrable_seller m hm e.2).abs
  refine hg.mono' (measurable_of_alloc alloc halloc (fun M t => gft M t)
    AuxM.measurable_gft).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  unfold gft
  calc |∑ e ∈ alloc t, (t.1 e.1 - t.2 e.2)| ≤ ∑ e ∈ alloc t, |t.1 e.1 - t.2 e.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ alloc t, (|t.1 e.1| + |t.2 e.2|) := Finset.sum_le_sum fun e _ => abs_sub _ _
    _ ≤ ∑ e ∈ m.edges, (|t.1 e.1| + |t.2 e.2|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Comb.family_subset_edges m hm (hfam t))
          (fun e _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem integrable_gft_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) :
    Integrable (fun t => gft (firstBest m rank t) t) (typeMeasure m) :=
  integrable_gft_alloc m hm _ (measurableSet_firstBest m rank hm hrank)
    (fun t => (Comb.tbm_spec m rank hm hrank _).1)

theorem AuxM.updateBuyer_self (t : Profile B S) (i : B) : updateBuyer t i (t.1 i) = t := by
  simp [updateBuyer]

theorem AuxM.updateSeller_self (t : Profile B S) (j : S) : updateSeller t j (t.2 j) = t := by
  simp [updateSeller]

theorem AuxM.measurableSet_matched_buyer (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (i : B) (q : ℝ) :
    MeasurableSet {t : Profile B S | buyerMatched (alloc (updateBuyer t i q)) i} := by
  have h0 : MeasurableSet {t : Profile B S | buyerMatched (alloc t) i} := by
    have : {t : Profile B S | buyerMatched (alloc t) i} =
        ⋃ M : Finset (B × S), {t | alloc t = M} ∩ {_t | buyerMatched M i} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
    rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (MeasurableSet.const _)
  have hu : Measurable fun t : Profile B S => updateBuyer t i q :=
    (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  exact hu h0

theorem AuxM.measurableSet_matched_seller (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (j : S) (q : ℝ) :
    MeasurableSet {t : Profile B S | sellerMatched (alloc (updateSeller t j q)) j} := by
  have h0 : MeasurableSet {t : Profile B S | sellerMatched (alloc t) j} := by
    have : {t : Profile B S | sellerMatched (alloc t) j} =
        ⋃ M : Finset (B × S), {t | alloc t = M} ∩ {_t | sellerMatched M j} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
    rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (MeasurableSet.const _)
  have hu : Measurable fun t : Profile B S => updateSeller t j q :=
    measurable_fst.prodMk (measurable_update_left.comp measurable_snd)
  exact hu h0

theorem AuxM.measurableSet_matched0_seller (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (j : S) :
    MeasurableSet {t : Profile B S | sellerMatched (alloc t) j} := by
  have : {t : Profile B S | sellerMatched (alloc t) j} =
      ⋃ M : Finset (B × S), {t | alloc t = M} ∩ {_t | sellerMatched M j} := by
    ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
  rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (MeasurableSet.const _)

theorem AuxM.updateBuyer_idem (t : Profile B S) (i : B) (x y : ℝ) :
    updateBuyer (updateBuyer t i x) i y = updateBuyer t i y := by
  simp [updateBuyer]

theorem AuxM.updateSeller_idem (t : Profile B S) (j : S) (x y : ℝ) :
    updateSeller (updateSeller t j x) j y = updateSeller t j y := by
  simp [updateSeller]

theorem AuxM.integrable_of_bounds (hm : m.IsValid) (f : Profile B S → ℝ) (hf : Measurable f)
    (g : Profile B S → ℝ) (hg : Integrable g (typeMeasure m))
    (hb : ∀ t, IsNonnegProfile t → 0 ≤ f t ∧ f t ≤ g t) : Integrable f (typeMeasure m) := by
  refine hg.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg m hm] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hb t ht).1]; exact (hb t ht).2

theorem AuxM.integrable_sum_buyer (hm : m.IsValid) :
    Integrable (fun t : Profile B S => ∑ i, t.1 i) (typeMeasure m) :=
  integrable_finsetSum _ fun i _ => integrable_buyer m hm i

end MatchingGFT.TightE.Meas


open MeasureTheory Set

namespace MatchingGFT.TightE.WBB.AuxW

theorem mp_update {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hmeas : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨v, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have : (fun j => μ j (Function.update s i Set.univ j)) =
      Function.update (fun j => μ j (s j)) i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ
    (fun j => μ j (s j)) (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, mul_comm, one_mul]

theorem integral_update {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (f : (ι → ℝ) → ℝ)
    (hf : Integrable f (Measure.pi μ)) :
    ∫ v, f v ∂Measure.pi μ = ∫ v, ∫ x, f (Function.update v i x) ∂μ i ∂Measure.pi μ := by
  have hmp := mp_update μ i
  have hf' : Integrable (fun p : (ι → ℝ) × ℝ => f (Function.update p.1 i p.2))
      ((Measure.pi μ).prod (μ i)) := by
    have := hf
    rw [← hmp.map_eq] at this
    exact this.comp_measurable hmp.measurable
  rw [← integral_prod _ hf']
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable]
  rw [hmp.map_eq]; exact hf.aestronglyMeasurable


variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem buyer_split (m : Market B S) (hm : m.IsValid) (i : B) (h : Profile B S → ℝ)
    (hh : Integrable h (typeMeasure m))
    (hin : ∀ t : Profile B S, 0 ≤ ∫ x, h (updateBuyer t i x) ∂m.buyerLaw i) :
    0 ≤ ∫ t, h t ∂typeMeasure m := by
  haveI : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  haveI : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  unfold typeMeasure buyerMeasure sellerMeasure at *
  rw [integral_prod_symm h hh]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh.prod_left_ae] with c hc
  rw [integral_update m.buyerLaw i (fun v => h (v, c)) hc]
  exact integral_nonneg fun v => hin (v, c)

theorem seller_split (m : Market B S) (hm : m.IsValid) (j : S) (h : Profile B S → ℝ)
    (hh : Integrable h (typeMeasure m))
    (hin : ∀ t : Profile B S, 0 ≤ ∫ x, h (updateSeller t j x) ∂m.sellerLaw j) :
    0 ≤ ∫ t, h t ∂typeMeasure m := by
  haveI : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  haveI : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  unfold typeMeasure buyerMeasure sellerMeasure at *
  rw [integral_prod h hh]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh.prod_right_ae] with v hv
  rw [integral_update m.sellerLaw j (fun c => h (v, c)) hv]
  exact integral_nonneg fun c => hin (v, c)



theorem toReal_between {a : EReal} {c v : ℝ} (h1 : (c : EReal) ≤ a) (h2 : a ≤ (v : EReal)) :
    c ≤ a.toReal ∧ a.toReal ≤ v := by
  induction a using EReal.rec with
  | bot => simp at h1
  | coe x => simp_all [EReal.coe_le_coe_iff]
  | top => simp at h2

theorem updateBuyer_idem (t : Profile B S) (i : B) (x y : ℝ) :
    updateBuyer (updateBuyer t i x) i y = updateBuyer t i y := by
  simp [updateBuyer]

theorem updateSeller_idem (t : Profile B S) (j : S) (x y : ℝ) :
    updateSeller (updateSeller t j x) j y = updateSeller t j y := by
  simp [updateSeller]

theorem updateBuyer_self (t : Profile B S) (i : B) : updateBuyer t i (t.1 i) = t := by
  simp [updateBuyer]

theorem updateSeller_self (t : Profile B S) (j : S) : updateSeller t j (t.2 j) = t := by
  simp [updateSeller]

/-- Sum over sellers of a quantity vanishing on unmatched sellers equals the sum over edges. -/
theorem sum_sellers (m : Market B S) (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family)
    (f : S → ℝ) (hf : ∀ j, ¬ sellerMatched M j → f j = 0) : ∑ j, f j = ∑ e ∈ M, f e.2 := by
  have hinj : Set.InjOn Prod.snd (M : Set (B × S)) := fun e he e' he' h =>
    (Comb.family_unique m hm hM).2 e he e' he' h
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_
  rintro ⟨e, he, rfl⟩
  exact hj (Finset.mem_image_of_mem _ he)

theorem sum_buyers (m : Market B S) (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family)
    (f : B → ℝ) (hf : ∀ i, ¬ buyerMatched M i → f i = 0) : ∑ i, f i = ∑ e ∈ M, f e.1 := by
  have hinj : Set.InjOn Prod.fst (M : Set (B × S)) := fun e he e' he' h =>
    (Comb.family_unique m hm hM).1 e he e' he' h
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
  rintro ⟨e, he, rfl⟩
  exact hi (Finset.mem_image_of_mem _ he)

open Classical in
open Classical in
theorem ae_nonneg_law {F : Measure ℝ} (hF : IsTypeLaw F) : ∀ᵐ x ∂F, 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hF.2.1

end MatchingGFT.TightE.WBB.AuxW

namespace MatchingGFT.TightE.WBB

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

end MatchingGFT.TightE.WBB


open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace MatchingGFT.TightE.Decomp

namespace AuxD

instance unif_isProb : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem update_mp {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h i⟩
      by_cases hk : k = i
      · subst hk; simp
      · simpa [Function.update_of_ne hk] using h k
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simpa using h2
      · simpa [Function.update_of_ne hk] using h1 k
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => μ k (s k)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem swap4_mp {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun x : (α × β) × (γ × δ) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have f1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have f2 := (MeasurePreserving.id μa).prod
    ((measurePreserving_prodAssoc μb μc μd).symm MeasurableEquiv.prodAssoc)
  have f3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have f4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have f5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm MeasurableEquiv.prodAssoc
  have := f5.comp (f4.comp (f3.comp (f2.comp f1)))
  convert this using 1
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl


variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem T_mp (i : B) (j : S) :
    MeasurePreserving
      (fun x : Profile B S × (ℝ × ℝ) => (Function.update x.1.1 i x.2.1, Function.update x.1.2 j x.2.2))
      ((rankMeasure B S).prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))
      (rankMeasure B S) :=
  ((update_mp (fun _ : B => volume.restrict (Ioo (0 : ℝ) 1)) i).prod
    (update_mp (fun _ : S => volume.restrict (Ioo (0 : ℝ) 1)) j)).comp (swap4_mp _ _ _ _)

theorem rankProfile_update (m : Market B S) (ω : Profile B S) (i : B) (j : S) (x y : ℝ) :
    rankProfile m (Function.update ω.1 i x, Function.update ω.2 j y) =
      updateSeller (updateBuyer (rankProfile m ω) i (buyerQuantile (m.buyerLaw i) x)) j
        (sellerQuantile (m.sellerLaw j) y) := by
  ext k
  · simp only [rankProfile, updateSeller, updateBuyer]
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  · simp only [rankProfile, updateSeller, updateBuyer]
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]

theorem measurable_rankProfile (m : Market B S) : Measurable (rankProfile m) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_lambda _ fun k =>
      (Bridge.measurable_buyerQuantile _).comp ((measurable_pi_apply k).comp measurable_fst)
  · exact measurable_pi_lambda _ fun k =>
      (Bridge.measurable_sellerQuantile _).comp ((measurable_pi_apply k).comp measurable_snd)

theorem measurableSet_mem_firstBest (m : Market B S) (rank : Finset (B × S) → ℕ) (hm : m.IsValid)
    (hrank : IsTieOrder m rank) (e : B × S) :
    MeasurableSet {t : Profile B S | e ∈ firstBest m rank t} := by
  have : {t : Profile B S | e ∈ firstBest m rank t} =
      ⋃ M : Finset (B × S), ⋃ (_ : e ∈ M), {t | firstBest m rank t = M} := by
    ext t; simp
  rw [this]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun _ =>
    Meas.measurableSet_firstBest m rank hm hrank M

end AuxD

open AuxD

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
variable (m : Market B S) (rank : Finset (B × S) → ℕ)

instance rankMeasure_isProb : IsProbabilityMeasure (rankMeasure B S) := by
  unfold rankMeasure; infer_instance

theorem typeMeasure_eq_map (hm : m.IsValid) :
    typeMeasure m = (rankMeasure B S).map (rankProfile m) := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  have hB : (Measure.pi fun _ : B => volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun x k => buyerQuantile (m.buyerLaw k) (x k)) = Measure.pi m.buyerLaw := by
    have : ∀ k, SigmaFinite ((volume.restrict (Ioo (0 : ℝ) 1)).map
        (buyerQuantile (m.buyerLaw k))) :=
      fun k => by rw [Bridge.map_buyerQuantile]; infer_instance
    rw [Measure.pi_map_pi (f := fun k => buyerQuantile (m.buyerLaw k))
      (fun k => (Bridge.measurable_buyerQuantile _).aemeasurable)]
    congr 1; funext k; exact Bridge.map_buyerQuantile _
  have hS : (Measure.pi fun _ : S => volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun x k => sellerQuantile (m.sellerLaw k) (x k)) = Measure.pi m.sellerLaw := by
    have : ∀ k, SigmaFinite ((volume.restrict (Ioo (0 : ℝ) 1)).map
        (sellerQuantile (m.sellerLaw k))) :=
      fun k => by rw [Bridge.map_sellerQuantile]; infer_instance
    rw [Measure.pi_map_pi (f := fun k => sellerQuantile (m.sellerLaw k))
      (fun k => (Bridge.measurable_sellerQuantile _).aemeasurable)]
    congr 1; funext k; exact Bridge.map_sellerQuantile _
  unfold typeMeasure buyerMeasure sellerMeasure rankMeasure
  have hf : Measurable (fun x : B → ℝ => fun k => buyerQuantile (m.buyerLaw k) (x k)) :=
    measurable_pi_lambda _ fun k =>
      (Bridge.measurable_buyerQuantile _).comp (measurable_pi_apply k)
  have hg : Measurable (fun x : S → ℝ => fun k => sellerQuantile (m.sellerLaw k) (x k)) :=
    measurable_pi_lambda _ fun k =>
      (Bridge.measurable_sellerQuantile _).comp (measurable_pi_apply k)
  rw [← hB, ← hS, Measure.map_prod_map _ _ hf hg]
  rfl

theorem region_integral (hm : m.IsValid) (hrank : IsTieOrder m rank) (e : B × S) (he : e ∈ m.edges)
    (h : ℝ → ℝ → ℝ) (hmeas : Measurable (Function.uncurry h))
    (hbound : ∀ v c, |h v c| ≤ |v| + |c|) :
    Integrable (fun ω => ∫ p in edgeRegion m rank e ω,
      h (buyerQuantile (m.buyerLaw e.1) p.1) (sellerQuantile (m.sellerLaw e.2) p.2))
      (rankMeasure B S) ∧
    ∫ ω, (∫ p in edgeRegion m rank e ω,
      h (buyerQuantile (m.buyerLaw e.1) p.1) (sellerQuantile (m.sellerLaw e.2) p.2))
      ∂rankMeasure B S =
    ∫ t, (if e ∈ firstBest m rank t then h (t.1 e.1) (t.2 e.2) else 0) ∂typeMeasure m := by
  let H : ℝ × ℝ → ℝ := fun p =>
    h (buyerQuantile (m.buyerLaw e.1) p.1) (sellerQuantile (m.sellerLaw e.2) p.2)
  let E : Set (Profile B S) := {ω | e ∈ firstBest m rank (rankProfile m ω)}
  have hE : MeasurableSet E :=
    (measurable_rankProfile m) (measurableSet_mem_firstBest m rank hm hrank e)
  let G : Set (Profile B S) := {ω | ω.1 e.1 ∈ Ioo (0 : ℝ) 1 ∧ ω.2 e.2 ∈ Ioo (0 : ℝ) 1} ∩ E
  have hG : MeasurableSet G := by
    refine MeasurableSet.inter ?_ hE
    exact (measurableSet_Ioo.preimage ((measurable_pi_apply e.1).comp measurable_fst)).inter
      (measurableSet_Ioo.preimage ((measurable_pi_apply e.2).comp measurable_snd))
  let f : Profile B S → ℝ := fun ω => H (ω.1 e.1, ω.2 e.2)
  have hf : Measurable f := hmeas.comp
    (((Bridge.measurable_buyerQuantile _).comp ((measurable_pi_apply e.1).comp measurable_fst)).prodMk
      ((Bridge.measurable_sellerQuantile _).comp ((measurable_pi_apply e.2).comp measurable_snd)))
  let g : Profile B S → ℝ := G.indicator f
  have hgm : Measurable g := hf.indicator hG
  let T := fun x : Profile B S × (ℝ × ℝ) =>
    (Function.update x.1.1 e.1 x.2.1, Function.update x.1.2 e.2 x.2.2)
  have hT : MeasurePreserving T _ _ := T_mp (B := B) (S := S) e.1 e.2
  have h1 : ∀ ω p, g (T (ω, p)) = (edgeRegion m rank e ω).indicator H p := by
    intro ω p
    simp only [g, G, E, T, f, H, Set.indicator, edgeRegion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Function.update_self, rankProfile_update, Set.mem_prod]
  have hD : ∀ ω, MeasurableSet (edgeRegion m rank e ω) := by
    intro ω
    have : edgeRegion m rank e ω = (Ioo 0 1 ×ˢ Ioo 0 1) ∩ (fun p => T (ω, p)) ⁻¹' E := by
      ext p; simp [edgeRegion, E, T, rankProfile_update]
    rw [this]
    exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
      ((hT.measurable.comp measurable_prodMk_left) hE)
  have h2 : ∀ ω, ∫ p in edgeRegion m rank e ω, H p =
      ∫ p, g (T (ω, p)) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    intro ω
    simp only [h1]
    rw [integral_indicator (hD ω)]
    congr 1
    rw [Measure.prod_restrict, Measure.restrict_restrict' (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_eq_left.2 (fun p hp => hp.1)]
    rfl
  have hbd : Integrable (fun ω : Profile B S =>
      |buyerQuantile (m.buyerLaw e.1) (ω.1 e.1)| + |sellerQuantile (m.sellerLaw e.2) (ω.2 e.2)|)
      (rankMeasure B S) := by
    have i1 := Meas.integrable_buyer m hm e.1
    have i2 := Meas.integrable_seller m hm e.2
    rw [typeMeasure_eq_map m hm] at i1 i2
    have j1 := (integrable_map_measure
      ((measurable_pi_apply e.1).comp measurable_fst).aestronglyMeasurable
      (measurable_rankProfile m).aemeasurable).1 i1
    have j2 := (integrable_map_measure
      ((measurable_pi_apply e.2).comp measurable_snd).aestronglyMeasurable
      (measurable_rankProfile m).aemeasurable).1 i2
    exact j1.abs.add j2.abs
  have hfint : Integrable f (rankMeasure B S) :=
    Integrable.mono' hbd hf.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, f, H] using hbound _ _)
  have hgint : Integrable g (rankMeasure B S) := hfint.indicator hG
  have hgT : Integrable (g ∘ T) _ := (hT.integrable_comp hgm.aestronglyMeasurable).2 hgint
  have hfun : (fun ω => ∫ p in edgeRegion m rank e ω, H p) =
      fun ω => ∫ p, (g ∘ T) (ω, p)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    funext h2
  have hmapI := integral_map (μ := (rankMeasure B S).prod
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))
    hT.measurable.aemeasurable hgm.aestronglyMeasurable
  rw [hT.map_eq] at hmapI
  refine ⟨?_, ?_⟩
  · show Integrable (fun ω => ∫ p in edgeRegion m rank e ω, H p) _
    rw [hfun]; exact hgT.integral_prod_left
  · show ∫ ω, (∫ p in edgeRegion m rank e ω, H p) ∂_ = _
    rw [hfun, ← integral_prod _ hgT]
    simp only [Function.comp]
    rw [← hmapI]
    -- RHS
    have hh : Measurable fun t : Profile B S => h (t.1 e.1) (t.2 e.2) :=
      Measurable.comp (g := Function.uncurry h) (f := fun t : Profile B S => (t.1 e.1, t.2 e.2))
        hmeas (((measurable_pi_apply e.1).comp measurable_fst).prodMk
          ((measurable_pi_apply e.2).comp measurable_snd))
    have hFm : Measurable fun t : Profile B S =>
        (if e ∈ firstBest m rank t then h (t.1 e.1) (t.2 e.2) else 0) :=
      Measurable.ite (measurableSet_mem_firstBest m rank hm hrank e) hh measurable_const
    rw [typeMeasure_eq_map m hm, integral_map (measurable_rankProfile m).aemeasurable
      hFm.aestronglyMeasurable]
    have hi : ∀ᵐ ω ∂(rankMeasure B S), ω.1 e.1 ∈ Ioo (0 : ℝ) 1 :=
      ((measurePreserving_eval (fun _ : B => volume.restrict (Ioo (0 : ℝ) 1)) e.1).comp
        measurePreserving_fst).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
    have hj : ∀ᵐ ω ∂(rankMeasure B S), ω.2 e.2 ∈ Ioo (0 : ℝ) 1 :=
      ((measurePreserving_eval (fun _ : S => volume.restrict (Ioo (0 : ℝ) 1)) e.2).comp
        measurePreserving_snd).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
    refine integral_congr_ae ?_
    filter_upwards [hi, hj] with ω hωi hωj
    obtain ⟨a1, a2⟩ := hωi
    obtain ⟨b1, b2⟩ := hωj
    simp only [g, G, E, f, H, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo,
      a1, a2, b1, b2, rankProfile, and_self, true_and]
    split_ifs with hc <;> simp [hc]

theorem measurableSet_edgeRegion (hm : m.IsValid) (hrank : IsTieOrder m rank) (e : B × S)
    (ω : Profile B S) : MeasurableSet (edgeRegion m rank e ω) := by
  have hE : MeasurableSet {ω : Profile B S | e ∈ firstBest m rank (rankProfile m ω)} :=
    (measurable_rankProfile m) (measurableSet_mem_firstBest m rank hm hrank e)
  have hT : Measurable fun p : ℝ × ℝ => (Function.update ω.1 e.1 p.1, Function.update ω.2 e.2 p.2) :=
    (T_mp (B := B) (S := S) e.1 e.2).measurable.comp measurable_prodMk_left
  have : edgeRegion m rank e ω = (Ioo 0 1 ×ˢ Ioo 0 1) ∩
      (fun p : ℝ × ℝ => (Function.update ω.1 e.1 p.1, Function.update ω.2 e.2 p.2)) ⁻¹'
        {ω : Profile B S | e ∈ firstBest m rank (rankProfile m ω)} := by
    ext p; simp [edgeRegion, rankProfile_update]
  rw [this]
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter (hT hE)

end MatchingGFT.TightE.Decomp


