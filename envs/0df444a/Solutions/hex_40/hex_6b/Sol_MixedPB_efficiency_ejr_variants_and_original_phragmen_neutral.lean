-- Prove2me | solution 1 for MixedPB.efficiency_ejr_variants_and_original_phragmen_neutral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:18:39.004513+00:00
-- url     : https://prove2.me/submissions/8f469e5b-e0fe-4d84-99c5-77ca08f52bec

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal

set_option autoImplicit false

open MixedPB

namespace AxNeutral

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma mem_map (σ : P ≃ P) (S : Finset P) (p : P) : σ p ∈ S.map σ.toEmbedding ↔ p ∈ S := by
  simp

lemma map_insert (σ : P ≃ P) (S : Finset P) (p : P) :
    (insert p S).map σ.toEmbedding = insert (σ p) (S.map σ.toEmbedding) := by
  simp [Finset.map_insert]

lemma ex_map (σ : P ≃ P) (S' : Finset P) : ∃ S : Finset P, S' = S.map σ.toEmbedding :=
  ⟨S'.map σ.symm.toEmbedding, by ext q; simp⟩

section
variable (I I' : Instance n P) (σ : P ≃ P)
  (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p)
include happ hcost

omit hcost in
lemma supp (p : P) : supporters I' (σ p) = supporters I p := by
  unfold supporters; simp [happ]

omit happ in
lemma cs (S : Finset P) : costSet I' (S.map σ.toEmbedding) = costSet I S := by
  unfold costSet; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ => hcost p

lemma csat (i : Fin n) (S : Finset P) :
    costSatisfaction I' i (S.map σ.toEmbedding) = costSatisfaction I i S := by
  unfold costSatisfaction
  rw [happ, ← Finset.map_inter, cs I I' σ hcost]

lemma welf (S : Finset P) : welfare I' (S.map σ.toEmbedding) = welfare I S := by
  unfold welfare; simp only [csat I I' σ happ hcost]

omit hcost in
lemma common (N' : Finset (Fin n)) :
    commonApproved I' N' = (commonApproved I N').map σ.toEmbedding := by
  ext q
  obtain ⟨r, rfl⟩ := σ.surjective q
  simp [commonApproved, happ]

lemma coh (hbud : I'.budget = I.budget) (α : ℝ) (N' : Finset (Fin n)) (T : Finset P) :
    IsCohesive I' α N' (T.map σ.toEmbedding) ↔ IsCohesive I α N' T := by
  unfold IsCohesive
  rw [common I I' σ happ, Finset.map_subset_map, cs I I' σ hcost, hbud]

lemma eff_fwd (B : ℝ) (T : Finset P) (h : EfficientUpToOne I B T) :
    EfficientUpToOne I' B (T.map σ.toEmbedding) := by
  unfold EfficientUpToOne at h ⊢
  rcases h with h | ⟨p, hp, h⟩
  · left; intro Q' hQ'
    obtain ⟨Q, rfl⟩ := ex_map σ Q'
    unfold FeasibleAt at hQ'
    rw [cs I I' σ hcost] at hQ'
    rw [welf I I' σ happ hcost, welf I I' σ happ hcost]; exact h Q hQ'
  · right; refine ⟨σ p, by rwa [mem_map σ], fun Q' hQ' => ?_⟩
    obtain ⟨Q, rfl⟩ := ex_map σ Q'
    unfold FeasibleAt at hQ'
    rw [cs I I' σ hcost] at hQ'
    rw [← map_insert σ, welf I I' σ happ hcost, welf I I' σ happ hcost]; exact h Q hQ'

lemma ejrk_plus_fwd (hbud : I'.budget = I.budget) (α : ℝ) (k : ℕ) (T : Finset P)
    (h : EJRPlusK I α k T) : EJRPlusK I' α k (T.map σ.toEmbedding) := by
  intro N' hN' Q' hQ' hk
  obtain ⟨Q, rfl⟩ := ex_map σ Q'
  rw [common I I' σ happ, ← Finset.map_sdiff, Finset.map_subset_map] at hQ'
  rw [Finset.card_map] at hk
  obtain ⟨i, hi, hlt⟩ := h N' hN' Q hQ' hk
  exact ⟨i, hi, by rw [hbud, csat I I' σ happ hcost, cs I I' σ hcost]; exact hlt⟩

lemma ejr_fwd (hbud : I'.budget = I.budget) (α : ℝ) (Ps : Finset P) (h : EJR I α Ps) :
    EJR I' α (Ps.map σ.toEmbedding) := by
  intro N' T' hc
  obtain ⟨T, rfl⟩ := ex_map σ T'
  rw [coh I I' σ happ hcost hbud] at hc
  rcases h N' T hc with h1 | ⟨i, hi, hle⟩
  · exact Or.inl (Finset.map_subset_map.2 h1)
  · exact Or.inr ⟨i, hi, by rw [cs I I' σ hcost, csat I I' σ happ hcost]; exact hle⟩

lemma ejr1_fwd (hbud : I'.budget = I.budget) (α : ℝ) (Ps : Finset P) (h : EJR1 I α Ps) :
    EJR1 I' α (Ps.map σ.toEmbedding) := by
  intro N' T' hc
  obtain ⟨T, rfl⟩ := ex_map σ T'
  rw [coh I I' σ happ hcost hbud] at hc
  rcases h N' T hc with h1 | ⟨i, hi, p, hp, hlt⟩
  · exact Or.inl (Finset.map_subset_map.2 h1)
  · refine Or.inr ⟨i, hi, σ p, ?_, ?_⟩
    · rw [happ, ← Finset.map_sdiff, mem_map σ]; exact hp
    · rw [cs I I' σ hcost, csat I I' σ happ hcost, hcost]; exact hlt

lemma ejrk_fwd (hbud : I'.budget = I.budget) (α : ℝ) (k : ℕ) (Ps : Finset P)
    (h : EJRk I α k Ps) : EJRk I' α k (Ps.map σ.toEmbedding) := by
  intro N' T' hc
  obtain ⟨T, rfl⟩ := ex_map σ T'
  rw [coh I I' σ happ hcost hbud] at hc
  rcases h N' T hc with h1 | ⟨i, hi, Q, hQ, hk, hlt⟩
  · left; rw [← Finset.map_inter, Finset.card_map, Finset.card_map]; exact h1
  · refine Or.inr ⟨i, hi, Q.map σ.toEmbedding, ?_, by rw [Finset.card_map]; exact hk, ?_⟩
    · rw [happ, ← Finset.map_sdiff, Finset.map_subset_map]; exact hQ
    · rw [cs I I' σ hcost, cs I I' σ hcost, csat I I' σ happ hcost]; exact hlt

lemma aff (B : ℝ) (S : Finset P) (p : P) :
    AffordableAt I' B (S.map σ.toEmbedding) (σ p) ↔ AffordableAt I B S p := by
  unfold AffordableAt
  rw [mem_map σ, cs I I' σ hcost, hcost]

lemma aff' (B : ℝ) (S : Finset P) (q : P) :
    AffordableAt I' B (S.map σ.toEmbedding) q ↔ AffordableAt I B S (σ.symm q) := by
  rw [← aff I I' σ happ hcost]; simp

lemma exh (B : ℝ) (S : Finset P) :
    ExhaustiveAt I' B (S.map σ.toEmbedding) ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt
  constructor
  · intro h p hp
    have := h (σ p) (by rwa [mem_map σ])
    rwa [cs I I' σ hcost, hcost] at this
  · intro h q hq
    have hq' : σ.symm q ∉ S := by rw [← mem_map σ S]; simpa using hq
    have := h _ hq'
    rw [← cs I I' σ hcost, ← hcost] at this
    simpa using this

lemma orig_fwd (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenOrigRun I B ℓ S ℓf T) :
    SeqPhragmenOrigRun I' B ℓ (S.map σ.toEmbedding) ℓf (T.map σ.toEmbedding) := by
  induction h with
  | stop ℓ S hstop =>
      refine SeqPhragmenOrigRun.stop _ _ ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' σ happ hcost B S).2 h)
      · right; intro q hq
        have := h _ ((aff' I I' σ happ hcost B S q).1 hq)
        rw [← supp I I' σ happ] at this; simpa using this
  | step ℓ S ℓf T p t haff ht hmin _ ih =>
      refine SeqPhragmenOrigRun.step _ _ _ _ (σ p) t ((aff I I' σ happ hcost B S p).2 haff)
        ?_ ?_ ?_
      · unfold phragmenEarnedOrig at ht ⊢; rw [supp I I' σ happ, hcost]; exact ht
      · intro q hq u hu
        have := hmin _ ((aff' I I' σ happ hcost B S q).1 hq) u hu
        unfold phragmenEarnedOrig at this ⊢
        rw [← supp I I' σ happ, ← hcost] at this; simpa using this
      · have e : phragmenUpdateOrig I' ℓ (σ p) t = phragmenUpdateOrig I ℓ p t := by
          unfold phragmenUpdateOrig; rw [supp I I' σ happ]
        rw [e, ← map_insert σ]; exact ih

end

end AxNeutral

open AxNeutral in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (T : Finset P) :
    (∀ B : ℝ, EfficientUpToOne I B T → EfficientUpToOne I' B (T.map σ.toEmbedding)) ∧
    (∀ (B : ℝ) (ℓ ℓf : Fin n → ℝ) (P₀ : Finset P), SeqPhragmenOrigRun I B ℓ P₀ ℓf T →
      SeqPhragmenOrigRun I' B ℓ (P₀.map σ.toEmbedding) ℓf (T.map σ.toEmbedding)) ∧
    (I'.budget = I.budget → ∀ (α : ℝ) (k : ℕ),
      (EJRPlusK I α k T → EJRPlusK I' α k (T.map σ.toEmbedding)) ∧
      (EJR I α T → EJR I' α (T.map σ.toEmbedding)) ∧
      (EJR1 I α T → EJR1 I' α (T.map σ.toEmbedding)) ∧
      (EJRk I α k T → EJRk I' α k (T.map σ.toEmbedding))) :=
  ⟨fun B => eff_fwd I I' σ happ hcost B T,
    fun B ℓ ℓf P₀ h => orig_fwd I I' σ happ hcost B ℓ P₀ ℓf T h,
    fun hbud α k => ⟨ejrk_plus_fwd I I' σ happ hcost hbud α k T,
      ejr_fwd I I' σ happ hcost hbud α T, ejr1_fwd I I' σ happ hcost hbud α T,
      ejrk_fwd I I' σ happ hcost hbud α k T⟩⟩
