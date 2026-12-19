-- Prove2me | solution 1 for MixedPB.seq_phragmen_bos_ejr_plus_invariant_under_change_of_currency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:46:41.494477+00:00
-- url     : https://prove2.me/submissions/c7809761-37d8-4e57-ac49-7051f43a1a9b

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

open MixedPB

namespace Currency2

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

section
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
  (hcost : ∀ p, I'.cost p = s * I.cost p)
include hs happ hcost

lemma supp (p : P) : supporters I' p = supporters I p := by
  unfold supporters; rw [happ]

lemma cs (S : Finset P) : costSet I' S = s * costSet I S := by
  unfold costSet; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hcost p

lemma aff (B : ℝ) (S : Finset P) (p : P) :
    AffordableAt I' (s * B) S p ↔ AffordableAt I B S p := by
  unfold AffordableAt
  rw [cs I I' s hs happ hcost, hcost, ← mul_add, mul_le_mul_iff_of_pos_left hs]

lemma exh (B : ℝ) (S : Finset P) : ExhaustiveAt I' (s * B) S ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt
  simp only [cs I I' s hs happ hcost, hcost, ← mul_add, mul_lt_mul_iff_of_pos_left hs]

lemma earned (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenEarned I' (fun i => s * ℓ i) p (s * t) = s * phragmenEarned I ℓ p t := by
  unfold phragmenEarned
  rw [supp I I' s hs happ hcost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, mul_max_of_nonneg _ _ hs.le, mul_zero]

lemma update (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    phragmenUpdate I' (fun i => s * ℓ i) p (s * t) = fun i => s * phragmenUpdate I ℓ p t i := by
  unfold phragmenUpdate
  funext i
  rw [supp I I' s hs happ hcost]
  split_ifs
  · rw [mul_max_of_nonneg _ _ hs.le]
  · rfl

lemma phrag_fwd (B : ℝ) (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    SeqPhragmenRun I' (s * B) (fun i => s * ℓ i) S (fun i => s * ℓf i) T := by
  induction h with
  | stop ℓ S hstop =>
      refine SeqPhragmenRun.stop _ S ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' s hs happ hcost B S).2 h)
      · right; intro q hq
        rw [supp I I' s hs happ hcost]; exact h q ((aff I I' s hs happ hcost B S q).1 hq)
  | step ℓ S ℓf T p t haff ht hmin _ ih =>
      refine SeqPhragmenRun.step _ S _ T p (s * t) ((aff I I' s hs happ hcost B S p).2 haff)
        ?_ ?_ ?_
      · rw [earned I I' s hs happ hcost, ht, hcost]
      · intro q hq u hu
        have hu' : u / s < t := by rw [div_lt_iff₀ hs]; linarith
        have := hmin q ((aff I I' s hs happ hcost B S q).1 hq) (u / s) hu'
        have e := earned I I' s hs happ hcost ℓ q (u / s)
        rw [mul_div_cancel₀ u hs.ne'] at e
        rw [e, hcost]
        exact mul_lt_mul_of_pos_left this hs
      · rw [update I I' s hs happ hcost]; exact ih

lemma bosaff (b : Fin n → ℝ) (p : P) (α ρ : ℝ) :
    BOSAffordable I' (fun i => s * b i) p α ρ ↔ BOSAffordable I b p α ρ := by
  unfold BOSAffordable
  have h : ∀ i, min (s * b i) (α * ρ * (s * I.cost p)) = s * min (b i) (α * ρ * I.cost p) := by
    intro i
    rw [show α * ρ * (s * I.cost p) = s * (α * ρ * I.cost p) by ring,
      mul_min_of_nonneg _ _ hs.le]
  simp only [hcost, supp I I' s hs happ hcost, h, ← Finset.mul_sum,
    show α * (s * I.cost p) = s * (α * I.cost p) by ring, mul_right_inj' hs.ne']

lemma bosupd (b : Fin n → ℝ) (p : P) (ρ : ℝ) :
    bosUpdate I' (fun i => s * b i) p ρ = fun i => s * bosUpdate I b p ρ i := by
  unfold bosUpdate
  funext i
  rw [supp I I' s hs happ hcost, hcost]
  split_ifs
  · rw [show s * b i - ρ * (s * I.cost p) = s * (b i - ρ * I.cost p) by ring,
      mul_max_of_nonneg _ _ hs.le, mul_zero]
  · rfl

lemma bos_fwd (B : ℝ) (b : Fin n → ℝ) (S : Finset P) (bf : Fin n → ℝ) (T : Finset P)
    (h : BOSRun I B b S bf T) :
    BOSRun I' (s * B) (fun i => s * b i) S (fun i => s * bf i) T := by
  induction h with
  | stop b S hstop =>
      refine BOSRun.stop _ S ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' s hs happ hcost B S).2 h)
      · right; intro q hq i hi
        rw [supp I I' s hs happ hcost] at hi
        have := h q ((aff I I' s hs happ hcost B S q).1 hq) i hi
        exact mul_nonpos_of_nonneg_of_nonpos hs.le this
  | step b S bf T p α ρ haff hbos hmin _ ih =>
      refine BOSRun.step _ S _ T p α ρ ((aff I I' s hs happ hcost B S p).2 haff)
        ((bosaff I I' s hs happ hcost b p α ρ).2 hbos) ?_ ?_
      · intro q α' ρ' hq hb
        exact hmin q α' ρ' ((aff I I' s hs happ hcost B S q).1 hq)
          ((bosaff I I' s hs happ hcost b q α' ρ').1 hb)
      · rw [bosupd I I' s hs happ hcost]; exact ih

lemma csat (i : Fin n) (W : Finset P) : costSatisfaction I' i W = s * costSatisfaction I i W := by
  unfold costSatisfaction; rw [happ, cs I I' s hs happ hcost]

lemma common (N' : Finset (Fin n)) : commonApproved I' N' = commonApproved I N' := by
  unfold commonApproved; rw [happ]

end

end Currency2

open Currency2 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (B : ℝ) (P₀ T : Finset P) :
    (∀ π : Fin n → ℝ, IsSeqPhragmenOutcome I' (s * B) (fun i => s * π i) P₀ T ↔
      IsSeqPhragmenOutcome I B π P₀ T) ∧
    (∀ b : Fin n → ℝ, IsBOSOutcome I' (s * B) (fun i => s * b i) P₀ T ↔
      IsBOSOutcome I B b P₀ T) ∧
    (I'.budget = s * I.budget → ∀ α : ℝ, EJRPlus I' α T ↔ EJRPlus I α T) := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hcost' : ∀ p, I.cost p = s⁻¹ * I'.cost p := by
    intro p; rw [hcost]; field_simp
  have hB : s⁻¹ * (s * B) = B := by field_simp
  have hf : ∀ f : Fin n → ℝ, (fun i => s⁻¹ * (fun i => s * f i) i) = f := by
    intro f; funext i; simp only; field_simp
  refine ⟨fun π => ⟨fun ⟨ℓf, h⟩ => ?_, fun ⟨ℓf, h⟩ =>
      ⟨_, phrag_fwd I I' s hs happ hcost B π P₀ ℓf T h⟩⟩,
    fun b => ⟨fun ⟨bf, h⟩ => ?_, fun ⟨bf, h⟩ =>
      ⟨_, bos_fwd I I' s hs happ hcost B b P₀ bf T h⟩⟩, fun hbud α => ?_⟩
  · have := phrag_fwd I' I s⁻¹ hs' happ.symm hcost' (s * B) _ P₀ ℓf T h
    rw [hB, hf] at this
    exact ⟨_, this⟩
  · have := bos_fwd I' I s⁻¹ hs' happ.symm hcost' (s * B) _ P₀ bf T h
    rw [hB, hf] at this
    exact ⟨_, this⟩
  · unfold EJRPlus
    simp only [common I I' s hs happ hcost, csat I I' s hs happ hcost, hcost, hbud]
    have key : ∀ (N' : Finset (Fin n)) (i : Fin n) (p : P),
        α * (N'.card : ℝ) * (s * I.budget) / (n : ℝ) <
          s * costSatisfaction I i T + s * I.cost p ↔
        α * (N'.card : ℝ) * I.budget / (n : ℝ) < costSatisfaction I i T + I.cost p := by
      intro N' i p
      rw [← mul_add, show α * (N'.card : ℝ) * (s * I.budget) / (n : ℝ) =
        s * (α * (N'.card : ℝ) * I.budget / (n : ℝ)) by ring, mul_lt_mul_iff_of_pos_left hs]
    simp only [key]
