-- Prove2me | solution 1 for MixedPB.mes_anonymous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:53:17.410587+00:00
-- url     : https://prove2.me/submissions/88372c4a-5425-4a35-acce-b89a61121223

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MESAnon

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

def pm (τ : Fin n ≃ Fin n) (x : MESState n P) : MESState n P :=
  ⟨x.chosen, fun i => x.remaining (τ i)⟩

section
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
include happ hcost

lemma mem_supp (p : P) (i : Fin n) : i ∈ supporters I' p ↔ τ i ∈ supporters I p := by
  unfold supporters; simp [happ]

lemma sum_supp (p : P) (g : Fin n → ℝ) :
    ∑ i ∈ supporters I' p, g (τ i) = ∑ j ∈ supporters I p, g j := by
  unfold supporters
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [happ]
  exact Equiv.sum_comp τ (fun j => if p ∈ I.approvals j then g j else 0)

lemma funds (x : MESState n P) (p : P) : SupporterFunds I' (pm τ x) p = SupporterFunds I x p := by
  unfold SupporterFunds pm
  exact sum_supp I I' τ happ hcost p x.remaining

lemma purch (x : MESState n P) (p : P) : MESPurchasable I' (pm τ x) p ↔ MESPurchasable I x p := by
  unfold MESPurchasable
  rw [funds I I' τ happ hcost, hcost]; rfl

lemma rate (μ : P → ℝ) (x : MESState n P) (p : P) (ρ : ℝ) :
    MESRate I' μ (pm τ x) p ρ ↔ MESRate I μ x p ρ := by
  unfold MESRate pm
  rw [sum_supp I I' τ happ hcost p (fun j => min (x.remaining j) (ρ * μ p)), hcost]

lemma selects (μ : P → ℝ) (x : MESState n P) (p : P) (ρ : ℝ) :
    MESSelects I' μ (pm τ x) p ρ ↔ MESSelects I μ x p ρ := by
  unfold MESSelects IsLeastMESRate
  simp only [purch I I' τ happ hcost, rate I I' τ happ hcost μ]

lemma next (μ : P → ℝ) (x : MESState n P) (p : P) (ρ : ℝ) :
    mesNext I' μ (pm τ x) p ρ = pm τ (mesNext I μ x p ρ) := by
  unfold mesNext pm
  simp only [MESState.mk.injEq, true_and]
  funext i
  simp only [mem_supp I I' τ happ hcost]

lemma terminal (x : MESState n P) : MESTerminal I' (pm τ x) ↔ MESTerminal I x := by
  unfold MESTerminal
  simp only [funds I I' τ happ hcost, hcost]; rfl

lemma run_fwd (μ : P → ℝ) (x y : MESState n P) (h : MESRun I μ x y) :
    MESRun I' μ (pm τ x) (pm τ y) := by
  induction h with
  | refl x => exact MESRun.refl _
  | step x t u p ρ hsel ht _ ih =>
      exact MESRun.step _ _ _ p ρ ((selects I I' τ happ hcost μ x p ρ).2 hsel)
        (by rw [ht, next I I' τ happ hcost]) ih

end

end MESAnon

open MESAnon in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (μ : P → ℝ) (P₀ : Finset P) (b : Fin n → ℝ) (T : Finset P) :
    IsMESOutcome I' μ P₀ (fun i => b (τ i)) T ↔ IsMESOutcome I μ P₀ b T := by
  have happ' : ∀ i, I.approvals i = I'.approvals (τ.symm i) := by
    intro i; rw [happ, Equiv.apply_symm_apply]
  unfold IsMESOutcome
  constructor
  · rintro ⟨x, hx, hT, hc⟩
    have h1 := run_fwd I' I τ.symm happ' hcost.symm μ _ _ hx
    have h0 : pm τ.symm (⟨P₀, fun i => b (τ i)⟩ : MESState n P) = ⟨P₀, b⟩ := by
      unfold pm; simp
    rw [h0] at h1
    exact ⟨pm τ.symm x, h1, (terminal I' I τ.symm happ' hcost.symm x).2 hT, hc⟩
  · rintro ⟨x, hx, hT, hc⟩
    exact ⟨pm τ x, run_fwd I I' τ happ hcost μ _ _ hx,
      (terminal I I' τ happ hcost x).2 hT, hc⟩
