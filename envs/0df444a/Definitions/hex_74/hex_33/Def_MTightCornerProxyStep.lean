-- Prove2me | Definitions.hex_74.hex_33.Def_MTightCornerProxyStep
-- name    : MTightCornerProxyStep
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:19:47.175729+00:00
-- url     : https://prove2.me/theorems/7433c559-7f2f-5237-835c-c7506e83fbb0
-- title:
--   Matroid prophet module Submission.TightCorner.ProxyStep
-- statement:
--   Module `Submission.TightCorner.ProxyStep` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ProxyStep.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_f2.hex_ad.Def_MOAIProbabilityMatroidProphetOwnGuard

namespace TightCorner.Proxy
open OAI.MatroidProphet Set Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A budget with a guaranteed total decrease under single-label insertions. -/
structure Price (k : ℕ) (I : Finset α) (n : ℕ) (f : Finset α → ℕ) : Prop where
  size : ∀ V, k * f V ≤ n
  drop : ∀ V, k * f V + ∑ e ∈ I, f (insert e V) ≤ I.card * f V

variable {k : ℕ} {I : Finset α} {n m : ℕ} {f g : Finset α → ℕ}

theorem Price.zero (k : ℕ) (I : Finset α) (n : ℕ) : Price k I n (fun _ => 0) :=
  ⟨by simp, by simp⟩

theorem Price.add (hf : Price k I n f) (hg : Price k I m g) {a : ℕ} (ha : n+m ≤ a) :
    Price k I a (fun V => f V + g V) := by
  constructor
  · intro V; rw [Nat.mul_add]; exact (add_le_add (hf.size V) (hg.size V)).trans ha
  · intro V; rw [Nat.mul_add,Finset.sum_add_distrib,Nat.mul_add]
    have := hf.drop V; have := hg.drop V; omega

variable (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)

include hκ in
theorem density_step (D P X : Set α) (hD : D ⊆ I)
    (hX : X ⊆ densityExpansion M hE κ D P) :
    let Q := densityExpansion M hE κ D P
    ∃ f : Finset α → ℕ, Price κ I ((D ∩ Q).ncard - (D ∩ X).ncard) f ∧
      ∀ V, ∃ J : Set α, J.ncard ≤ f V ∧ Q ⊆ M.closure (((P ∪ X) ∪ (V : Set α)) ∪ J) := by
  classical
  intro Q
  let R (V : Finset α) := Q ∩ M.closure ((P ∪ X) ∪ (V : Set α))
  let f (V : Finset α) := natRank M Q - natRank M (R V)
  have hQ : M.IsFlat Q := densityExpansion_flat M hE κ D P
  have hR (V : Finset α) : M.IsFlat (R V) := flat_inter M hQ (M.isFlat_closure _)
  have hr (V : Finset α) : R V ⊆ Q := Set.inter_subset_left
  have hs (V : Finset α) : P ∪ X ⊆ R V := Set.subset_inter
    (Set.union_subset (densityExpansion_extensive M hE κ D P) hX)
    (Set.subset_union_left.trans (M.subset_closure _ (by simp [hE])))
  have hn (V : Finset α) : κ * f V + (D ∩ R V).ncard ≤ (D ∩ Q).ncard := by
    have hh := (densityExpansion_spec M hE κ D P).1.2.2 (R V) (hR V) (Set.subset_union_left.trans (hs V))
    change densityObjective M κ D (R V) ≤ densityObjective M κ D Q at hh
    unfold densityObjective at hh
    have ht : (κ : ℤ) * natRank M Q + (D ∩ R V).ncard ≤ (κ : ℤ) * natRank M (R V) + (D ∩ Q).ncard := by omega
    have ht' : κ * natRank M Q + (D ∩ R V).ncard ≤ κ * natRank M (R V) + (D ∩ Q).ncard := by exact_mod_cast ht
    have hle := Nat.mul_le_mul_left κ (natRank_mono M (hr V))
    unfold f; rw [Nat.mul_sub]; omega
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro V
    have hl := Set.ncard_mono (Set.inter_subset_inter_right D (Set.subset_union_right.trans (hs V)))
    have := hn V
    omega
  · intro V
    let S := (D ∩ Q) \ (D ∩ R V)
    have hS : S ⊆ I := fun _ he => hD he.1.1
    have hcard : κ * f V ≤ S.ncard := by
      unfold S
      rw [Set.ncard_sdiff (Set.inter_subset_inter_right D (hr V))]
      have := hn V; omega
    have hs' : S.toFinset ⊆ I := fun _ he => hS (Set.mem_toFinset.mp he)
    have hsum : (∑ e ∈ I, ((if e ∈ S.toFinset then 1 else 0 : ℕ) + f (insert e V))) ≤ ∑ _e ∈ I, f V := by
      apply Finset.sum_le_sum
      intro e _
      have hm : R V ⊆ R (insert e V) := Set.inter_subset_inter_right Q (M.closure_mono
        (Set.union_subset_union Set.Subset.rfl (Finset.coe_subset.mpr (Finset.subset_insert _ _))))
      have hl := natRank_mono M hm
      split
      next he =>
        have he' := Set.mem_toFinset.mp he
        have hmem : e ∈ R (insert e V) := ⟨he'.1.2,M.mem_closure_of_mem (Or.inr (Finset.mem_insert_self ..)) (by simp [hE])⟩
        have lt : natRank M (R V) < natRank M (R (insert e V)) := by
          by_contra! heq
          have hh := closure_eq_of_subset_of_natRank_le M hm heq
          rw [(hR V).closure,(hR _).closure] at hh
          exact he'.2 ⟨he'.1.1,hh.symm ▸ hmem⟩
        have := natRank_mono M (hr (insert e V))
        unfold f; omega
      next => unfold f; omega
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs'] at hsum
    rw [← Set.ncard_eq_toFinset_card'] at hsum
    exact (Nat.add_le_add_right hcard _).trans hsum
  · intro V
    have hg : M.closure (R V ∪ Q) = Q := by rw [Set.union_eq_self_of_subset_left (hr V),hQ.closure]
    obtain ⟨J,_,hj,hc⟩ := exists_extension_generators M hE (R V) Q Q (hR V) hg
    refine ⟨J,by unfold f; omega,?_⟩
    rw [← hj]
    apply M.closure_subset_closure_of_subset_closure
    exact Set.union_subset (Set.inter_subset_right.trans (M.closure_mono Set.subset_union_left))
      (Set.subset_union_right.trans (M.subset_closure _ (by simp [hE])))

end TightCorner.Proxy


