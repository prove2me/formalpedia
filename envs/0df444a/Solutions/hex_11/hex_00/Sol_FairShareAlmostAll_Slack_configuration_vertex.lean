-- Prove2me | solution 1 for FairShareAlmostAll.Slack.configuration_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:48:55.775054+00:00
-- url     : https://prove2.me/submissions/2c497b0e-2d24-46c2-a71d-efaeab92274d

import Mathlib
import Theorems.hex_74.hex_e9.Thm_FairShareAlmostAll_Slack_configuration_feasibility

open FairShareAlmostAll.Slack AnyPriceShare.Bidding

namespace FSAA_VERT

lemma feasible_le_one {n m : ℕ} (X : Instance n m) (q : ℕ)
    (D : Fin n → FiniteLaw (Finset (Fin m)))
    (x : Fin n → Finset (Fin m) → ℝ) (hx : Feasible X q D x) (i : Fin n) (P : Finset (Fin m)) :
    x i P ≤ 1 := by
  classical
  by_cases h : i ∈ active X ∧ P ∈ configurationSupport q (D i)
  · rw [← hx.2.2.1 i h.1]
    exact Finset.single_le_sum (f := fun Q => x i Q) (fun Q _ => hx.1 i Q) h.2
  · have : i ∉ active X ∨ P ∉ configurationSupport q (D i) := by tauto
    rw [hx.2.1 i P this]; norm_num

lemma feasible_closed {n m : ℕ} (X : Instance n m) (q : ℕ)
    (D : Fin n → FiniteLaw (Finset (Fin m))) :
    IsClosed {x : Fin n → Finset (Fin m) → ℝ | Feasible X q D x} := by
  classical
  have hc : ∀ (i : Fin n) (P : Finset (Fin m)),
      Continuous (fun x : Fin n → Finset (Fin m) → ℝ => x i P) := by
    intro i P; fun_prop
  unfold Feasible
  simp only [Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun P =>
      isClosed_le continuous_const (hc i P)
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun P => ?_
    exact isClosed_iInter fun _ => isClosed_eq (hc i P) continuous_const
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun hi => ?_
    exact isClosed_eq (continuous_finsetSum _ fun P _ => hc i P) continuous_const
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun hj => ?_
    exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun P _ => continuous_const.mul (hc i P)) continuous_const

lemma feasible_compact {n m : ℕ} (X : Instance n m) (q : ℕ)
    (D : Fin n → FiniteLaw (Finset (Fin m))) :
    IsCompact {x : Fin n → Finset (Fin m) → ℝ | Feasible X q D x} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Finset (Fin m) =>
      Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (feasible_closed X q D) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i P
  exact ⟨hx.1 i P, feasible_le_one X q D x hx i P⟩

end FSAA_VERT

open FSAA_VERT in
theorem solution {n m : ℕ} (X : Instance n m) (q : ℕ) (h : SlackAssumptions X q)
    (D : Fin n → FiniteLaw (Finset (Fin m)))
    (hD : ∀ i ∈ active X, certificate (X.value i) (X.entitlement i) (target X i) (D i)) :
    ∃ x : Fin n → Finset (Fin m) → ℝ, Vertex X q D x := by
  have hne : ({x : Fin n → Finset (Fin m) → ℝ | Feasible X q D x}).Nonempty :=
    ⟨_, (configuration_feasibility X q h D hD).2⟩
  obtain ⟨x, hx⟩ := (feasible_compact X q D).extremePoints_nonempty hne
  rw [mem_extremePoints] at hx
  refine ⟨x, hx.1, fun y z hy hz hmid => ?_⟩
  have hseg : x ∈ openSegment ℝ y z := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i P
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmid i P]; ring
  obtain ⟨h1, h2⟩ := hx.2 y hy z hz hseg
  rw [h1, h2]
