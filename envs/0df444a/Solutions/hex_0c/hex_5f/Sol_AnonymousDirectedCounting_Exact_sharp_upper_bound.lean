-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.sharp_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:43:18.938507+00:00
-- url     : https://prove2.me/submissions/c3de65d1-e9fb-46d2-b1f5-8eb84bfbd8b2

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Theorems.hex_5b.hex_c9.Thm_AnonymousDirectedCounting_Exact_core_test_correct
import Theorems.hex_10.hex_29.Thm_AnonymousDirectedCounting_Exact_sharp_multileader_test
import Theorems.hex_c9.hex_a2.Thm_AnonymousDirectedCounting_Exact_causal_support_growth
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace GlueUpper
open scoped Classical
theorem inboxAt_replicate (t : ℕ) (k : ℕ) (h : History t) :
    inboxAt t (Multiset.replicate k (⟨t, h⟩ : VistaState)) = Multiset.replicate k h := by
  induction k with
  | zero => simp [inboxAt]
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ]
    unfold inboxAt at ih ⊢
    rw [Multiset.filterMap_cons_some _ _ _ (b := h) (by simp), ih]
theorem inboxAt_sum {m : ℕ} (t : ℕ) (s : Finset (Fin m)) (k : Fin m → ℕ) (h : Fin m → History t) :
    inboxAt t (∑ y ∈ s, Multiset.replicate (k y) (⟨t, h y⟩ : VistaState)) =
      ∑ y ∈ s, Multiset.replicate (k y) (h y) := by
  induction s using Finset.induction_on with
  | empty => simp [inboxAt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← inboxAt_replicate t (k a) (h a)]
    unfold inboxAt
    rw [Multiset.filterMap_add]
variable {n : ℕ} (G : NetworkModel n)
theorem exec_active : ∀ t : ℕ, (∀ r < t, ∀ y, (execution sharpProtocol G r y).2 = none) →
    ∀ x, execution sharpProtocol G t x =
      (⟨t, history G t x⟩, if t = 0 then none else sharpOutput ⟨t, history G t x⟩ G.leaders.card) := by
  intro t
  induction t with
  | zero => intro _ x; rfl
  | succ t ih =>
    intro hnone x
    have hold : ∀ y, execution sharpProtocol G t y =
        (⟨t, history G t y⟩, if t = 0 then none else
          sharpOutput ⟨t, history G t y⟩ G.leaders.card) :=
      ih (fun r hr y => hnone r (by omega) y)
    have hnt : ∀ y, (execution sharpProtocol G t y).2 = none := fun y => hnone t (by omega) y
    have hrec : received G (t + 1) (execution sharpProtocol G t) x =
        ∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (⟨t, history G t y⟩ : VistaState) := by
      unfold received
      apply Finset.sum_congr rfl
      intro y _
      rw [hnt y, hold y]
      simp
    show (if (execution sharpProtocol G t x).2.isSome then execution sharpProtocol G t x else
      (sharpProtocol.update G.leaders.card (execution sharpProtocol G t x).1
        (received G (t + 1) (execution sharpProtocol G t) x) (outdegree G (t + 1) x),
       sharpProtocol.output (sharpProtocol.update G.leaders.card (execution sharpProtocol G t x).1
        (received G (t + 1) (execution sharpProtocol G t) x) (outdegree G (t + 1) x))
        G.leaders.card)) = _
    rw [hnt x]
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [hrec, hold x]
    have hupd : sharpProtocol.update G.leaders.card (⟨t, history G t x⟩ : VistaState)
        (∑ y : Fin n, Multiset.replicate (G.arcs (t + 1) y x) (⟨t, history G t y⟩ : VistaState))
        (outdegree G (t + 1) x) = ⟨t + 1, history G (t + 1) x⟩ := by
      show vistaUpdate _ _ _ = _
      unfold vistaUpdate
      simp only
      rw [inboxAt_sum t Finset.univ (fun y => G.arcs (t + 1) y x) (fun y => history G t y)]
      rfl
    rw [hupd]
    simp
    rfl
theorem vista_zero_real : ∀ (t : ℕ) (x : Fin n) (v : History 0),
    v ∈ vistaLevel t (history G t x) 0 → ∃ y, history G 0 y = v := by
  intro t
  induction t with
  | zero =>
    intro x v hv
    simp only [vistaLevel, Finset.mem_singleton] at hv
    exact ⟨x, hv.symm⟩
  | succ t ih =>
    intro x v hv
    simp only [vistaLevel] at hv
    rw [dif_neg (by omega)] at hv
    rcases Finset.mem_union.mp hv with h | h
    · exact ih x v h
    · obtain ⟨u, hu, hv'⟩ := Finset.mem_biUnion.mp h
      have hu' : u ∈ (∑ z : Fin n, Multiset.replicate (G.arcs (t + 1) z x) (history G t z)) := by
        simpa [redTails, history] using hu
      rw [Multiset.mem_sum] at hu'
      obtain ⟨z, _, hz⟩ := hu'
      have := Multiset.eq_of_mem_replicate hz
      subst this
      exact ih z v hv'
theorem leaders_pos (hG : Admissible G) : 1 ≤ G.leaders.card :=
  Finset.card_pos.mpr hG.2.1
theorem leaders_le (hG : Admissible G) : G.leaders.card ≤ n := by
  simpa using Finset.card_le_univ G.leaders
theorem nonleader_visible (hG : Admissible G) (hlt : G.leaders.card < n) (x : Fin n) :
    nonleaderRoot ∈ vistaLevel G.leaders.card (history G G.leaders.card x) 0 := by
  by_contra hno
  have h5 := causal_support_growth G hG G.leaders.card x 0 (Nat.zero_le _)
  have hsub : unionFibers G 0 (agentLevel G G.leaders.card x 0) ⊆ G.leaders := by
    intro y hy
    simp only [unionFibers, Finset.mem_biUnion, fiberOf, Finset.mem_filter,
      Finset.mem_univ, true_and] at hy
    obtain ⟨v, hv, hyv⟩ := hy
    by_contra hyl
    apply hno
    have : history G 0 y = nonleaderRoot := by
      change (decide (y ∈ G.leaders) : Bool) = false
      simp [hyl]
    rw [← this, hyv]
    exact hv
  have := Finset.card_le_card hsub
  have hmin : min n (G.leaders.card - 0 + 1) = G.leaders.card + 1 := by omega
  omega
theorem nonleader_invisible (hall : G.leaders.card = n) (t : ℕ) (x : Fin n) :
    nonleaderRoot ∉ vistaLevel t (history G t x) 0 := by
  intro h
  obtain ⟨y, hy⟩ := vista_zero_real G t x _ h
  have huniv : G.leaders = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hall)
  have : history G 0 y = (true : Bool) := by
    change (decide (y ∈ G.leaders) : Bool) = true
    simp [huniv]
  rw [this] at hy
  exact Bool.noConfusion hy
theorem key (hG : Admissible G) (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ sharpTime n G.leaders.card)
    (x : Fin n) :
    sharpOutput ⟨t, history G t x⟩ G.leaders.card =
      if t = sharpTime n G.leaders.card then some n else none := by
  have h1 := leaders_pos G hG
  have h2 := leaders_le G hG
  set ℓ := G.leaders.card with hℓ
  unfold sharpOutput
  simp only
  by_cases hnl : n = ℓ
  · 
    have hT : sharpTime n ℓ = n := by unfold sharpTime; rw [if_pos hnl]
    rw [hT] at ht ⊢
    by_cases htn : t = n
    · subst htn
      rw [if_pos ⟨hnl, nonleader_invisible G hnl.symm _ x⟩, if_pos rfl, hnl]
    · rw [if_neg (by omega), if_neg htn]
      by_cases hl1 : ℓ = 1
      · omega
      · rw [if_neg hl1, if_neg (by omega)]
  · have hlt : ℓ < n := by omega
    have hfirst : ¬ (t = ℓ ∧ nonleaderRoot ∉ vistaLevel t (history G t x) 0) := by
      rintro ⟨rfl, hno⟩
      exact hno (nonleader_visible G hG hlt x)
    rw [if_neg hfirst]
    by_cases hl1 : ℓ = 1
    · have hT : sharpTime n ℓ = 2 * n - 1 := by unfold sharpTime; rw [if_neg hnl, if_pos hl1]
      rw [hT] at ht ⊢
      rw [if_pos hl1]
      have hct := core_test_correct G hG x
      by_cases htT : t = 2 * n - 1
      · rw [if_pos htT, if_pos]
        · congr 1; omega
        · refine ⟨by omega, by omega, ?_⟩
          have e1 : (t + 1) / 2 = n := by omega
          rw [e1, htT]
          exact hct.2
      · rw [if_neg htT, if_neg]
        rintro ⟨hodd, hm, hacc⟩
        have hm' : (t + 1) / 2 < n := by omega
        have := hct.1 ((t + 1) / 2) (by omega) hm'
        apply this
        have e : 2 * ((t + 1) / 2) - 1 = t := by omega
        rw [e]
        exact hacc
    · have hT : sharpTime n ℓ = 2 * n - 2 := by unfold sharpTime; rw [if_neg hnl, if_neg hl1]
      rw [hT] at ht ⊢
      rw [if_neg hl1]
      have h7 := sharp_multileader_test G hG (by omega) x
      by_cases htT : t = 2 * n - 2
      · rw [if_pos htT, if_pos]
        · congr 1; omega
        · refine ⟨by omega, by omega, ?_⟩
          have e1 : (t + 2) / 2 = n := by omega
          have e2 : t / 2 = n - 1 := by omega
          rw [e1, e2, htT]
          exact h7.2 hlt
      · rw [if_neg htT, if_neg]
        rintro ⟨heven, hm, hacc⟩
        have hm' : (t + 2) / 2 < n := by omega
        apply h7.1 ((t + 2) / 2) (by omega) hm'
        have e : 2 * ((t + 2) / 2) - 2 = t := by omega
        have e2 : (t + 2) / 2 - 1 = t / 2 := by omega
        rw [e, e2]
        exact hacc
theorem upper (hG : Admissible G) :
    SimultaneousCountingAt sharpProtocol G (sharpTime n G.leaders.card) := by
  have h1 := leaders_pos G hG
  have h2 := leaders_le G hG
  set T := sharpTime n G.leaders.card with hTdef
  have hT1 : 1 ≤ T := by
    simp only [hTdef, sharpTime]; split_ifs <;> omega
  have hall : ∀ t, t ≤ T → ∀ x, execution sharpProtocol G t x =
      (⟨t, history G t x⟩, if t = 0 then none else
        sharpOutput ⟨t, history G t x⟩ G.leaders.card) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htT
      apply exec_active
      intro r hr y
      rw [ih r hr (by omega) y]
      by_cases hr0 : r = 0
      · simp [hr0]
      · simp only [hr0, if_false]
        rw [key G hG r (by omega) (by omega) y, if_neg (by omega)]
  refine ⟨hT1, fun x => ⟨fun r hr => ?_, ?_⟩⟩
  · rw [hall r (by omega) x]
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, if_false]
      rw [key G hG r (by omega) (by omega) x, if_neg (by omega)]
  · rw [hall T le_rfl x]
    simp only [show T ≠ 0 by omega, if_false]
    rw [key G hG T hT1 le_rfl x, if_pos rfl]
end GlueUpper
end AnonymousDirectedCounting.Exact

open AnonymousDirectedCounting.Exact

theorem solution :
    ∀ (n : ℕ) (G : NetworkModel n), Admissible G →
      SimultaneousCountingAt sharpProtocol G (sharpTime n G.leaders.card) :=
  fun _ G hG => GlueUpper.upper G hG
