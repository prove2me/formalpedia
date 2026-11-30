-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:55.659915+00:00
-- url     : https://prove2.me/submissions/2f7078a3-af21-4d34-b82f-10619eb71c91

import Mathlib
import Definitions.hex_2a.hex_5c.Def_Gomory69_MasterFaces_GroupPolyhedron
import Definitions.hex_51.hex_d6.Def_Gomory69_Asymptotic_Supplement_Subgroup

open Gomory69
open Gomory69.Asymptotic
open Gomory69.Asymptotic.Supplement

theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N : Finset G) (hN : 0 ∉ N) (g₀ : G) (h : N) :
    (Gomory69.MasterFaces.IsFace N g₀ (fun g => if g = h then 1 else 0) 0 ↔
      g₀ ∈ deletedSubgroup N h) ∧
    ((∃ t : N → ℕ, Gomory69.MasterFaces.GroupSolution N g₀ t) →
      g₀ ∉ deletedSubgroup N h →
      ∃ p : ℕ, 0 < p ∧ g₀ - p • (h : G) ∈ deletedSubgroup N h ∧
        (∀ q : ℕ, 0 < q → g₀ - q • (h : G) ∈ deletedSubgroup N h → p ≤ q) ∧
        Gomory69.MasterFaces.IsFace N g₀ (fun g => if g = h then 1 else 0) (p : ℝ)) := by
          classical
          have hdot : ∀ x : N → ℝ, Gomory69.MasterFaces.dot (fun g => if g = h then (1:ℝ) else 0) x
              = x h := by
            intro x
            simp [Gomory69.MasterFaces.dot]
          have hcard : ∀ x : G, Fintype.card G • x = 0 := fun x => card_nsmul_eq_zero
          have hrep : ∀ x ∈ deletedSubgroup N h, ∃ s : N → ℕ, s h = 0 ∧ ∑ g : N, s g • (g : G) = x := by
            intro x hx
            induction hx using AddSubgroup.closure_induction with
            | mem y hy =>
              have hy' := Finset.mem_erase.mp hy
              refine ⟨Pi.single ⟨y, hy'.2⟩ 1, ?_, ?_⟩
              · rw [Pi.single_apply, if_neg]
                intro he
                exact hy'.1 (by rw [he])
              · rw [Finset.sum_eq_single ⟨y, hy'.2⟩]
                · simp
                · intro b _ hb
                  simp [Pi.single_apply, hb]
                · simp
            | zero => exact ⟨0, rfl, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨s1, h1, e1⟩ := ha
              obtain ⟨s2, h2, e2⟩ := hb
              refine ⟨s1 + s2, by simp [h1, h2], ?_⟩
              simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, e1, e2]
            | neg a _ ha =>
              obtain ⟨s1, h1, e1⟩ := ha
              refine ⟨fun g => (Fintype.card G - 1) * s1 g, by simp [h1], ?_⟩
              simp only [mul_nsmul']
              rw [← Finset.smul_sum, e1]
              apply eq_neg_of_add_eq_zero_left
              rw [← succ_nsmul, Nat.sub_add_cancel Fintype.card_pos, hcard]
          have hsumH : ∀ t : N → ℕ, Gomory69.MasterFaces.GroupSolution N g₀ t → g₀ - t h • (h:G) ∈ deletedSubgroup N h := by
            intro t ht
            unfold Gomory69.MasterFaces.GroupSolution at ht
            rw [← ht, ← Finset.sum_erase_add _ _ (Finset.mem_univ h), add_sub_cancel_right]
            apply AddSubgroup.sum_mem
            intro g hg
            apply AddSubgroup.nsmul_mem
            apply AddSubgroup.subset_closure
            have hgh : g ≠ h := (Finset.mem_erase.mp hg).1
            rw [Finset.coe_erase, Set.mem_diff]
            refine ⟨g.2, ?_⟩
            intro he
            exact hgh (Subtype.ext he)
          have hface : ∀ k : ℕ, g₀ - k • (h:G) ∈ deletedSubgroup N h →
              (∀ t, Gomory69.MasterFaces.GroupSolution N g₀ t → ((k:ℕ):ℝ) ≤ Gomory69.MasterFaces.dot (fun g => if g = h then (1:ℝ) else 0)
                (Gomory69.MasterFaces.castSolution t)) →
              Gomory69.MasterFaces.IsFace N g₀ (fun g => if g = h then (1:ℝ) else 0) (k:ℝ) := by
            intro k hk hlow
            obtain ⟨s, hs0, hssum⟩ := hrep _ hk
            set t₀ : N → ℕ := s + Pi.single h k with ht₀
            have ht₀h : t₀ h = k := by simp [ht₀, hs0]
            have ht₀sol : Gomory69.MasterFaces.GroupSolution N g₀ t₀ := by
              unfold Gomory69.MasterFaces.GroupSolution
              simp only [ht₀, Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hssum]
              rw [Finset.sum_eq_single h]
              · simp
              · intro b _ hb
                simp [Pi.single_apply, hb]
              · simp
            have htight0 : Gomory69.MasterFaces.castSolution t₀ ∈ Gomory69.MasterFaces.tightSolutions N g₀ (fun g => if g = h then (1:ℝ) else 0) k :=
              ⟨t₀, ht₀sol, rfl, by rw [hdot]; simp [Gomory69.MasterFaces.castSolution, ht₀h]⟩
            have htightg : ∀ g : N, g ≠ h → Gomory69.MasterFaces.castSolution (t₀ + Pi.single g (Fintype.card G)) ∈
                Gomory69.MasterFaces.tightSolutions N g₀ (fun g => if g = h then (1:ℝ) else 0) k := by
              intro g hg
              refine ⟨_, ?_, rfl, ?_⟩
              · unfold Gomory69.MasterFaces.GroupSolution
                simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib]
                rw [ht₀sol]
                rw [Finset.sum_eq_single g]
                · simp [hcard]
                · intro b _ hb
                  simp [Pi.single_apply, hb]
                · simp
              · rw [hdot]
                simp [Gomory69.MasterFaces.castSolution, ht₀h, Pi.single_apply, Ne.symm hg]
            refine ⟨?_, hlow, ?_⟩
            · intro h0
              have := congrFun h0 h
              simp at this
            · apply Set.Subset.antisymm
              · intro x hx
                simp only [Set.mem_setOf_eq, hdot]
                refine affineSpan_induction (p := fun x : N → ℝ => x h = (k:ℝ)) hx ?_ ?_
                · intro y hy
                  obtain ⟨t, _, rfl, ht⟩ := hy
                  rw [hdot] at ht
                  exact ht
                · intro c u v w hu hv hw
                  simp [hu, hv, hw]
              · intro x hx
                simp only [Set.mem_setOf_eq, hdot] at hx
                set S := Gomory69.MasterFaces.tightSolutions N g₀ (fun g => if g = h then (1:ℝ) else 0) k
                have hdir : ∀ g : N, g ≠ h → (Pi.single g (1:ℝ) : N → ℝ) ∈ (affineSpan ℝ S).direction := by
                  intro g hg
                  rw [direction_affineSpan]
                  have hv := vsub_mem_vectorSpan ℝ (htightg g hg) htight0
                  have heq : Gomory69.MasterFaces.castSolution (t₀ + Pi.single g (Fintype.card G)) -ᵥ Gomory69.MasterFaces.castSolution t₀
                      = (Fintype.card G : ℝ) • (Pi.single g (1:ℝ) : N → ℝ) := by
                    funext j
                    simp [Gomory69.MasterFaces.castSolution, Pi.single_apply]
                  rw [heq] at hv
                  have hc : (Fintype.card G : ℝ) ≠ 0 := by
                    exact_mod_cast Fintype.card_ne_zero
                  have := Submodule.smul_mem _ ((Fintype.card G : ℝ)⁻¹) hv
                  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
                have hv : x - Gomory69.MasterFaces.castSolution t₀ ∈ (affineSpan ℝ S).direction := by
                  rw [pi_eq_sum_univ (x - Gomory69.MasterFaces.castSolution t₀)]
                  apply Submodule.sum_mem
                  intro g _
                  by_cases hg : g = h
                  · subst hg
                    simp [hx, Gomory69.MasterFaces.castSolution, ht₀h]
                  · apply Submodule.smul_mem
                    have := hdir g hg
                    convert this using 1
                    funext j
                    simp [Pi.single_apply, eq_comm]
                have := AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ S htight0)
                simpa using this
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rintro ⟨_, _, hspan⟩
            have h0 : (0 : N → ℝ) ∈ ({x | Gomory69.MasterFaces.dot (fun g => if g = h then (1:ℝ) else 0) x = 0} : Set _) := by
              simp [hdot]
            rw [← hspan] at h0
            have hne : (Gomory69.MasterFaces.tightSolutions N g₀ (fun g => if g = h then (1:ℝ) else 0) 0).Nonempty := by
              by_contra hcon
              rw [Set.not_nonempty_iff_eq_empty] at hcon
              rw [hcon, AffineSubspace.span_empty] at h0
              simp at h0
            obtain ⟨_, t, ht, rfl, hd⟩ := hne
            rw [hdot] at hd
            have := hsumH t ht
            have ht0 : t h = 0 := by simpa [Gomory69.MasterFaces.castSolution] using hd
            simpa [ht0] using this
          · intro hg
            have := hface 0 (by simpa using hg) (by
              intro t _
              rw [hdot]; simp [Gomory69.MasterFaces.castSolution])
            simpa using this
          · rintro ⟨t, ht⟩ hnot
            have hex : ∃ q : ℕ, 0 < q ∧ g₀ - q • (h : G) ∈ deletedSubgroup N h := by
              refine ⟨t h, ?_, hsumH t ht⟩
              rcases Nat.eq_zero_or_pos (t h) with h0 | h0
              · exfalso; apply hnot; simpa [h0] using hsumH t ht
              · exact h0
            refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
              fun q hq hqm => Nat.find_min' hex ⟨hq, hqm⟩, ?_⟩
            apply hface _ (Nat.find_spec hex).2
            intro t' ht'
            rw [hdot]
            simp only [Gomory69.MasterFaces.castSolution]
            have hpos : 0 < t' h := by
              rcases Nat.eq_zero_or_pos (t' h) with h0 | h0
              · exfalso; apply hnot; simpa [h0] using hsumH t' ht'
              · exact h0
            exact_mod_cast Nat.find_min' hex ⟨hpos, hsumH t' ht'⟩
