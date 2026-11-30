-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:09.100902+00:00
-- url     : https://prove2.me/submissions/985f452e-56ef-4492-842c-f5c2fce9e6fc

import Mathlib
import Definitions.hex_2a.hex_5c.Def_Gomory69_MasterFaces_GroupPolyhedron

open Gomory69

theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N : Finset G) (hN : 0 ∉ N) (g₀ h : G) (π : N → ℝ) (π₀ : ℝ)
    (hπ₀ : 0 < π₀) (hface : Gomory69.MasterFaces.IsFace N g₀ π π₀)
    (t s : N → ℕ) (ht : Gomory69.MasterFaces.IsShortest N h π t)
    (hs : Gomory69.MasterFaces.GroupSolution N g₀ s) (hst : ∀ g, s g ≤ t g) :
    Gomory69.MasterFaces.IsFace N h π
      (Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution t)) := by
        obtain ⟨hπ, hlow, hspan⟩ := hface
        obtain ⟨htsol, htmin⟩ := ht
        have hdot_add : ∀ x y : N → ℝ, Gomory69.MasterFaces.dot π (x + y) = Gomory69.MasterFaces.dot π x + Gomory69.MasterFaces.dot π y := by
          intro x y; simp [Gomory69.MasterFaces.dot, mul_add, Finset.sum_add_distrib]
        have hcast_add : ∀ u v : N → ℕ, Gomory69.MasterFaces.castSolution (u + v) = Gomory69.MasterFaces.castSolution u + Gomory69.MasterFaces.castSolution v := by
          intro u v; funext g; simp [Gomory69.MasterFaces.castSolution]
        set r : N → ℕ := fun g => t g - s g with hr
        have hsr : s + r = t := by
          funext g; simp [hr, Nat.add_sub_cancel' (hst g)]
        have hrsol : (∑ g : N, (r g) • (g : G)) = h - g₀ := by
          have h1 : (∑ g : N, (s g) • (g : G)) + (∑ g : N, (r g) • (g : G)) = h := by
            rw [← Finset.sum_add_distrib, ← htsol]
            apply Finset.sum_congr rfl
            intro g _
            rw [← add_smul]
            rw [← hsr]; rfl
          unfold Gomory69.MasterFaces.GroupSolution at hs
          rw [hs] at h1
          exact eq_sub_of_add_eq' h1
        have hsol_add : ∀ u : N → ℕ, Gomory69.MasterFaces.GroupSolution N g₀ u → Gomory69.MasterFaces.GroupSolution N h (u + r) := by
          intro u hu
          unfold Gomory69.MasterFaces.GroupSolution at hu ⊢
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hu, hrsol]
          abel
        -- existence of a tight solution
        obtain ⟨u₀, hu₀sol, hu₀dot⟩ : ∃ u₀ : N → ℕ, Gomory69.MasterFaces.GroupSolution N g₀ u₀ ∧ Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution u₀) = π₀ := by
          obtain ⟨g, hg⟩ : ∃ g, π g ≠ 0 := by
            by_contra hc
            push Not at hc
            exact hπ (funext hc)
          have hx : (Pi.single g (π₀ / π g) : N → ℝ) ∈ (↑(affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N g₀ π π₀)) : Set (N → ℝ)) := by
            rw [hspan]
            show Gomory69.MasterFaces.dot π _ = π₀
            simp [Gomory69.MasterFaces.dot, Pi.single_apply, mul_div_cancel₀ _ hg]
          have hne : (Gomory69.MasterFaces.tightSolutions N g₀ π π₀).Nonempty := by
            rw [← affineSpan_nonempty (k := ℝ)]
            exact ⟨_, hx⟩
          obtain ⟨x, u, hu, rfl, hxd⟩ := hne
          exact ⟨u, hu, hxd⟩
        have hdots : Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution s) = π₀ := by
          apply le_antisymm
          · have h1 := htmin (u₀ + r) (hsol_add u₀ hu₀sol)
            rw [← hsr, hcast_add, hcast_add, hdot_add, hdot_add, hu₀dot] at h1
            linarith
          · exact hlow s hs
        have hdott : Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution t) = π₀ + Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution r) := by
          rw [← hsr, hcast_add, hdot_add, hdots]
        refine ⟨hπ, htmin, ?_⟩
        set c := Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution t)
        let rr : N → ℝ := Gomory69.MasterFaces.castSolution r
        let f : (N → ℝ) →ᵃ[ℝ] (N → ℝ) := (AffineEquiv.constVAdd ℝ (N → ℝ) rr).toAffineMap
        have hf : ∀ x, f x = rr + x := fun x => rfl
        set T0 := Gomory69.MasterFaces.tightSolutions N g₀ π π₀
        set S := Gomory69.MasterFaces.tightSolutions N h π c
        have hA : (↑((affineSpan ℝ T0).map f) : Set (N → ℝ)) = {x | Gomory69.MasterFaces.dot π x = c} := by
          rw [AffineSubspace.coe_map, hspan]
          ext y
          simp only [Set.mem_image, Set.mem_ofPred_eq, hf]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [hdot_add, hx, hdott]; ring
          · intro hy
            refine ⟨y - rr, ?_, by abel⟩
            have := hdot_add rr (y - rr)
            rw [add_sub_cancel, hy, hdott] at this
            linarith
        have hSsub : S ⊆ {x | Gomory69.MasterFaces.dot π x = c} := by
          rintro x ⟨u, _, rfl, hd⟩
          exact hd
        have himg : f '' T0 ⊆ S := by
          rintro _ ⟨x, ⟨u, hu, rfl, hd⟩, rfl⟩
          refine ⟨u + r, hsol_add u hu, ?_, ?_⟩
          · rw [hf, hcast_add, add_comm]
          · rw [hf, hdot_add, hd, hdott]; ring
        have heq : affineSpan ℝ S = (affineSpan ℝ T0).map f := by
          apply le_antisymm
          · rw [affineSpan_le, hA]; exact hSsub
          · rw [AffineSubspace.map_span]
            exact affineSpan_mono ℝ himg
        rw [heq, hA]
