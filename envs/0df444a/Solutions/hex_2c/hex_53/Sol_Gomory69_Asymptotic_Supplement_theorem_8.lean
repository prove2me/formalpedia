-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:46.723603+00:00
-- url     : https://prove2.me/submissions/189bfb02-1518-412d-a310-5656e8e9d56e

import Mathlib
import Definitions.hex_2a.hex_5c.Def_Gomory69_MasterFaces_GroupPolyhedron

open Gomory69

theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N : Finset G) (hN : 0 ∉ N) (g₀ : G) (π : N → ℝ)
    (hface : Gomory69.MasterFaces.IsFace N g₀ π 0) :
    ∃ h : N, ∃ a : ℝ, 0 < a ∧ π = fun g => if g = h then a else 0 := by
      obtain ⟨hne, hval, hspan⟩ := hface
      -- tight set nonempty
      have h0mem : (0 : N → ℝ) ∈ (↑(affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N g₀ π 0)) : Set (N → ℝ)) := by
        rw [hspan]; simp [Gomory69.MasterFaces.dot]
      obtain ⟨x0, hx0⟩ : (Gomory69.MasterFaces.tightSolutions N g₀ π 0).Nonempty :=
        (affineSpan_nonempty (k := ℝ)).1 ⟨_, h0mem⟩
      obtain ⟨t, ht, rfl, htd⟩ := hx0
      -- nonnegativity
      have hpos : ∀ g : N, 0 ≤ π g := by
        intro g
        set n := addOrderOf (g : G) with hn
        have hnpos : 0 < n := addOrderOf_pos _
        have hs : Gomory69.MasterFaces.GroupSolution N g₀ (t + Pi.single g n) := by
          unfold Gomory69.MasterFaces.GroupSolution at ht ⊢
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ht]
          have : ∑ i : N, (Pi.single g n : N → ℕ) i • (i : G) = n • (g : G) := by
            rw [Finset.sum_eq_single g]
            · simp
            · intro b _ hb; simp [hb]
            · simp
          rw [this, hn, addOrderOf_nsmul_eq_zero, add_zero]
        have h1 := hval _ hs
        have hdot : Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution (t + Pi.single g n)) = Gomory69.MasterFaces.dot π (Gomory69.MasterFaces.castSolution t) + π g * n := by
          unfold Gomory69.MasterFaces.dot Gomory69.MasterFaces.castSolution
          simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single g]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        rw [hdot, htd, zero_add] at h1
        have : (0:ℝ) < n := by exact_mod_cast hnpos
        by_contra hc
        push_neg at hc
        nlinarith
      obtain ⟨h1, hh1⟩ := Function.ne_iff.1 hne
      have hh1pos : 0 < π h1 := lt_of_le_of_ne (hpos h1) (Ne.symm hh1)
      -- tight points vanish at h1
      have hsub : affineSpan ℝ (Gomory69.MasterFaces.tightSolutions N g₀ π 0) ≤
          (LinearMap.ker (LinearMap.proj h1 : (N → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace := by
        rw [affineSpan_le]
        rintro x ⟨s, -, rfl, hsd⟩
        rw [SetLike.mem_coe, Submodule.mem_toAffineSubspace, LinearMap.mem_ker, LinearMap.proj_apply]
        unfold Gomory69.MasterFaces.dot at hsd
        unfold Gomory69.MasterFaces.castSolution at hsd ⊢
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hpos i)
          (Nat.cast_nonneg (s i)))).1 hsd h1 (Finset.mem_univ _)
        rcases mul_eq_zero.1 hterm with h | h
        · exact absurd h (ne_of_gt hh1pos)
        · exact h
      have hzero : ∀ g : N, g ≠ h1 → π g = 0 := by
        intro h2 hne2
        by_contra hc
        let x : N → ℝ := π h2 • Pi.single h1 1 - π h1 • Pi.single h2 1
        have hx : x ∈ {x | Gomory69.MasterFaces.dot π x = 0} := by
          show Gomory69.MasterFaces.dot π x = 0
          unfold Gomory69.MasterFaces.dot
          simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single h1, Finset.sum_eq_single h2]
          · simp [hne2, hne2.symm]; ring
          · intro b _ hb; simp [hb]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        rw [← hspan] at hx
        have := hsub hx
        rw [Submodule.mem_toAffineSubspace, LinearMap.mem_ker, LinearMap.proj_apply] at this
        simp [x, hne2.symm] at this
        exact hc this
      refine ⟨h1, π h1, hh1pos, ?_⟩
      funext g
      by_cases hg : g = h1
      · subst hg; simp
      · simp [hg, hzero g hg]
