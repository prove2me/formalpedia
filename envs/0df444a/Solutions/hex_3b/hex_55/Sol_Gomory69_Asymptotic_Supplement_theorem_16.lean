-- Prove2me | solution 1 for Gomory69.Asymptotic.Supplement.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:46.568245+00:00
-- url     : https://prove2.me/submissions/61a39860-8a1c-4596-b817-98c804603822

import Mathlib
import Definitions.hex_60.hex_96.Def_Gomory69_Lifting_GroupPolyhedron

open Gomory69

theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g₀ : G) (h : Gomory69.Lifting.Plus G) (horder : Fintype.card G ≠ 2) :
    Gomory69.Lifting.IsFace G g₀ (fun g => if g = h then 1 else 0) 0 := by
      classical
      have hN : ∀ x : G, Fintype.card G • x = 0 := fun x => card_nsmul_eq_zero
      have hdot : ∀ x : Gomory69.Lifting.Plus G → ℝ,
          (fun g => if g = h then (1:ℝ) else 0) ⬝ᵥ x = x h := by
        intro x
        simp [dotProduct]
      have hsum1 : ∀ (c : Gomory69.Lifting.Plus G) (n : ℕ),
          ∑ x : Gomory69.Lifting.Plus G, (Pi.single c n : Gomory69.Lifting.Plus G → ℕ) x • (x : G)
            = n • (c : G) := by
        intro c n
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      obtain ⟨g', hg'⟩ : ∃ g' : Gomory69.Lifting.Plus G, g' ≠ h := by
        by_contra hc
        push Not at hc
        apply horder
        have huniv : (Finset.univ : Finset G) = {0, (h : G)} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          by_cases hx : x = 0
          · exact Or.inl hx
          · right
            have := hc ⟨x, hx⟩
            rw [← this]
        rw [← Finset.card_univ, huniv, Finset.card_pair h.2.symm]
      obtain ⟨s, hsT, hsh⟩ : ∃ s ∈ Gomory69.Lifting.T G g₀, s h = 0 := by
        by_cases hgh : g₀ = h
        · have hne : (h : G) - g' ≠ 0 := by
            intro he; apply hg'; exact Subtype.ext (sub_eq_zero.mp he).symm
          refine ⟨Pi.single g' 1 + Pi.single ⟨(h : G) - g', hne⟩ 1, ⟨?_, ?_⟩, ?_⟩
          · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsum1, one_smul]
            rw [hgh]; abel
          · intro h0
            have := congrFun h0 g'
            simp at this
          · have h2 : h ≠ ⟨(h : G) - g', hne⟩ := by
              intro he
              have := congrArg Subtype.val he
              exact g'.2 (sub_eq_self.mp this.symm)
            simp [Pi.single_apply, hg'.symm, h2]
        · by_cases hg0 : g₀ = 0
          · refine ⟨Pi.single g' (Fintype.card G), ⟨?_, ?_⟩, ?_⟩
            · rw [hsum1, hN, hg0]
            · intro h0
              have := congrFun h0 g'
              simp at this
            · simp [Pi.single_apply, hg'.symm]
          · refine ⟨Pi.single ⟨g₀, hg0⟩ 1, ⟨?_, ?_⟩, ?_⟩
            · rw [hsum1, one_smul]
            · intro h0
              have := congrFun h0 ⟨g₀, hg0⟩
              simp at this
            · have h2 : h ≠ ⟨g₀, hg0⟩ := by
                intro he; apply hgh; rw [he]
              simp [Pi.single_apply, h2]
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        have := congrFun h0 h
        simp at this
      · intro t _
        rw [hdot]
        simp [Gomory69.Lifting.castVec]
      · set A := affineSpan ℝ (Gomory69.Lifting.castVec '' {t | t ∈ Gomory69.Lifting.T G g₀ ∧
            (fun g => if g = h then (1:ℝ) else 0) ⬝ᵥ Gomory69.Lifting.castVec t = 0}) with hA
        have hmemA : ∀ t ∈ Gomory69.Lifting.T G g₀, t h = 0 → Gomory69.Lifting.castVec t ∈ A := by
          intro t ht hth
          apply mem_affineSpan
          refine ⟨t, ⟨ht, ?_⟩, rfl⟩
          rw [hdot]; simp [Gomory69.Lifting.castVec, hth]
        apply Set.Subset.antisymm
        · let Q : AffineSubspace ℝ (Gomory69.Lifting.Plus G → ℝ) :=
            (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Gomory69.Lifting.Plus G => ℝ) h)).toAffineSubspace
          have hle : A ≤ Q := by
            apply affineSpan_le.mpr
            rintro _ ⟨t, ⟨_, ht⟩, rfl⟩
            rw [hdot] at ht
            simpa [Q] using ht
          intro x hx
          have := hle hx
          simp only [Set.mem_ofPred_eq, hdot]
          simpa [Q] using this
        · intro x hx
          simp only [Set.mem_ofPred_eq, hdot] at hx
          have hp := hmemA s hsT hsh
          have hdir : ∀ g : Gomory69.Lifting.Plus G, g ≠ h →
              (Pi.single g (1:ℝ) : Gomory69.Lifting.Plus G → ℝ) ∈ A.direction := by
            intro g hg
            have hT : s + Pi.single g (Fintype.card G) ∈ Gomory69.Lifting.T G g₀ := by
              refine ⟨?_, ?_⟩
              · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsum1, hN, add_zero]
                exact hsT.1
              · intro h0
                have := congrFun h0 g
                have hc : 0 < Fintype.card G := Fintype.card_pos
                simp at this
            have hq := hmemA _ hT (by simp [hsh, Pi.single_apply, hg.symm])
            have hv := AffineSubspace.vsub_mem_direction hq hp
            have heq : Gomory69.Lifting.castVec (s + Pi.single g (Fintype.card G)) -ᵥ
                Gomory69.Lifting.castVec s = (Fintype.card G : ℝ) • Pi.single g (1:ℝ) := by
              ext y
              simp [Gomory69.Lifting.castVec, Pi.single_apply]
            rw [heq] at hv
            have hc : (Fintype.card G : ℝ) ≠ 0 := by
              have : 0 < Fintype.card G := Fintype.card_pos
              positivity
            have := A.direction.smul_mem ((Fintype.card G : ℝ)⁻¹) hv
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
          have hxv : x -ᵥ Gomory69.Lifting.castVec s ∈ A.direction := by
            rw [pi_eq_sum_univ' (x -ᵥ Gomory69.Lifting.castVec s)]
            apply Submodule.sum_mem
            intro g _
            by_cases hg : g = h
            · subst hg
              have : (x -ᵥ Gomory69.Lifting.castVec s) g = 0 := by
                simp [Gomory69.Lifting.castVec, hx, hsh]
              rw [this, zero_smul]
              exact Submodule.zero_mem _
            · exact Submodule.smul_mem _ _ (hdir g hg)
          have := AffineSubspace.vadd_mem_of_mem_direction hxv hp
          simpa using this
