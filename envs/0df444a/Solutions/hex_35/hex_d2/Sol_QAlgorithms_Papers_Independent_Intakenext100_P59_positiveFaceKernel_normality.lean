-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P59.positiveFaceKernel_normality
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:41:42.012158+00:00
-- url     : https://prove2.me/submissions/162c3361-724e-4df7-802a-d16a2513ff1b

import Definitions.hex_9c.hex_5b.Def_QAlgorithms_Papers_Independent_Intakenext100_P59

open CategoryTheory

open scoped Simplicial

open QAlgorithms.Papers.Independent.Intakenext100.P59 in
theorem solution.{u}
    (G : SimplicialObject GrpCat.{u}) (n : ℕ) :
    (boundaryImage G n).Normal ∧
      ∀ (i : Fin (n + 2)), 0 < i.val →
        ∀ g : GroupLevel G (n + 1), g ∈ positiveFaceKernel G (n + 1) →
          (G.δ (n := n) i).hom g ∈ positiveFaceKernel G n := by
  refine ⟨⟨?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ g
    have hN : (positiveFaceKernel G (n + 1)).Normal := by
      unfold positiveFaceKernel; infer_instance
    have hs : (G.δ (n := n) 0).hom ((G.σ (n := n) 0).hom g) = g := by
      have := congrArg (fun f => f.hom g) (SimplicialObject.δ_comp_σ_self G (n := n) (i := 0))
      simpa using this
    refine ⟨(G.σ (n := n) 0).hom g * x * ((G.σ (n := n) 0).hom g)⁻¹,
      hN.conj_mem x hx _, ?_⟩
    simp [hs]
  · intro i hi g hg
    have hc : SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) 0 ≫
        SimplexCategory.δ i =
        SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1)) 0 := by
      ext j : 3
      fin_cases j
      simp [SimplexCategory.δ, Fin.succAbove, Fin.lt_def, hi]
    cases n with
    | zero =>
      have hi1 : i = 1 := by have := i.isLt; ext; simp; omega
      subst hi1
      show _ ∈ (⊥ : Subgroup _)
      rw [Subgroup.mem_bot]
      have h0 : SimplexCategory.δ (n := 0) 1 =
          SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) 0 := by
        simpa using hc
      have : (G.δ (n := 0) 1).hom g =
          (G.map (SimplexCategory.const (SimplexCategory.mk 0)
            (SimplexCategory.mk 1) 0).op).hom g := by
        simp only [SimplicialObject.δ, h0]
      rw [this]
      exact hg
    | succ m =>
      show _ ∈ MonoidHom.ker _
      rw [MonoidHom.mem_ker]
      have := congrArg (fun f => f.hom g) (congrArg G.map (congrArg Quiver.Hom.op hc))
      simp only [op_comp, Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp,
        Function.comp_apply] at this
      rw [SimplicialObject.δ, this]
      exact hg
