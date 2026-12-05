-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.isFinite_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:51.489172+00:00
-- url     : https://prove2.me/submissions/6e467d9a-54d0-48bd-a63d-0616dbcb829f

import Mathlib
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.isFinite_of_extension`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem topologicalKrullDim_eq_of_fibre_univ {W Y : Scheme.{0}} (q : W ⟶ Y) (m : ℕ)
    [SmoothOfRelativeDimension m q] (y : Y) (w : W) (hu : q.base ⁻¹' {y} = Set.univ) :
    topologicalKrullDim W = m := by
  have h := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq q m y
    (by rw [hu]; exact ⟨w, trivial⟩)
  rw [hu, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ W).isHomeomorph] at h
  exact h

/-- A morphism from a proper curve extending a quasi-finite one is finite -/
theorem _root_.solution {k : Type} [Field k] {C V₁ Y : Scheme.{0}} (d : C ⟶ Spec (.of k))
    [IsIntegral C] [SmoothOfRelativeDimension 1 d] [IsProper d] (f : C ⟶ Y) [IsProper f]
    (u : V₁ ⟶ C) (c₁ : V₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁]
    [SmoothOfRelativeDimension 0 (u ≫ f)] (b : V₁) : IsFinite f := by
  haveI : QuasiCompact d := inferInstance
  haveI : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦ by
    by_cases hy : y = f (genericPoint C)
    · subst hy
      apply Set.Finite.subset (Set.finite_singleton (genericPoint C))
      intro x hx
      rcases TraceFormula.Finiteness.isClosed_or_eq_genericPoint d x with hcl | hgen
      · exfalso
        have hcl' : IsClosed ({f (genericPoint C)} : Set Y) := by
          have := f.isClosedMap _ hcl
          rwa [Set.image_singleton, (Set.mem_singleton_iff.1 hx)] at this
        have hconst : ∀ z : C, f z = f (genericPoint C) := fun z ↦ by
          have hz : z ∈ closure ({genericPoint C} : Set C) := by
            rw [(genericPoint_spec C).def]; trivial
          exact closure_minimal (Set.singleton_subset_iff.2
            (show genericPoint C ∈ f.base ⁻¹' {f (genericPoint C)} from rfl))
            (hcl'.preimage f.continuous) hz
        have hu₀ : (u ≫ f).base ⁻¹' {f (genericPoint C)} = Set.univ :=
          Set.eq_univ_of_forall fun z ↦ by
            show (u ≫ f).base z = f (genericPoint C)
            rw [Scheme.Hom.comp_apply]
            exact hconst _
        have h0 := topologicalKrullDim_eq_of_fibre_univ (u ≫ f) 0 _ b hu₀
        have h1 := topologicalKrullDim_eq_of_fibre_univ c₁ 1 (c₁ b) b
          (Set.eq_univ_of_forall fun z ↦ Subsingleton.elim _ _)
        rw [h0] at h1
        have : (0 : ℕ) = 1 := by exact_mod_cast h1
        omega
      · exact hgen
    · let U₀ : C.Opens :=
        ⟨(f.base ⁻¹' closure {y})ᶜ, (isClosed_closure.preimage f.continuous).isOpen_compl⟩
      by_cases hne : (f.base ⁻¹' {y}).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hη : genericPoint C ∈ U₀ := by
          change f (genericPoint C) ∉ closure {y}
          intro hmem
          apply hy
          have h1 : y ⤳ f (genericPoint C) := specializes_iff_mem_closure.mpr hmem
          have h2 : f (genericPoint C) ⤳ y := by
            rw [← Set.mem_singleton_iff.1 hx₀]
            exact ((genericPoint_spec C).specializes trivial).map f.continuous
          exact (h1.antisymm h2).eq
        refine (AlgebraicCurve.finite_compl_of_isOpen d U₀ ⟨_, hη⟩).subset fun x hx ↦ ?_
        change ¬ f x ∉ closure {y}
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
        rw [hx]
        exact fun h ↦ h (subset_closure rfl)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        exact Set.finite_empty
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}}
  (j : V ⟶ U)
  [AlgebraicGeometry.Etale j]
  (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁]
  (h₂ : W ⟶ V₁)
  [AlgebraicGeometry.Etale h₂]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end
