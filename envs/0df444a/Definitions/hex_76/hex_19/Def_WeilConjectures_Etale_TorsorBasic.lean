-- Prove2me | Definitions.hex_76.hex_19.Def_WeilConjectures_Etale_TorsorBasic
-- name    : WeilConjectures_Etale_TorsorBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:38:55.293134+00:00
-- url     : https://prove2.me/theorems/76190c4f-c11d-5cef-a516-f797028d1d1b
-- title:
--   Connecting classes of sections and differences of lifts, for torsors under a sheaf of abelian groups
-- statement:
--   Let $(\mathcal C,J)$ be a site, $0\to S_1\to S_2\to S_3\to 0$ a short exact sequence of abelian sheaves and $T\in\mathcal C$.
--   - A section of $S_2$ mapping to zero in $S_3$ comes from $S_1$, uniquely.
--   - For $s\in S_3(T)$, `delta s` $\in\operatorname{Ext}^1(\mathbb Z[T],S_1)$ is its image under the connecting map; it is compatible with restriction, and $s$ lifts to $S_2(T)$ locally (an image sieve is covering).
--   - `torsorSeq M`: the short exact sequence $M\to I(M)\to I(M)/M$ with $I(M)$ injective (instance `injective_torsorSeq_X₂`).
--   - `diff`: the difference of two lifts to $S_2(U)$ of the same section of $S_3$, as a section of $S_1(U)$; it is the unique such section.
--
--   These are the first steps relating classes in $H^1$ to torsors (a class dies on $U$ if and only if its torsor has a section over $U$).
-- source:
--   Auxiliary statement of this formalization (standard sheaf cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Connecting classes of sections and differences of lifts, for torsors under a sheaf of abelian groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

lemma exists_app_f_of_g_eq_zero {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)
    {U : C} (x : ToType (S.X₂.obj.obj (op U))) (hx : S.g.hom.app (op U) x = 0) :
    ∃ m : ToType (S.X₁.obj.obj (op U)), S.f.hom.app (op U) m = x := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ (freeSheaf J U) hS
    ((extFreeZeroEquiv J U S.X₂).symm x) (by
      apply (extFreeZeroEquiv J U S.X₃).injective
      rw [extFreeZeroEquiv_comp, Equiv.apply_symm_apply, hx]
      obtain ⟨z, hz⟩ := (extFreeZeroEquiv J U S.X₃).surjective 0
      have : (0 : Ext (freeSheaf J U) S.X₃ 0) = z := by
        rw [← (extFreeZeroAddEquiv J U S.X₃).symm_apply_apply z]
        change _ = (extFreeZeroAddEquiv J U S.X₃).symm (extFreeZeroEquiv J U S.X₃ z)
        rw [hz]
        exact (map_zero _).symm
      rw [this, hz])
  refine ⟨extFreeZeroEquiv J U S.X₁ y, ?_⟩
  rw [← extFreeZeroEquiv_comp, hy, Equiv.apply_symm_apply]

lemma injective_app_f {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (U : C) :
    Function.Injective (S.f.hom.app (op U)) := by
  have : Mono S.f := hS.mono_f
  have hinj := Ext.postcomp_mk₀_injective_of_mono (freeSheaf J U) S.f
  intro a b hab
  apply (extFreeZeroEquiv J U S.X₁).symm.injective
  have h' : ((extFreeZeroEquiv J U S.X₁).symm a).comp (Ext.mk₀ S.f) (add_zero 0) =
      ((extFreeZeroEquiv J U S.X₁).symm b).comp (Ext.mk₀ S.f) (add_zero 0) := by
    apply (extFreeZeroEquiv J U S.X₂).injective
    rw [extFreeZeroEquiv_comp, extFreeZeroEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hab]
  exact hinj h'

/-- The connecting class in `Ext¹(ℤ[T], S.X₁)` of a section of `S.X₃` over `T`. -/
def delta {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {T : C}
    (s : ToType (S.X₃.obj.obj (op T))) : Ext (freeSheaf J T) S.X₁ 1 :=
  ((extFreeZeroEquiv J T S.X₃).symm s).comp hS.extClass (zero_add 1)

lemma restrict_delta {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {T U : C}
    (a : U ⟶ T) (s : ToType (S.X₃.obj.obj (op T))) :
    (Ext.mk₀ ((freeSheafFunctor J).map a)).comp (delta J hS s) (zero_add 1) =
      delta J hS (S.X₃.obj.map a.op s) := by
  rw [delta, delta, ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by simp)]
  congr 1
  apply (extFreeZeroEquiv J U S.X₃).injective
  rw [extFreeZeroEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem exists_section_extClass {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)
    [Injective S.X₂] {T : C} (ξ : Ext (freeSheaf J T) S.X₁ 1) :
    ∃ s : ToType (S.X₃.obj.obj (op T)), delta J hS s = ξ := by
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (freeSheaf J T) hS ξ
    (Ext.eq_zero_of_injective _) (zero_add 1)
  exact ⟨extFreeZeroEquiv J T S.X₃ x₃, by rw [delta, Equiv.symm_apply_apply, hx₃]⟩

section Inj

variable [EnoughInjectives (Sheaf J Ab.{u + 1})]

/-- The short exact sequence `M → I(M) → coker` with `I(M)` injective. -/
abbrev torsorSeq (M : Sheaf J Ab.{u + 1}) : ShortComplex (Sheaf J Ab.{u + 1}) :=
  ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)

lemma torsorSeq_shortExact (M : Sheaf J Ab.{u + 1}) : (torsorSeq J M).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

instance injective_torsorSeq_X₂ (M : Sheaf J Ab.{u + 1}) : Injective (torsorSeq J M).X₂ :=
  inferInstanceAs (Injective (Injective.under M))

lemma imageSieve_mem {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {T : C}
    (s : ToType (S.X₃.obj.obj (op T))) :
    Presheaf.imageSieve S.g.hom s ∈ J T := by
  have : Epi S.g := hS.epi_g
  have : Sheaf.IsLocallySurjective S.g :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).2 inferInstance
  exact Presheaf.imageSieve_mem J S.g.hom s

end Inj

variable {J}

/-- The difference of two lifts to `S.X₂(U)` of the same section of `S.X₃`, as a section of `S.X₁(U)`. -/
def diff {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {U : C}
    (x₁ x₂ : ToType (S.X₂.obj.obj (op U)))
    (h : S.g.hom.app (op U) x₁ = S.g.hom.app (op U) x₂) : ToType (S.X₁.obj.obj (op U)) :=
  (exists_app_f_of_g_eq_zero J hS (x₂ - x₁) (by rw [map_sub, h, sub_self])).choose

lemma f_app_diff {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {U : C}
    (x₁ x₂ : ToType (S.X₂.obj.obj (op U)))
    (h : S.g.hom.app (op U) x₁ = S.g.hom.app (op U) x₂) :
    S.f.hom.app (op U) (diff hS x₁ x₂ h) = x₂ - x₁ :=
  (exists_app_f_of_g_eq_zero J hS (x₂ - x₁) (by rw [map_sub, h, sub_self])).choose_spec

lemma diff_unique {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) {U : C}
    (x₁ x₂ : ToType (S.X₂.obj.obj (op U)))
    (h : S.g.hom.app (op U) x₁ = S.g.hom.app (op U) x₂) (m : ToType (S.X₁.obj.obj (op U)))
    (hm : S.f.hom.app (op U) m = x₂ - x₁) : diff hS x₁ x₂ h = m :=
  injective_app_f J hS U ((f_app_diff hS x₁ x₂ h).trans hm.symm)

end WeilConjectures.Etale.Torsor


