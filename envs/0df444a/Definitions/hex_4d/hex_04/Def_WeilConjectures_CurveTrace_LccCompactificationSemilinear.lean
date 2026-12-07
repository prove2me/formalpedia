-- Prove2me | Definitions.hex_4d.hex_04.Def_WeilConjectures_CurveTrace_LccCompactificationSemilinear
-- name    : WeilConjectures_CurveTrace_LccCompactificationSemilinear
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:24.821499+00:00
-- url     : https://prove2.me/theorems/4d042c83-f827-5ed2-aec6-b3ba63deca3a
-- title:
--   Semilinear endomorphisms of an open part of a smooth proper curve extend uniquely to the curve
-- statement:
--   Let $K$ be a field, $c\colon C\to\operatorname{Spec}K$ a proper morphism that is smooth of relative dimension $1$, with $C$ integral, and $j\colon U\to C$ an open immersion with $U$ integral.
--
--   The file proves four statements.
--
--   - `compactification_boundary_DVR`: for every point $x$ of $C$ outside the image of $j$, the local ring $\mathcal O_{C,x}$ is a discrete valuation ring.
--   - `extend_semilinear`: let $\beta$ be an automorphism of $\operatorname{Spec}K$ and $f\colon U\to U$ a morphism with $f\,;j\,;c=j\,;c\,;\beta$ (that is, $f$ lies over $\beta$). Then there is a morphism $g\colon C\to C$ lying over $\beta$ with $j\,;g=f\,;j$.
--   - `semilinear_extension_unique`: two morphisms $C\to C$ that have the same composite with $c$ and the same restriction along $j$ are equal.
--   - `exists_semilinear_iso`: if $a$ is an automorphism of $U$ lying over $\beta$, there is an automorphism $b$ of $C$ lying over $\beta$ with $j\,;b=a\,;j$.
--
--   Here $u\,;v$ denotes $u$ followed by $v$.
--
--   **Formalization Note.** Schemes are in universe $0$ and $K$ is a field in `Type`. The extension is obtained from the extension theorem for morphisms from an open subscheme whose complement has discrete valuation rings as local rings, to a proper target; that theorem is imported, not proved here.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_ef.hex_b0.Def_WeilConjectures_Curve_CurveStalks
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {U C : Scheme.{0}} [IsIntegral U] [IsIntegral C]
  (c : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ C) [IsOpenImmersion j]

include c j in
theorem _root_.WeilConjectures.CurveTrace.CurveExtension.compactification_boundary_DVR (x : C) (hx : x ∉ Set.range j.base) :
    IsDiscreteValuationRing (C.presheaf.stalk x) := by
  apply WeilConjectures.Curve.isDVR_stalk c x
  rcases WeilConjectures.TraceFormula.Finiteness.isClosed_or_eq_genericPoint c x with hclosed | rfl
  · exact hclosed
  · exact (hx ⟨genericPoint U, genericPoint_eq_of_isOpenImmersion j⟩).elim


theorem _root_.WeilConjectures.CurveTrace.CurveExtension.extend_semilinear (β : Aut (Spec (.of K))) (f : U ⟶ U)
    (hf : f ≫ j ≫ c = j ≫ c ≫ β.hom) :
    ∃ g : C ⟶ C, g ≫ c = c ≫ β.hom ∧ j ≫ g = f ≫ j := by
  exact AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
    (c ≫ β.hom) j (fun x hx => WeilConjectures.CurveTrace.CurveExtension.compactification_boundary_DVR c j x hx) c (f ≫ j)
    (by simpa only [Category.assoc] using hf)


theorem _root_.WeilConjectures.CurveTrace.CurveExtension.semilinear_extension_unique {f g : C ⟶ C}
    (hbase : f ≫ c = g ≫ c) (hopen : j ≫ f = j ≫ g) : f = g := by
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  exact ext_of_isDominant_of_isSeparated c hbase j hopen


theorem _root_.WeilConjectures.CurveTrace.CurveExtension.exists_semilinear_iso (β : Aut (Spec (.of K))) (a : Aut U)
    (ha : a.hom ≫ j ≫ c = j ≫ c ≫ β.hom) :
    ∃ b : Aut C, b.hom ≫ c = c ≫ β.hom ∧ j ≫ b.hom = a.hom ≫ j := by
  have hai : a.inv ≫ j ≫ c = j ≫ c ≫ β.inv := by
    have h := congrArg (fun z => a.inv ≫ z ≫ β.inv) ha
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm
  obtain ⟨b, hb, hjb⟩ := WeilConjectures.CurveTrace.CurveExtension.extend_semilinear c j β a.hom ha
  obtain ⟨b', hb', hjb'⟩ := WeilConjectures.CurveTrace.CurveExtension.extend_semilinear c j β.symm a.inv hai
  have hbb' : b ≫ b' = 𝟙 C := by
    apply WeilConjectures.CurveTrace.CurveExtension.semilinear_extension_unique c j
    · rw [Category.assoc, hb', Iso.symm_hom, ← Category.assoc, hb, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← Category.assoc, hjb, Category.assoc, hjb', ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  have hb'b : b' ≫ b = 𝟙 C := by
    apply WeilConjectures.CurveTrace.CurveExtension.semilinear_extension_unique c j
    · rw [Category.assoc, hb, ← Category.assoc, hb', Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [← Category.assoc, hjb', Category.assoc, hjb, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  exact ⟨⟨b, b', hbb', hb'b⟩, hb, hjb⟩

end WeilConjectures.CurveTrace.CurveExtension

end


