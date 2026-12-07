-- Prove2me | Definitions.hex_d9.hex_18.Def_WeilConjectures_CurveTrace_PerfectZModCoefficientQuotient
-- name    : WeilConjectures_CurveTrace_PerfectZModCoefficientQuotient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:27.921487+00:00
-- url     : https://prove2.me/theorems/d918a6bb-47bd-523e-b53a-6afa786f8acb
-- title:
--   Reduction $\mathbb Z/n\to\mathbb Z/m$ for $m\mid n$ is the cokernel of multiplication by $m$
-- statement:
--   Let $m$ and $n$ be natural numbers with $m\mid n$. Abelian groups are taken in universe $1$, and $\mathbb Z/n$ denotes the group `zmodAb n`.
--
--   - `zmodCoefficientReduction`: the reduction homomorphism $\mathbb Z/n\to\mathbb Z/m$.
--   - `zmodCoefficientReduction_condition`: multiplication by $m$ on $\mathbb Z/n$ followed by the reduction is zero.
--   - `zmodCoefficientReduction_epi`: the reduction is an epimorphism. Registered as an instance.
--   - `zmodCoefficientReductionIsCokernel`: the reduction is a cokernel of multiplication by $m$ on $\mathbb Z/n$.
--   - `zmodCoefficientQuotientIso`: the isomorphism between the chosen cokernel of multiplication by $m$ on $\mathbb Z/n$ and $\mathbb Z/m$.
--   - `zmodCoefficientQuotientIso_projection`: the cokernel projection followed by this isomorphism is the reduction.
--
--   **Formalization Note.** `zmodAb n` is the universe lift of `ZMod n`; for $n=0$ it is $\mathbb Z$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace

variable {m n : ℕ} (h : m ∣ n)

def _root_.WeilConjectures.CurveTrace.zmodCoefficientReduction : WeilConjectures.Etale.TorsionColim.zmodAb.{0} n ⟶ WeilConjectures.Etale.TorsionColim.zmodAb.{0} m :=
  AddCommGrpCat.uliftFunctor.{1, 0}.map
    (AddCommGrpCat.ofHom (ZMod.castHom h (ZMod m)).toAddMonoidHom)

theorem _root_.WeilConjectures.CurveTrace.zmodCoefficientReduction_condition :
    (m • 𝟙 (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫ WeilConjectures.CurveTrace.zmodCoefficientReduction h = 0 := by
  ext x
  change (ZMod.castHom h (ZMod m)) (m • x.down) = 0
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

instance _root_.WeilConjectures.CurveTrace.zmodCoefficientReduction_epi : Epi (WeilConjectures.CurveTrace.zmodCoefficientReduction h) := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  rintro ⟨x⟩
  obtain ⟨y, hy⟩ := ZMod.castHom_surjective h x
  exact ⟨⟨y⟩, congrArg ULift.up hy⟩

def _root_.WeilConjectures.CurveTrace.zmodCoefficientReductionIsCokernel :
    IsColimit (CokernelCofork.ofπ (WeilConjectures.CurveTrace.zmodCoefficientReduction h)
      (WeilConjectures.CurveTrace.zmodCoefficientReduction_condition h)) := by
  let S := ShortComplex.mk (m • 𝟙 (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) (WeilConjectures.CurveTrace.zmodCoefficientReduction h)
    (WeilConjectures.CurveTrace.zmodCoefficientReduction_condition h)
  have he : S.Exact := by
    apply S.ab_exact_iff.2
    rintro ⟨x⟩ hx
    have hx' : ZMod.castHom h (ZMod m) x = 0 := congrArg ULift.down hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    have hz : (z : ZMod m) = 0 := by simpa only [map_intCast] using hx'
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z m).1 hz
    refine ⟨⟨(t : ZMod n)⟩, ?_⟩
    apply ULift.ext
    change m • (t : ZMod n) = (z : ZMod n)
    rw [ht]
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact he.gIsCokernel

def _root_.WeilConjectures.CurveTrace.zmodCoefficientQuotientIso : cokernel (m • 𝟙 (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≅ WeilConjectures.Etale.TorsionColim.zmodAb.{0} m :=
  (cokernelIsCokernel (m • 𝟙 (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n))).coconePointUniqueUpToIso
    (WeilConjectures.CurveTrace.zmodCoefficientReductionIsCokernel h)

theorem _root_.WeilConjectures.CurveTrace.zmodCoefficientQuotientIso_projection :
    cokernel.π (m • 𝟙 (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) ≫ (WeilConjectures.CurveTrace.zmodCoefficientQuotientIso h).hom =
      WeilConjectures.CurveTrace.zmodCoefficientReduction h :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (m • 𝟙 (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)))
    (WeilConjectures.CurveTrace.zmodCoefficientReductionIsCokernel h) WalkingParallelPair.one

end WeilConjectures.CurveTrace

end


