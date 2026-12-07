-- Prove2me | Definitions.hex_4a.hex_c9.Def_WeilConjectures_TraceFormula_NoetherCountFrob
-- name    : WeilConjectures_TraceFormula_NoetherCountFrob
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:58:06.505783+00:00
-- url     : https://prove2.me/theorems/4ac9ccc0-668e-5bfa-a13b-8043f567d4fc
-- title:
--   Fixed points of the $m$-th power of Frobenius on geometric points correspond to the $\bar k$-points of $X$ fixed by $\sigma^m$
-- statement:
--   Let $k$ be a finite field with $p^e$ elements and algebraic closure $\bar k$, $m\ne0$ a natural number, and $k_m$ the extension of $k$ of degree $m$ (`FiniteField.Extension k p m`). Let $\sigma$ be the Frobenius automorphism of $\bar k$ over $k$ used in this project.
--
--   - `extEmb`: a chosen $k$-embedding $k_m\to\bar k$; `extEmb_algebraMap` states that it is compatible with $k$.
--   - `natCard_extension_eq`: $\#k_m=p^{em}$.
--   - `sigmaPow_extEmb`: $\sigma^m$ fixes the image of $k_m$ in $\bar k$.
--
--   Let $c\colon X\to\operatorname{Spec}k$ be a $k$-scheme. The Frobenius automorphism of $X_{\bar k}$ permutes the $\bar k$-points of $X_{\bar k}$ over $\operatorname{Spec}\bar k$.
--
--   - `frobPow_apply_eq_iterate`: the permutation attached to the $m$-th power of the Frobenius automorphism is the $m$-th iterate of the permutation attached to the Frobenius automorphism.
--   - `fixedPointsToFixed`: the map from the fixed points of that permutation to the set of morphisms $x\colon\operatorname{Spec}\bar k\to X$ over $\operatorname{Spec}k$ with $\operatorname{Spec}(\sigma^m)\,;x=x$ (`FixedPointsOver`).
--   - `bijective_fixedPointsToFixed`: this map is bijective.
--   - `fixedPointsFrobPowEquiv`: the resulting bijection.
--
--   All declarations are in the namespace `TraceFormula.Noether`.
--
--   **Formalization Note.** Schemes and $k$ are in universe $0$. The statements for $X$ take as hypothesis `hV` that the $m$-th power of the Frobenius automorphism of $X_{\bar k}$ lies over the $m$-th power of the automorphism of $\operatorname{Spec}\bar k$. The file does not itself identify `FixedPointsOver` with the $k_m$-points of $X$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(he : Nat.card k = p ^ e)` is not a hypothesis of `extEmb`, `extEmb_algebraMap`; `[NeZero m]` is not a hypothesis of `frobPow_apply_eq_iterate`, `fixedPointsToFixed`, `bijective_fixedPointsToFixed`, `fixedPointsFrobPowEquiv`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_74.hex_17.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutationPowers
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech
import Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Noether

open WeilConjectures.CurveTrace (finitePointPermutation finitePointPermutation_pow_apply
  descendedPointFrobenius_base)

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

section Ext

variable (m : ℕ) [NeZero m]


abbrev _root_.WeilConjectures.TraceFormula.Noether.extEmb : FiniteField.Extension k p m →+* AlgebraicClosure k :=
  (IsAlgClosed.lift : FiniteField.Extension k p m →ₐ[k] AlgebraicClosure k).toRingHom

lemma _root_.WeilConjectures.TraceFormula.Noether.extEmb_algebraMap (a : k) :
    WeilConjectures.TraceFormula.Noether.extEmb p m (algebraMap k (FiniteField.Extension k p m) a) =
      algebraMap k (AlgebraicClosure k) a :=
  AlgHom.commutes _ a

include he in
lemma _root_.WeilConjectures.TraceFormula.Noether.natCard_extension_eq : Nat.card (FiniteField.Extension k p m) = p ^ (e * m) := by
  rw [FiniteField.natCard_extension, he, pow_mul]

include he in

lemma _root_.WeilConjectures.TraceFormula.Noether.sigmaPow_extEmb (a : FiniteField.Extension k p m) :
    WeilConjectures.TraceFormula.Noether.sigmaPow (k := k) p e m (WeilConjectures.TraceFormula.Noether.extEmb p m a) = WeilConjectures.TraceFormula.Noether.extEmb p m a := by
  have := Fintype.ofFinite (FiniteField.Extension k p m)
  rw [WeilConjectures.TraceFormula.Noether.sigmaPow_apply, ← map_pow, ← WeilConjectures.TraceFormula.Noether.natCard_extension_eq p e he m, Nat.card_eq_fintype_card,
    FiniteField.pow_card]

end Ext

variable {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

section Fix

variable {m : ℕ}
  (hV : (WeilConjectures.TraceFormula.Noether.frobAut p c ^ m).hom ≫ WeilConjectures.Etale.geomToSpec c = WeilConjectures.Etale.geomToSpec c ≫ (WeilConjectures.TraceFormula.Noether.frobBase (k := k) p e ^ m).hom)

include he in
lemma _root_.WeilConjectures.TraceFormula.Noether.frobPow_apply_eq_iterate
    (t : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure k))))) :
    WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.TraceFormula.Noether.frobAut p c ^ m) (WeilConjectures.TraceFormula.Noether.frobBase p e ^ m) hV t =
      ((WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.TraceFormula.Noether.frobAut p c) (WeilConjectures.TraceFormula.Noether.frobBase p e)
        (WeilConjectures.CurveTrace.descendedPointFrobenius_base p c e he) : _ → _)^[m]) t :=
  WeilConjectures.CurveTrace.finitePointPermutation_pow_apply (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.TraceFormula.Noether.frobAut p c) (WeilConjectures.TraceFormula.Noether.frobBase p e)
    (WeilConjectures.CurveTrace.descendedPointFrobenius_base p c e he) m t

include he in

def _root_.WeilConjectures.TraceFormula.Noether.fixedPointsToFixed :
    Function.fixedPoints
        (WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.TraceFormula.Noether.frobAut p c ^ m) (WeilConjectures.TraceFormula.Noether.frobBase p e ^ m) hV) →
      WeilConjectures.TraceFormula.Noether.FixedPointsOver (WeilConjectures.TraceFormula.Noether.sigmaPow (k := k) p e m) c := fun t ↦
  ⟨t.1.1 ≫ pullback.fst c (WeilConjectures.Etale.toBase k), by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have h2 : t.1.1 ≫ WeilConjectures.Etale.geomToSpec c = 𝟙 _ := t.1.2
    rw [h2, Category.id_comp]
    rfl, by
    have ht := (WeilConjectures.TraceFormula.Noether.frobPow_apply_eq_iterate p e he c hV t.1).symm.trans t.2
    have h := WeilConjectures.TraceFormula.Noether.frobPerm_iterate_fst p e he c m t.1
    rw [ht] at h
    exact h.symm⟩

include he in
theorem _root_.WeilConjectures.TraceFormula.Noether.bijective_fixedPointsToFixed :
    Function.Bijective (WeilConjectures.TraceFormula.Noether.fixedPointsToFixed p e he c hV) := by
  refine ⟨fun t t' h ↦ ?_, fun x ↦ ?_⟩
  · have h1 : t.1.1 ≫ pullback.fst c (WeilConjectures.Etale.toBase k) = t'.1.1 ≫ pullback.fst c (WeilConjectures.Etale.toBase k) :=
      congrArg Subtype.val h
    have h2 : t.1.1 ≫ pullback.snd c (WeilConjectures.Etale.toBase k) = t'.1.1 ≫ pullback.snd c (WeilConjectures.Etale.toBase k) :=
      t.1.2.trans t'.1.2.symm
    exact Subtype.ext (Subtype.ext (pullback.hom_ext h1 h2))
  · have hx : x.1 ≫ c = 𝟙 _ ≫ WeilConjectures.Etale.toBase k := by
      rw [Category.id_comp, x.2.1]
      rfl
    let t : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure k)))) :=
      ⟨pullback.lift x.1 (𝟙 _) hx, pullback.lift_snd _ _ _⟩
    have hfix : WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.TraceFormula.Noether.frobAut p c ^ m) (WeilConjectures.TraceFormula.Noether.frobBase p e ^ m) hV t =
        t := by
      rw [WeilConjectures.TraceFormula.Noether.frobPow_apply_eq_iterate p e he c hV t]
      apply Subtype.ext
      apply pullback.hom_ext
      · rw [WeilConjectures.TraceFormula.Noether.frobPerm_iterate_fst p e he c m t]
        change Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Noether.sigmaPow (k := k) p e m)) ≫
            pullback.lift x.1 (𝟙 _) hx ≫ pullback.fst c (WeilConjectures.Etale.toBase k) =
          pullback.lift x.1 (𝟙 _) hx ≫ pullback.fst c (WeilConjectures.Etale.toBase k)
        rw [pullback.lift_fst, x.2.2]
      · exact ((((WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.TraceFormula.Noether.frobAut p c) (WeilConjectures.TraceFormula.Noether.frobBase p e)
          (WeilConjectures.CurveTrace.descendedPointFrobenius_base p c e he) : _ → _)^[m]) t).2).trans t.2.symm
    refine ⟨⟨t, hfix⟩, Subtype.ext ?_⟩
    exact pullback.lift_fst _ _ _

include he in

def _root_.WeilConjectures.TraceFormula.Noether.fixedPointsFrobPowEquiv :
    Function.fixedPoints
        (WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) (WeilConjectures.TraceFormula.Noether.frobAut p c ^ m) (WeilConjectures.TraceFormula.Noether.frobBase p e ^ m) hV) ≃
      WeilConjectures.TraceFormula.Noether.FixedPointsOver (WeilConjectures.TraceFormula.Noether.sigmaPow (k := k) p e m) c :=
  Equiv.ofBijective _ (WeilConjectures.TraceFormula.Noether.bijective_fixedPointsToFixed p e he c hV)

end Fix

end WeilConjectures.TraceFormula.Noether

end


