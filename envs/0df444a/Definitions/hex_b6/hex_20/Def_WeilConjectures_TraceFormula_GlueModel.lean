-- Prove2me | Definitions.hex_b6.hex_20.Def_WeilConjectures_TraceFormula_GlueModel
-- name    : WeilConjectures_TraceFormula_GlueModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:54.599541+00:00
-- url     : https://prove2.me/theorems/b6204c48-a3db-518a-9437-1ef352df7280
-- title:
--   A structure of lifts of level endomorphisms to matrix models, and the quasi-isomorphism model built from such lifts at every level of a system of complexes over $\mathbb Z/\ell^{\nu+1}$
-- statement:
--   Let $\ell$ be a prime. The file uses structures of the trace-formula part of the project: a complex `Model.Cx` of modules over $\mathbb Z/\ell^{\nu+1}$; a level model `Univ.LevelModelU L N` of such a complex $L$, that is, a complex $C$ of finite free modules given by matrices, of ranks $r_i$ with $r_i=0$ for $i>N$, with a quasi-isomorphism $u\colon C\to L$; a model `Lam.LamModelU ℓ X g` for a scheme $X$ with an endomorphism $g$, that is, a system of complexes $L_\nu$ of flat $\mathbb Z/\ell^{\nu+1}$-modules, bounded above, with endomorphisms $F_\nu$ and reduction maps, compared with the cohomology groups `Hfin ℓ X ν i`; and `Minimal.QuasiIsoModel ℓ X g N`, a model of these groups by a system of matrix complexes in degrees $\le N$, compatible with reductions and with $g$.
--
--   - `TraceFormula.Glue.LevelLift`: for a complex $L$ over $\mathbb Z/\ell^{\nu+1}$, a family $F$ of endomorphisms of its terms and a natural number $N$, the structure consisting of a level model $P$ of $L$ with bound $N$, square matrices $\varphi_i$ of size $r_i$ forming an endomorphism of the matrix complex of $P$ (`φ_endo`), and the property that $u\circ\varphi$ and $F\circ u$ are homotopic (`φ_htp`).
--   - `TraceFormula.Glue.quasiIsoModelOfLifts`: for a model $L_m$ of type `LamModelU ℓ X g` and a `LevelLift` of $(L_\nu,F_\nu)$ with bound $N$ for every $\nu$, the `QuasiIsoModel ℓ X g N` whose complexes and endomorphisms are those of the lifts, whose comparison maps between consecutive levels are chosen from `LevelModelU.exists_cmp`, and whose identifications with the groups `Hfin` are those of $L_m$ composed with the inverses of the isomorphisms induced by the maps $u$ on cohomology.
--
--   **Formalization Note.** $X$ is in universe $0$; the terms of the complexes $L_\nu$ are in universe $1$. The comparison maps are obtained by `Classical.choose`. The name of the bundle is that of the file it was cut from.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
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
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom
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
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Trace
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_48.hex_07.Def_WeilConjectures_TraceFormula_CorollaryModelMain
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_57.hex_7c.Def_WeilConjectures_TraceFormula_CorollaryModelMatComplement
import Definitions.hex_41.hex_af.Def_WeilConjectures_TraceFormula_CorollaryUnivBaseComplement
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_3b.hex_7a.Def_WeilConjectures_TraceFormula_CorollaryUnivMainComplement
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_98.hex_3b.Thm_WeilConjectures_TraceFormula_Model_Cx_Hmap_eq_of_htp
import Theorems.hex_28.hex_e2.Thm_WeilConjectures_TraceFormula_Univ_LevelModelU_exists_cmp
import Theorems.hex_ed.hex_d7.Thm_WeilConjectures_TraceFormula_Univ_LevelModelU_phi_cmp
set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.Etale WeilConjectures.TraceFormula
  WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal
  WeilConjectures.TraceFormula.Assembly WeilConjectures.TraceFormula.Lam
  WeilConjectures.TraceFormula.Univ

variable {ℓ : ℕ} [Fact ℓ.Prime]


structure _root_.WeilConjectures.TraceFormula.Glue.LevelLift {ν : ℕ} (L : WeilConjectures.TraceFormula.Model.Cx.{0, 1} (ZMod (ℓ ^ (ν + 1))))
    (F : ∀ i, L.X i →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i) (N : ℕ) where
  P : WeilConjectures.TraceFormula.Univ.LevelModelU L N
  φ : ∀ i, Matrix (Fin (P.r i)) (Fin (P.r i)) (ZMod (ℓ ^ (ν + 1)))
  φ_endo : P.C.IsEndo φ
  φ_htp : WeilConjectures.TraceFormula.Model.Cx.Htp P.C.toCx L (fun i ↦ (P.u i).comp (WeilConjectures.TraceFormula.Model.lin (C := P.C) (D := P.C) φ i))
    fun i ↦ (F i).comp (P.u i)

section Assembly

variable {X : Scheme.{0}} {g : X ⟶ X}


def _root_.WeilConjectures.TraceFormula.Glue.quasiIsoModelOfLifts (Lm : WeilConjectures.TraceFormula.Lam.LamModelU.{0, 1} ℓ X g) (N : ℕ)
    (Lf : ∀ ν, WeilConjectures.TraceFormula.Glue.LevelLift (Lm.L ν) (Lm.F ν) N) : WeilConjectures.TraceFormula.Minimal.QuasiIsoModel ℓ X g N :=
  haveI := Lm.flat
  let P : ∀ ν, WeilConjectures.TraceFormula.Univ.LevelModelU (Lm.L ν) N := fun ν ↦ (Lf ν).P
  have hK := fun ν ↦ (P ν).exists_cmp (P (ν + 1)) (Lm.ρ_chain ν) (Lm.ρ_surj ν) (Lm.ρ_ker ν)
    (Lm.bound (ν + 1))
  let K := fun ν ↦ Classical.choose (hK ν)
  have hKu := fun ν ↦ Classical.choose_spec (hK ν)
  let Q : WeilConjectures.TraceFormula.Minimal.QuasiIsoSystem ℓ N :=
    { rk := fun ν ↦ (P ν).r
      rk_eq_zero := fun ν ↦ (P ν).r_eq_zero
      C := fun ν ↦ (P ν).C
      φ := fun ν ↦ (Lf ν).φ
      φ_endo := fun ν ↦ (Lf ν).φ_endo
      cmp := K
      φ_cmp := fun ν ↦ (P ν).phi_cmp (P (ν + 1)) (Lm.ρ_chain ν) (Lm.F_chain ν) (Lm.ρ_F ν)
        (Lf ν).φ_endo (Lf ν).φ_htp (Lf (ν + 1)).φ_endo (Lf (ν + 1)).φ_htp (K ν) (hKu ν) }
  let Hu : ∀ ν i, (P ν).C.toCx.H i ≃ₗ[ZMod (ℓ ^ (ν + 1))] (Lm.L ν).H i := fun ν i ↦
    (P ν).hq.Hequiv (P ν).hu i
  { Q := Q
    e := fun ν i ↦ (Lm.e ν i).trans (Hu ν i).symm.toAddEquiv
    e_red := fun ν i x ↦ by
      obtain ⟨y, hy⟩ := (Hu (ν + 1) i).surjective (Lm.e (ν + 1) i x)
      have hy' : (Hu (ν + 1) i).symm (Lm.e (ν + 1) i x) = y := by
        rw [← hy, LinearEquiv.symm_apply_apply]
      have key : WeilConjectures.TraceFormula.Model.Cx.Hmap (P ν).hu i (WeilConjectures.TraceFormula.Minimal.Hhom (K ν).hf i
          (WeilConjectures.TraceFormula.MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (WeilConjectures.Etale.redZ (ℓ := ℓ) ν))
            (f := WeilConjectures.Etale.redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y)) =
          WeilConjectures.TraceFormula.Model.Cx.Hmap (Lm.ρ_chain ν) i (WeilConjectures.TraceFormula.Model.Cx.Hmap (P (ν + 1)).hu i y) :=
        calc _ = WeilConjectures.TraceFormula.Model.Cx.Hmap (P ν).hu i (WeilConjectures.TraceFormula.Model.Cx.Hmap (WeilConjectures.TraceFormula.Model.isChain_lin (K ν).hf) i
              (WeilConjectures.TraceFormula.MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (WeilConjectures.Etale.redZ (ℓ := ℓ) ν))
                (f := WeilConjectures.Etale.redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y)) :=
              congrArg (WeilConjectures.TraceFormula.Model.Cx.Hmap (P ν).hu i) (WeilConjectures.TraceFormula.Model.Hhom_eq_Hmap (K ν).hf i _)
          _ = WeilConjectures.TraceFormula.Model.Cx.Hmap ((WeilConjectures.TraceFormula.Model.isChain_lin (K ν).hf).comp (P ν).hu) i
              (WeilConjectures.TraceFormula.MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (WeilConjectures.Etale.redZ (ℓ := ℓ) ν))
                (f := WeilConjectures.Etale.redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y) :=
              (WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply _ _ i _).symm
          _ = WeilConjectures.TraceFormula.Model.Cx.Hmap ((P (ν + 1)).isChain_ut (Lm.ρ_chain ν)) i
              (WeilConjectures.TraceFormula.MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (WeilConjectures.Etale.redZ (ℓ := ℓ) ν))
                (f := WeilConjectures.Etale.redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y) :=
              (WeilConjectures.TraceFormula.Model.Cx.Hmap_eq_of_htp _ _ (hKu ν) i _).symm
          _ = WeilConjectures.TraceFormula.Model.Cx.Hmap ((P (ν + 1)).hu.comp (Lm.ρ_chain ν)) i y :=
              WeilConjectures.TraceFormula.Univ.Hmap_tildeU (WeilConjectures.TraceFormula.Model.redZ_surjective ν) _ i y
          _ = _ := WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply _ _ i y
      apply (Hu ν i).injective
      refine ((Hu ν i).apply_symm_apply _).trans ?_
      refine (Lm.e_red ν i x).trans ?_
      refine (congrArg (WeilConjectures.TraceFormula.Model.Cx.Hmap (Lm.ρ_chain ν) i) hy.symm).trans ?_
      exact key.symm.trans (congrArg (fun z ↦ Hu ν i (WeilConjectures.TraceFormula.Minimal.Hhom (K ν).hf i
        (WeilConjectures.TraceFormula.MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (WeilConjectures.Etale.redZ (ℓ := ℓ) ν))
          (f := WeilConjectures.Etale.redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i z))) hy'.symm)
    e_frob := fun ν i x ↦ by
      obtain ⟨y, hy⟩ := (Hu ν i).surjective (Lm.e ν i x)
      have hy' : (Hu ν i).symm (Lm.e ν i x) = y := by
        rw [← hy, LinearEquiv.symm_apply_apply]
      have key : WeilConjectures.TraceFormula.Model.Cx.Hmap (P ν).hu i (WeilConjectures.TraceFormula.MatCx.Hendo (Lf ν).φ_endo i y) =
          WeilConjectures.TraceFormula.Model.Cx.Hmap (Lm.F_chain ν) i (WeilConjectures.TraceFormula.Model.Cx.Hmap (P ν).hu i y) :=
        calc _ = WeilConjectures.TraceFormula.Model.Cx.Hmap (P ν).hu i
              (WeilConjectures.TraceFormula.Model.Cx.Hmap (WeilConjectures.TraceFormula.Model.isChain_lin (C := (P ν).C) (D := (P ν).C) (Lf ν).φ_endo) i y) :=
              congrArg (WeilConjectures.TraceFormula.Model.Cx.Hmap (P ν).hu i) (WeilConjectures.TraceFormula.Model.Hendo_eq_Hmap (Lf ν).φ_endo i y)
          _ = WeilConjectures.TraceFormula.Model.Cx.Hmap ((WeilConjectures.TraceFormula.Model.isChain_lin (C := (P ν).C) (D := (P ν).C) (Lf ν).φ_endo).comp
              (P ν).hu) i y :=
              (WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply _ _ i _).symm
          _ = WeilConjectures.TraceFormula.Model.Cx.Hmap ((P ν).hu.comp (Lm.F_chain ν)) i y :=
              (WeilConjectures.TraceFormula.Model.Cx.Hmap_eq_of_htp _ _ (Lf ν).φ_htp i y).symm
          _ = _ := WeilConjectures.TraceFormula.Model.Cx.Hmap_comp_apply _ _ i y
      apply (Hu ν i).injective
      refine ((Hu ν i).apply_symm_apply _).trans ?_
      refine (Lm.e_frob ν i x).trans ?_
      refine (congrArg (WeilConjectures.TraceFormula.Model.Cx.Hmap (Lm.F_chain ν) i) hy.symm).trans ?_
      exact key.symm.trans (congrArg (fun z ↦ Hu ν i (WeilConjectures.TraceFormula.MatCx.Hendo (Lf ν).φ_endo i z)) hy'.symm) }

end Assembly

end WeilConjectures.TraceFormula.Glue

end


