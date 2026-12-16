-- Prove2me | Definitions.hex_76.hex_27.Def_OAIQ844VE000
-- name    : OAIQ844VE000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:46:24.018473+00:00
-- url     : https://prove2.me/theorems/7627f9e7-c9f5-57aa-b148-8afaece29e81
-- title:
--   Definitions bundle OAIQ844VE000 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1236 declarations of OpenAI's Lean: 274 definitions, 44 inductive types or structures, 58 instances and 860 theorems. The definitions and types are `AlgebraicGeometry.A1`, `AlgebraicGeometry.A1.coord`, `AlgebraicGeometry.A1.lift`, `AlgebraicGeometry.A1.ptEquiv`, `AlgebraicGeometry.AChart.Descends`, `AlgebraicGeometry.AChart.Plot`, `AlgebraicGeometry.AChart.pullback`, `AlgebraicGeometry.AffineSpace.blow`, `AlgebraicGeometry.AffineSpace.blowCoords`, `AlgebraicGeometry.AffineSpace.coordIdeal`, `AlgebraicGeometry.AffineSpace.coordSpan`, `AlgebraicGeometry.AffineSpace.homOfRaw`, `AlgebraicGeometry.AffineSpace.pt`, `AlgebraicGeometry.AffineSpace.ptCoord`, `AlgebraicGeometry.AffineSpace.raw`, `AlgebraicGeometry.BoxProjective`, `AlgebraicGeometry.BoxProjective.mark`, `AlgebraicGeometry.Gm`, `AlgebraicGeometry.Gm.coord`, `AlgebraicGeometry.Gm.lift`, `AlgebraicGeometry.Gm.openEmbedding`, `AlgebraicGeometry.Gm.toA1`, `AlgebraicGeometry.IsAffineOpen.genericPt`, `AlgebraicGeometry.IsSFT`, `AlgebraicGeometry.PSpace.Atlas`, `AlgebraicGeometry.PSpace.HasCoords`, `AlgebraicGeometry.PSpace.HasCoords.line`, `AlgebraicGeometry.PSpace.HasCoords.unit`, `AlgebraicGeometry.PSpace.O1`, `AlgebraicGeometry.PSpace.X`, `AlgebraicGeometry.PSpace.Xatlas`, `AlgebraicGeometry.PSpace.atlas`, `AlgebraicGeometry.PSpace.chart`, `AlgebraicGeometry.PSpace.chartEquiv`, `AlgebraicGeometry.PSpace.frac`, `AlgebraicGeometry.PSpace.into`, `AlgebraicGeometry.PSpace.ofAffine`, `AlgebraicGeometry.PSpace.projAtlas`, `AlgebraicGeometry.PSpace.ratio`, `AlgebraicGeometry.PSpace.relChart` and 278 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_PBC_Chow`, `Transcendence_Deep_ProjectiveLine_Global`, `Transcendence_Deep_ProjectiveLine_Gm`, `Transcendence_Deep_ProjectiveLine_Line`, `Transcendence_Geo_Blowup_AffineSpace`, `Transcendence_Geo_Blowup_Atlas`, `Transcendence_Geo_Blowup_Basic`, `Transcendence_Geo_Blowup_Construction`, `Transcendence_Geo_Ideal_AffineSpace`, `Transcendence_Geo_Ideal_Basic`, `Transcendence_Geo_Ideal_Defs`, `Transcendence_Geo_Ideal_FG`, `Transcendence_Geo_Ideal_Point`, `Transcendence_Geo_Ideal_Smooth`, `Transcendence_Geo_Ideal_Sp`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_Map`, `Transcendence_Geo_ModSh_Sections`, `Transcendence_Geo_ModSh_Top`, `Transcendence_Geo_ModSh_TopMap`, `Transcendence_Geo_Point_AChart`, `Transcendence_Geo_Point_Basic`, `Transcendence_Geo_Point_Cart`, `Transcendence_Geo_Point_Density`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Point_SFT`, `Transcendence_Geo_Point_Yoneda`, `Transcendence_Geo_Proj_AppLE`, `Transcendence_Geo_Proj_Chart`, `Transcendence_Geo_Proj_Defs`, `Transcendence_Geo_Proj_Line`, `Transcendence_Geo_Proj_LinePull`, `Transcendence_Geo_Proj_LineScheme`, `Transcendence_Geo_Proj_Segre`, `Transcendence_Geo_Proj_Tautological`, `Transcendence_Geo_Proj_UnitOpen`, `Transcendence_Geo_Scheme_Sheaf`, `Transcendence_Geo_Scheme_Stalk`, `Transcendence_Geo_Smooth_A1`, `Transcendence_Geo_Smooth_Affine`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Defs`, `Transcendence_Geo_Smooth_Lift`, `Transcendence_Geo_Smooth_RegularSmooth`, `Transcendence_Geo_Smooth_RingBasic`, `Transcendence_Geo_Smooth_RingCriterion`, `Transcendence_Geo_Smooth_RingDefs`, `Transcendence_Geo_Smooth_SNCBasic`, `Transcendence_Geo_Smooth_SNCDefs`, `Transcendence_Geo_TopSite_Basic`, `Transcendence_Geo_TopSite_Local`, `Transcendence_Geo_TopSite_Reg`, `Transcendence_Geo_Topos_Basic`, `Transcendence_Geo_Topos_Defs`, `Transcendence_Geo_Topos_Geom`, `Transcendence_Shared_AffineDimension`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE018`, `OAIQ844VE019`, `OAIQ844VE020`, `OAIQ844VE021`, `OAIQ844VE022`, `OAIQ844VE023`, `OAIQ844VE024`, `OAIQ844VE025`, `OAIQ844VE026`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE041` and `OAIQ844VE042`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

section
-- module Solutions.OAIQ844VE.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points of a scheme

We use the syntax `X.pt A` for the type of A-valued points of X.
Working with the functor of points lets us do diagram chases with schemes
by elementwise reasoning over variable rings.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

namespace Sp

@[simp] theorem map_id : map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _

@[reassoc]
theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = map g ≫ map f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

@[simp] theorem pre_map (f : A →+* B) : pre (map f) = f :=
  congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))

@[simp] theorem map_pre (f : Sp B ⟶ Sp A) : map (pre f) = f :=
  Spec.map_preimage f

end Sp

attribute [ext] Scheme.pt

attribute [instance] OAI.NumberTheory.Vojta.Geometry.ReductionModel.proper

namespace Scheme.pt

lemma hom_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).hom = x.hom ≫ f := rfl

lemma hom_map (x : X.pt A) (g : A →+* B) :
    (x.map g).hom = Sp.map g ≫ x.hom := rfl

@[simp] lemma pt_id (x : X.pt A) : Scheme.Hom.pt (𝟙 X) x = x := by
  apply Scheme.pt.ext
  rw [hom_pt, Category.comp_id]

@[simp] lemma pt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pt A) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm

@[simp] lemma pt_map (f : X ⟶ Y) (x : X.pt A) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)

@[simp] lemma map_id (x : X.pt A) : x.map (RingHom.id A) = x := by
  apply Scheme.pt.ext
  rw [hom_map, Sp.map_id, Category.id_comp]

@[simp] lemma map_map (x : X.pt A) (f : A →+* B) (g : B →+* C) :
    (x.map f).map g = x.map (g.comp f) := by
  apply Scheme.pt.ext
  rw [hom_map, hom_map, hom_map, Sp.map_comp, Category.assoc]

end Scheme.pt

namespace Sp

lemma hom_pt (f : R →+* A) : (pt f).hom = map f := rfl

@[simp] lemma pt_toRingHom (x : (Sp R).pt A) : pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)

@[simp] lemma toRingHom_pt (f : R →+* A) : (pt f).toRingHom = f :=
  pre_map _

@[simp] lemma pt_map (f : R →+* A) (g : A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm

@[simp] lemma map_pt (g : R →+* S) (x : (Sp S).pt A) :
    (map g).pt x = pt (x.toRingHom.comp g) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt, hom_pt, map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]

@[simp] lemma toRingHom_map (x : (Sp R).pt A) (g : A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom := by
  rw [← pt_toRingHom x, pt_map, toRingHom_pt, toRingHom_pt]

def ptEquiv : (Sp R).pt A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Stalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise regular functions on a scheme

We use Mathlib's scheme and structure sheaf unchanged. For faster elaboration,
`X.Os x` is a short synonym for the stalk of the structure sheaf at `x`.
We also work pointwise: a raw function (`X.Raw`) assigns each point an arbitrary
element of its stalk. There is a local predicate `X.RegAt` of regularity at a point.
-/

section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology

variable (X : Scheme.{u})

instance instIsLocalRingOs (x : X) : IsLocalRing (X.Os x) := by
  exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)

open Classical in
/-- Raw function associated to a section; zero outside its domain. -/
def rawOf (U : X.Opens) (t : Γ(X, U)) : X.Raw :=
  fun x ↦ if h : x ∈ U then X.germOs U x h t else 0

variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Variant with specified target point (easier to rewrite). -/
def Hom.mapOs' (x : X) (y : Y) (h : f x = y) : Y.Os y →+* X.Os x :=
  h ▸ f.mapOs x

namespace Hom

instance instIsLocalHomOsCoeContinuousMapCarrierCarrierCommRingCatHomTopCatBaseRingHomMapOs (x : X) : IsLocalHom (f.mapOs x) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom

lemma mapOs_germOs (U : Y.Opens) (x : X) (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s

lemma rawMap_apply (s : Y.Raw) (x : X) :
    f.rawMap s x = f.mapOs x (s (f x)) := rfl

lemma id_mapOs (x : X) : (𝟙 X : X ⟶ X).mapOs x = RingHom.id (X.Os x) :=
  CommRingCat.hom_ext_iff.mp (stalkMap_id X x)

lemma comp_mapOs (x : X) :
    (f ≫ g).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)

@[simp] lemma id_rawMap (X : Scheme.{u}) : (𝟙 X : X ⟶ X).rawMap = RingHom.id X.Raw := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_mapOs x) _

@[simp] lemma comp_rawMap : (f ≫ g).rawMap = f.rawMap.comp g.rawMap := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _

end Hom

variable (X)

lemma germOs_res {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    X.germOs U x hx (X.presheaf.map i.op s) =
      X.germOs V x (i.le hx) s :=
  X.presheaf.germ_res_apply i x hx s

lemma exists_germOs_eq {x : X} (a : X.Os x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)), X.germOs U x hx s = a :=
  X.presheaf.exists_germ_eq a

lemma rawOf_apply {U : X.Opens} (t : Γ(X, U)) {x : X} (hx : x ∈ U) :
    X.rawOf U t x = X.germOs U x hx t := OAI.dite_eq_left hx

lemma regOn_rawOf (U : X.Opens) (t : Γ(X, U)) : X.RegOn U (X.rawOf U t) :=
  fun _ hx ↦ ⟨U, hx, t, fun _ hy ↦ X.rawOf_apply t hy⟩

lemma germOs_ext {U : X.Opens} {s t : Γ(X, U)}
    (h : ∀ y hy, X.germOs U y hy s = X.germOs U y hy t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t h

lemma exists_regAt {x : X} (a : X.Os x) : ∃ s : X.Raw, X.RegAt x s ∧ s x = a := by
  obtain ⟨U, hx, t, rfl⟩ := X.exists_germOs_eq a
  exact ⟨_, X.regOn_rawOf U t x hx, X.rawOf_apply t hx⟩

variable {X} {x : X} {s t : X.Raw}

lemma RegAt.eventually (h : X.RegAt x s) : ∀ᶠ y in 𝓝 x, X.RegAt y s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U, hy, a, ha⟩

lemma RegAt.exists_mem (h : X.RegAt x s) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : ∀ y ∈ U, P y) (a : Γ(X, U)),
      ∀ y hy, s y = X.germOs U y hy a := by
  obtain ⟨V, hx, a, ha⟩ := h
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i : (⟨U, op⟩ : X.Opens) ⟶ V := homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U, op⟩, hx, fun _ hy ↦ (hU hy).2, X.presheaf.map i.op a, fun y hy ↦
    (ha y (i.le hy)).trans (X.germOs_res i y hy a).symm⟩

lemma RegAt.congr (h : X.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) : X.RegAt x t := by
  obtain ⟨U, hx, hU, a, ha⟩ := h.exists_mem e
  exact ⟨U, hx, a, fun y hy ↦ (hU y hy).symm.trans (ha y hy)⟩

lemma RegAt.eventuallyEq (hs : X.RegAt x s) (ht : X.RegAt x t) (h : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  rw [ha x hxU, hb x hxV] at h
  obtain ⟨W, hx, i, j, h'⟩ := X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy), hb y (j.le hy), ← X.germOs_res i y hy, ← X.germOs_res j y hy, h']

lemma RegOn.exists_section {U : X.Opens} (h : X.RegOn U s) :
    ∃ a : Γ(X, U), ∀ y hy, X.germOs U y hy a = s y := by
  choose V hx hV b hb using fun x : U ↦
    (h x x.2).exists_mem (P := (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x : U) : V x ⟶ U := homOfLE fun _ hy ↦ hV x _ hy
  have cov : U ≤ ⨆ x, V x := fun y hy ↦
    le_iSup V (⟨y,hy⟩ : U) (hx ⟨y,hy⟩)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply X.germOs_ext
    intro z hz
    refine (X.germOs_res (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.germOs_res (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a, fun y hy ↦ ?_⟩
  let x : U := ⟨y,hy⟩
  erw [← X.germOs_res (i x) y (hx x)]
  exact (congrArg _ (ha x)).trans (hb x y _).symm

def RegOn.sectionOf {U : X.Opens} (h : X.RegOn U s) : Γ(X, U) :=
  h.exists_section.choose

@[simp]
lemma RegOn.germOs_sectionOf {U : X.Opens} (h : X.RegOn U s) (y : X) (hy : y ∈ U) :
    X.germOs U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy

lemma RegAt.map (x : X) {s : Y.Raw} (h : Y.RegAt (f x) s) : X.RegAt x (f.rawMap s) := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨f ⁻¹ᵁ U, hx, f.app U a, fun y hy ↦ by
    rw [f.rawMap_apply, ha (f y) hy]
    erw [f.mapOs_germOs]⟩

lemma RegOn.map {U : Set Y} {s : Y.Raw} (h : Y.RegOn U s) :
    X.RegOn (f ⁻¹' U) (f.rawMap s) :=
  fun x hx ↦ (h (f x) hx).map f x

lemma RegOn.mono {U V : Set X} (h : X.RegOn U s) (le : V ⊆ U) : X.RegOn V s :=
  fun y hy ↦ h y (le hy)

lemma RegAt.exists_regOn (h : X.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ X.RegOn U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩

lemma RegAt.exists₂ (hs : X.RegAt x s) (ht : X.RegAt x t) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a b : Γ(X, U)),
      (∀ y hy, s y = X.germOs U y hy a) ∧ ∀ y hy, t y = X.germOs U y hy b := by
  obtain ⟨U, hx, h, a, ha⟩ := hs.exists_mem ht.eventually
  have h : X.RegOn U t := h
  exact ⟨U, hx, a, h.sectionOf, ha, fun y hy ↦ (h.germOs_sectionOf y hy).symm⟩

variable {U : Set X}

lemma RegAt.neg (hs : X.RegAt x s) : X.RegAt x (-s) := by
  obtain ⟨U, hx, a, ha⟩ := hs
  exact ⟨U, hx, -a, fun y hy ↦ by rw [Pi.neg_apply, ha y hy, map_neg]⟩

lemma RegAt.add (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s + t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a + b, fun y hy ↦ by rw [Pi.add_apply, ha y hy, hb y hy, map_add]⟩

lemma RegOn.add (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s + t) :=
  fun y hy ↦ (hs y hy).add (ht y hy)

lemma RegAt.mul (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s * t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a * b, fun y hy ↦ by rw [Pi.mul_apply, ha y hy, hb y hy, map_mul]⟩

lemma RegOn.mul (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s * t) :=
  fun y hy ↦ (hs y hy).mul (ht y hy)

variable (X)

@[simp] lemma regAt_zero (x : X) : X.RegAt x 0 :=
  ⟨⊤, trivial, 0, fun _ _ ↦ (map_zero _).symm⟩

@[simp] lemma regAt_one (x : X) : X.RegAt x 1 :=
  ⟨⊤, trivial, 1, fun _ _ ↦ (map_one _).symm⟩

@[simp] lemma regOn_zero (U : Set X) : X.RegOn U 0 := fun y _ ↦ X.regAt_zero y

@[simp] lemma regOn_one (U : Set X) : X.RegOn U 1 := fun y _ ↦ X.regAt_one y

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

instance instMonoHomOsPtOs (y : X) : Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))

lemma ptOs_map_injective (y : X) :
    Function.Injective ((X.ptOs y).map : (X.Os y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this

lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

@[simp] lemma support_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).support = f x.support := rfl

@[simp] lemma support_ptOs (y : X) : (X.ptOs y).support = y :=
  fromSpecStalk_closedPoint

lemma support_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] :
    (x.map f).support = x.support :=
  congrArg x.hom (Spec_closedPoint (f := CommRingCat.ofHom f))

lemma specializes_support (x : X.pt A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous


/-- Evaluation at a specified stalk, mitigating casts. -/
def evalOs' (x : X.pt A) (y : X) (h : x.support = y) : X.Os y →+* A :=
  h ▸ x.evalOs

@[simp] lemma ptOs_map_evalOs (x : X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)

@[simp] lemma ptOs_map_evalOs' (x : X.pt A) (y : X) (h : x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x

@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.Os y →+* A)
    (h : ((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)

@[simp] lemma evalOs'_ptOs (y : X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)

lemma evalOs'_pt (f : X ⟶ Y) (x : X.pt A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k) := by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x := ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs) := congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _

lemma evalOs_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support) :=
  evalOs'_pt f x _ _ rfl rfl

lemma evalOs'_map (x : X.pt A) (f : A →+* B) (y : X)
    (h : x.support = y) (k : (x.map f).support = y) :
    (x.map f).evalOs' y k = f.comp (x.evalOs' y h) := by
  apply ptOs_map_injective
  rw [ptOs_map_evalOs', ← map_map, ptOs_map_evalOs']

lemma eval_def' (x : X.pt A) (y : X) (h : x.support = y) (s : X.Raw) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl

lemma eval_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s) := by
  rw [eval_def' (f.pt x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl

lemma eval_map_of_support_eq (x : X.pt A) (f : A →+* B) (s : X.Raw)
    (k : (x.map f).support = x.support) :
    (x.map f).eval s = f (x.eval s) := by
  rw [eval_def' _ _ k, x.evalOs'_map f _ rfl]
  rfl

lemma eval_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] (s : X.Raw) :
    (x.map f).eval s = f (x.eval s) :=
  x.eval_map_of_support_eq f s (x.support_map f)

@[simp] lemma eval_ptOs (y : X) (s : X.Raw) : (X.ptOs y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]

end pt

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Sp

lemma raw_apply (r : R) (x : Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r := rfl

lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r) := by
  let φ := ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h : (Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl

lemma raw_injective : Function.Injective (raw : R → _) := by
  intro r s h
  apply global.injective
  apply (Sp R).germOs_ext
  intro x hx
  rw [← raw_eq_germ, ← raw_eq_germ, h]

lemma exists_raw (s : (Sp R).Raw) (hs : (Sp R).RegOn Set.univ s) : ∃ r, raw r = s := by
  obtain ⟨t, ht⟩ := Scheme.RegOn.exists_section (U := ⊤) hs
  obtain ⟨r, rfl⟩ := global.surjective t
  exact ⟨r, funext fun x => (raw_eq_germ r x).trans (ht x trivial)⟩

lemma regAt_raw (r : R) (x : Sp R) : (Sp R).RegAt x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩

@[simp] lemma eval_raw [IsLocalRing A] (x : (Sp R).pt A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl

end Sp

namespace Scheme.Hom

lemma spCoord_def (f : X ⟶ Sp R) (r : R) :
    f.spCoord r = f.rawMap (Sp.raw r) := rfl

lemma regAt_spCoord (f : X ⟶ Sp R) (r : R) (x : X) : X.RegAt x (f.spCoord r) :=
  (Sp.regAt_raw r (f x)).map f x

@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)

lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)

lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    (f ≫ Sp.map g).spCoord a = f.spCoord (g a) := by
  funext x
  rw [spCoord_apply, spCoord_apply, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
    RingHom.comp_apply]

lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s := by
  have h : X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]

lemma exists_spCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    ∃ f : X ⟶ Sp R, f.spCoord = r := by
  have h' (a : R) : ∃ s, X.toSpecΓ.spCoord s = r a := by
    obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (h a)
    exact ⟨s, funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi : Function.Injective X.toSpecΓ.spCoord := by
    intro s t e
    apply X.germOs_ext
    intro x _
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ, e]
  choose s hs using h'
  let g : R →+* Γ(X, ⊤) :=
    { toFun := s
      map_zero' := hi (by simp only [hs, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hs])
      map_one' := hi (by simp only [hs, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hs]) }
  exact ⟨X.toSpecΓ ≫ Sp.map g,
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩

def ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) : X ⟶ Sp R :=
  (exists_spCoord r h).choose

@[simp] lemma spCoord_ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    (ofSpCoord r h).spCoord = r :=
  (exists_spCoord r h).choose_spec

end Scheme.Hom

namespace Scheme.pt

lemma pt_hom (x : X.pt A) (f : A →+* B) : x.hom.pt (Sp.pt f) = x.map f := rfl

lemma pt_hom_id (x : X.pt A) : x.hom.pt (Sp.pt (RingHom.id A)) = x :=
  x.map_id

variable [IsLocalRing A] [IsLocalRing B]

lemma eval_map_of_reg (x : X.pt A) (f : A →+* B)
    (s : X.Raw) (hs : X.RegAt x.support s) :
    (x.map f).eval s = f (x.eval s) := by
  have hs' : (Sp A).RegOn Set.univ (x.hom.rawMap s) := by
    obtain ⟨U, hU, h⟩ := hs.exists_regOn
    exact fun i _ => (h _ ((x.specializes_support i).mem_open U.isOpen hU)).map x.hom i
  obtain ⟨a, ha⟩ := Sp.exists_raw _ hs'
  have hx : x.eval s = a := calc
    _ = (x.hom.pt (Sp.pt (RingHom.id A))).eval s := by rw [pt_hom_id]
    _ = _ := by rw [eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]; rfl
  rw [hx, ← pt_hom, eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]

end Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_ProjectiveLine_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global sections and functor of points

Thin API to compute on global sections via unbundled points of schemes.
* `Sp.adj`: adjunction for affine schemes.
* `x.evalΓ`: evaluation of global sections at a point.
* `f.unitMap`: pullback of global units.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]

namespace Sp

@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r

@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x

/-- Γ-Sp adjunction with unbundled rings. -/
def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))

lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl

@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl

@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]

@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]

lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj (f ≫ g) r = f.appTop (adj g r) := rfl

@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj (f ≫ map g) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]

end Sp

namespace Scheme.pt

/-- Evaluation on global sections at a point. -/
def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom

lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _

@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)

end Scheme.pt

namespace Scheme.Hom

/-- Pullback of global units. -/
def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom

@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl

@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl

@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    (f ≫ g).unitMap u = f.unitMap (g.unitMap u) := rfl

end Scheme.Hom

namespace Scheme.pt

/-- Evaluation of global units at a point. -/
def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom

@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl

@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)

end Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_AppLE
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal property of affine opens

`IsAffineOpen.exists_appLE`, `IsAffineOpen.appLE_hom_ext`: if `U` is an
affine open of `Y`, a morphism `f : X ⟶ Y` landing in `U` is equivalent
to a morphism `Γ(Y, U) ⟶ Γ(X, ⊤)`, by `f.appLE`.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace Scheme.Hom

lemma appLE_top (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_rfl = f.appTop :=
  f.appLE_eq_app

@[reassoc]
lemma appLE_appTop (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ h ≫ f.appTop = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) := by
  erw [← appLE_top, appLE_comp_appLE]

lemma appLE_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appTop (g.appLE U ⊤ h s) = (f ≫ g).appLE U ⊤ (fun _ _ ↦ h trivial) s :=
  ConcreteCategory.congr_hom (appLE_appTop f g U h) s

lemma appLE_congr_hom {f g : X ⟶ Y} (e : f = g) {U V} (hf : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V (e ▸ hf) := by cases e; rfl

end Scheme.Hom

lemma Scheme.Opens.topIso_inv_eq_appLE (U : Y.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  rw [U.ι_appLE, topIso_inv]
  rfl

namespace Scheme.Opens

/-- Lift a map landing in `U`. -/
def liftHom (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) : X ⟶ U :=
  IsOpenImmersion.lift U.ι f (by rw [U.range_ι]; rintro _ ⟨x, rfl⟩; exact hf trivial)

@[reassoc (attr := simp)]
lemma liftHom_ι (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.liftHom f hf ≫ U.ι = f :=
  IsOpenImmersion.lift_fac ..

@[reassoc]
lemma topIso_inv_liftHom_appTop (U : Y.Opens) (f : X ⟶ Y) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    U.topIso.inv ≫ (U.liftHom f hf).appTop = f.appLE U ⊤ hf := by
  rw [topIso_inv_eq_appLE, Hom.appLE_appTop]
  exact Hom.appLE_congr_hom (U.liftHom_ι ..) _

lemma topIso_inv_liftHom_appTop_apply (U : Y.Opens) (f : X ⟶ Y)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    (U.liftHom f hf).appTop (U.topIso.inv s) = f.appLE U ⊤ hf s :=
  ConcreteCategory.congr_hom (U.topIso_inv_liftHom_appTop f hf) s

end Scheme.Opens

namespace IsAffineOpen

open Scheme

variable {U : Y.Opens}

theorem appLE_hom_ext (hU : IsAffineOpen U) {f g : X ⟶ Y}
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U)
    (h : f.appLE U ⊤ hf = g.appLE U ⊤ hg) : f = g := by
  rw [← U.liftHom_ι _ hf, ← U.liftHom_ι _ hg]
  have : IsAffine U := hU
  congr 1
  apply ext_of_isAffine
  rwa [← cancel_epi U.topIso.inv, U.topIso_inv_liftHom_appTop,
    U.topIso_inv_liftHom_appTop]

theorem exists_appLE (hU : IsAffineOpen U) (φ : Γ(Y, U) ⟶ Γ(X, ⊤)) :
    ∃ f : X ⟶ Y, ∃ hf : ⊤ ≤ f ⁻¹ᵁ U, f.appLE U ⊤ hf = φ := by
  let g := X.toSpecΓ ≫ Spec.map φ ≫ hU.isoSpec.inv
  refine ⟨g ≫ U.ι, fun x _ ↦ (g x).2, ?_⟩
  rw [← Hom.appLE_appTop _ _ _ U.ι_preimage_self.ge, ← U.topIso_inv_eq_appLE]
  dsimp only [g]
  rw [Hom.comp_appTop, Hom.comp_appTop, hU.isoSpec_inv_appTop, toSpecΓ_appTop]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ΓSpecIso_naturality]

end IsAffineOpen

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective space as a scheme: definitions

Foundations used e.g. in reductions to smooth projective varieties for paper 1.

* `PSpace`: projective space over ℤ, with structural map proper
* `IsProjective`, `IsQuasiProjective`: strong versions, with global embedding

Consequences such as `IsProjective.isProper` are explicit theorems, not global
instances, to limit typeclass search impact. The scheme definitions are in
universe 0 like the geometric statements elsewhere in this project.
-/

section

open CategoryTheory Limits
noncomputable section

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem PSpace.eq_proj (ι : Type) :
    PSpace ι = Proj (MvPolynomial.homogeneousSubmodule ι ℤ) := by rfl

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Chart
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical affine charts on projective space

* `PSpace.chart`: standard affine open
* `PSpace.ratio i j`: the section `xⱼ/xᵢ` on the i-th standard open
* the sections generate freely as a ℤ-algebra (omitting j = i)
* cocycle identities
* `PSpace.exists_hom_chart`, `PSpace.hom_ext_chart`: universal property of the chart
* `PSpace.relChart`, `PSpace.relRatio`: charts and ratios on the relative
  projective space `S × PSpace ι`.
* `PSpace.relChartIso`: identification with affine space
-/

section

open CategoryTheory
noncomputable section

namespace AlgebraicGeometry.PSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial HomogeneousLocalization

variable {ι : Type}
local notation "A" => MvPolynomial ι ℤ
local notation "𝒜" => homogeneousSubmodule ι ℤ

theorem x_mem (i : ι) : _root_.MvPolynomial.X i ∈ 𝒜 1 := isHomogeneous_X _ _

/-- Scaling formula for homogeneous polynomials, in the form convenient
for comparing two evaluations. -/
theorem hom_eval_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    (f g : MvPolynomial σ R →+* S)
    (t : S) (hC : ∀ r, f (C r) = g (C r))
    (hX : ∀ i, f (_root_.MvPolynomial.X i) = t * g (_root_.MvPolynomial.X i)) :
    f p = t ^ d * g p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [monomial_eq, map_mul, map_mul, hC]
  simp only [Finsupp.prod, map_prod, map_pow, hX, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hp (mem_support_iff.mp he)]
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  rw [mul_left_comm]

section
variable (i j : ι)

@[expose] def frac (i j : ι) : Away 𝒜 (_root_.MvPolynomial.X i) :=
  HomogeneousLocalization.mk ⟨1, ⟨_root_.MvPolynomial.X j, x_mem j⟩, ⟨_root_.MvPolynomial.X i, x_mem i⟩, Submonoid.mem_powers _⟩

lemma val_frac : (frac i j).val =
    IsLocalization.mk' _ (_root_.MvPolynomial.X j) (⟨_root_.MvPolynomial.X i, Submonoid.mem_powers _⟩ :
      Submonoid.powers (_root_.MvPolynomial.X i : A)) := by
  rw [frac, val_mk, Localization.mk_eq_mk']

lemma frac_self : frac i i = 1 := by
  apply val_injective
  rw [val_frac, val_one]
  exact IsLocalization.mk'_self _ _

local notation "B" => MvPolynomial {j : ι // j ≠ i} ℤ

@[expose] def into : B →+* Away 𝒜 (_root_.MvPolynomial.X i) :=
  eval₂Hom (Int.castRingHom _) (fun j ↦ frac i j)

lemma into_X (j : {j : ι // j ≠ i}) :
    into i (_root_.MvPolynomial.X j) = frac i j :=
  eval₂_X _ _ _

theorem bijective_into : Function.Bijective (into i) := by
  classical
  let f : A →+* B := eval₂Hom (Int.castRingHom _)
    (fun j ↦ if h : j = i then 1 else _root_.MvPolynomial.X ⟨j, h⟩)
  have fi : f (_root_.MvPolynomial.X i) = 1 := by simp [f]
  have fj (j : {j : ι // j ≠ i}) : f (_root_.MvPolynomial.X j.val) = _root_.MvPolynomial.X j := by simp [f, j.property]
  let D := Away 𝒜 (_root_.MvPolynomial.X i)
  let L := Localization (Submonoid.powers (_root_.MvPolynomial.X i : A))
  have hf : IsUnit (f (_root_.MvPolynomial.X i)) := fi.symm ▸ isUnit_one
  constructor
  · let g : D →+* B := (IsLocalization.Away.lift _ hf).comp (algebraMap D L)
    suffices h : g.comp (into i) = RingHom.id B from
      Function.LeftInverse.injective (f := into i) (g := g) (RingHom.congr_fun h)
    apply ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro j
      change IsLocalization.Away.lift _ hf ((into i (_root_.MvPolynomial.X j)).val) = _root_.MvPolynomial.X j
      rw [into_X, val_frac]
      rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
      change _ = f (_root_.MvPolynomial.X i) * _
      rw [fj, fi, one_mul]
  · intro z
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective 𝒜 (x_mem i) z
    use f p
    symm
    apply val_injective
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    have hp' : p.IsHomogeneous n := by
      rw [smul_eq_mul, mul_one] at hp
      exact hp
    let g := (algebraMap D L).comp ((into i).comp f)
    change algebraMap A L p = g p * algebraMap A L (_root_.MvPolynomial.X i ^ n)
    rw [map_pow, mul_comm]
    apply hom_eval_scale hp'
    · exact RingHom.congr_fun (RingHom.ext_int ((algebraMap A L).comp C) (g.comp C))
    · intro k
      change _ = _ * (into i (f (_root_.MvPolynomial.X k))).val
      by_cases h : k = i
      · rw [h, fi, map_one, val_one, mul_one]
      rw [fj ⟨k, h⟩, into_X, val_frac, mul_comm]
      exact (IsLocalization.mk'_spec _ _ _).symm

end

-- For transporting along PSpace.eq_proj.
structure Atlas (σ : Type) (S : Scheme.{0}) where
  U : σ → S.Opens
  r : (i : σ) → σ → Γ(S, U i)
  iso : ∀ i : σ, MvPolynomial { j : σ // j ≠ i } ℤ ≃+* Γ(S, U i)
  cover : ⨆ i, U i = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  r_self : ∀ i, r i i = 1
  iso_X : ∀ i j, iso i (_root_.MvPolynomial.X j) = r i j
  unit : ∀ i j x (hi : x ∈ U i), IsUnit (S.presheaf.germ _ x hi (r i j)) ↔ x ∈ U j
  cocycle : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j),
    (S.presheaf.germ _ x hi (r i j)) * (S.presheaf.germ _ x hj (r j k))
      = S.presheaf.germ _ x hi (r i k)

@[expose] def sec (i j : ι) : Γ(Proj 𝒜, Proj.basicOpen 𝒜 (_root_.MvPolynomial.X i)) :=
  Proj.awayToSection 𝒜 _ (frac i j)

theorem cover :
    ⨆ i, Proj.basicOpen 𝒜 (_root_.MvPolynomial.X i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨_, x_mem i⟩) ?_
  refine top_le_iff.mp ?_
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [← Int.cast_id (n := n), map_intCast]
    exact intCast_mem _ _
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

local instance instIsPrimeMvPolynomialIntToIdealNatSubmoduleAsHomogeneousIdeal (x : ProjectiveSpectrum 𝒜) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime

def φ (x : ProjectiveSpectrum 𝒜) :
    ((Proj 𝒜).presheaf.stalk x) ≃+* AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal :=
  Proj.stalkIso' 𝒜 x

theorem val_germ_sec (i j : ι) (x : ProjectiveSpectrum 𝒜)
    (h : x ∈ Proj.basicOpen 𝒜 (_root_.MvPolynomial.X i)) :
    (φ x ((Proj 𝒜).presheaf.germ _ x h (sec i j))).val =
      IsLocalization.mk' _ (_root_.MvPolynomial.X j) (⟨_root_.MvPolynomial.X i, h⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
  refine Eq.trans (congrArg val (Proj.stalkIso'_germ 𝒜 _ x h (sec i j))) ?_
  refine Eq.trans (ProjectiveSpectrum.Proj.awayToSection_apply _ (_root_.MvPolynomial.X i) (frac i j) ⟨x, h⟩) ?_
  rw [val_frac, IsLocalization.map_mk']
  rfl

theorem germ_sec_unit (i j : ι) (x : ProjectiveSpectrum 𝒜)
    (h : x ∈ Proj.basicOpen 𝒜 (_root_.MvPolynomial.X i)) :
    IsUnit ((Proj 𝒜).presheaf.germ _ x h (sec i j)) ↔ x ∈ Proj.basicOpen 𝒜 (_root_.MvPolynomial.X j) := by
  rw [← isUnit_map_iff (φ x), ← isUnit_iff_isUnit_val,
    val_germ_sec, IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

@[expose] def projAtlas : Atlas ι (Proj 𝒜) where
  U i := Proj.basicOpen 𝒜 (_root_.MvPolynomial.X i)
  r := sec
  iso i := (RingEquiv.ofBijective (into i) (bijective_into i)).trans
    ((Proj.basicOpenIsoAway 𝒜 (_root_.MvPolynomial.X i) (x_mem i) Nat.one_pos).commRingCatIsoToRingEquiv)
  cover := cover
  affine i := Proj.isAffineOpen_basicOpen 𝒜 (_root_.MvPolynomial.X i) (x_mem i) Nat.one_pos
  r_self i := by rw [sec, frac_self, map_one]
  iso_X i j := congrArg (fun z ↦ Proj.awayToSection 𝒜 (_root_.MvPolynomial.X i) z) (into_X i j)
  unit := germ_sec_unit
  cocycle i j k x hi hj := by
    apply (φ x).injective
    apply val_injective
    erw [map_mul, val_mul, val_germ_sec, val_germ_sec, val_germ_sec,
        ← IsLocalization.mk'_mul, mul_comm (_root_.MvPolynomial.X j), IsLocalization.mk'_mul,
        IsLocalization.mk'_self, mul_one]

@[expose] def atlas : Atlas ι (PSpace ι) :=
  (eq_proj ι).symm ▸ projAtlas

/-- Standard open subset of projective space. -/
def chart (i : ι) : (PSpace ι).Opens :=
  atlas.U i

/-- Standard ratio section `xⱼ/xᵢ` on `chart i`. -/
def ratio (i j : ι) : Γ(PSpace ι, chart i) :=
  atlas.r i j

/-- The sections of projective space on `chart i` form a polynomial ring. -/
def chartEquiv (i : ι) :
    MvPolynomial { j : ι // j ≠ i } ℤ ≃+* Γ(PSpace ι, chart i) :=
  atlas.iso i

variable (i j : ι)

theorem iSup_chart : ⨆ i : ι, chart i = ⊤ := atlas.cover

theorem exists_mem_chart (x : PSpace ι) : ∃ i, x ∈ chart i :=
  TopologicalSpace.Opens.mem_iSup.mp (by rw [iSup_chart]; exact trivial)

theorem isAffineOpen_chart : IsAffineOpen (chart i) := atlas.affine i

@[simp]
theorem ratio_self : ratio i i = 1 := atlas.r_self i

@[simp]
theorem chartEquiv_X (k : { j : ι // j ≠ i }) :
    chartEquiv i (_root_.MvPolynomial.X k) = ratio i k := atlas.iso_X i k

theorem isUnit_germ_ratio (x : PSpace ι) (hi : x ∈ chart i) :
    IsUnit ((PSpace ι).presheaf.germ _ x hi (ratio i j)) ↔ x ∈ chart j :=
  atlas.unit i j x hi

theorem germ_ratio_mul (k : ι) (x : PSpace ι) (hi : x ∈ chart i) (hj : x ∈ chart j) :
    (PSpace ι).presheaf.germ _ x hi (ratio i j) *
      (PSpace ι).presheaf.germ _ x hj (ratio j k)
    = (PSpace ι).presheaf.germ _ x hi (ratio i k) :=
  atlas.cocycle i j k x hi hj

end AlgebraicGeometry.PSpace

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)
local notation "Idx" => { j : ι // j ≠ i }

theorem hom_ext_chart {f g : T ⟶ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ chart i) (hg : ⊤ ≤ g ⁻¹ᵁ chart i)
    (h : ∀ j, j ≠ i → f.appLE _ ⊤ hf (ratio i j) = g.appLE _ ⊤ hg (ratio i j)) :
    f = g := by
  apply (isAffineOpen_chart i).appLE_hom_ext hf hg
  rw [← cancel_epi (chartEquiv i).toCommRingCatIso.hom]
  ext : 1
  apply ringHom_ext'
  · exact RingHom.ext_int _ _
  intro j
  change f.appLE _ _ _ (chartEquiv i (_root_.MvPolynomial.X j)) = g.appLE _ _ _ (chartEquiv i (_root_.MvPolynomial.X j))
  rw [chartEquiv_X]
  exact h _ j.2

theorem exists_hom_chart (v : Idx → Γ(T, ⊤)) :
    ∃ f : T ⟶ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ chart i,
    ∀ j : Idx, f.appLE _ ⊤ hf (ratio i j) = v j := by
  obtain ⟨f, hf, h⟩ := (isAffineOpen_chart i).exists_appLE
    ((chartEquiv i).toCommRingCatIso.inv ≫
      CommRingCat.ofHom (eval₂Hom (Int.castRingHom _) v))
  refine ⟨f, hf, fun j ↦ ?_⟩
  rw [h, ← chartEquiv_X]
  change eval₂ _ _ ((chartEquiv i).symm (chartEquiv i _)) = _
  rw [RingEquiv.symm_apply_apply, eval₂_X]

section Relative
variable (S)

/-- Relative chart. -/
abbrev relChart : (S ⨯ PSpace ι).Opens :=
  (prod.snd : S ⨯ PSpace ι ⟶ _) ⁻¹ᵁ chart i

/-- Ratio section on the relative chart. -/
@[expose]
def relRatio (j : ι) : Γ(S ⨯ PSpace ι, relChart S i) :=
  (prod.snd : S ⨯ _ ⟶ _).app _ (ratio i j)

@[simp]
theorem relRatio_self : relRatio S i i = 1 := by
  rw [relRatio, ratio_self, map_one]

variable {S}

theorem appLE_relRatio (f : T ⟶ S ⨯ PSpace ι) (U : T.Opens)
    (hf : U ≤ f ⁻¹ᵁ relChart S i) (j : ι) :
    f.appLE _ _ hf (relRatio S i j) =
      (f ≫ prod.snd).appLE (chart i) U hf (ratio i j) := by
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appLE f prod.snd (chart i) U hf) (ratio i j)).symm

theorem hom_ext_relChart {f g : T ⟶ S ⨯ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ relChart S i) (hg : ⊤ ≤ g ⁻¹ᵁ relChart S i)
    (h₁ : f ≫ prod.fst = g ≫ prod.fst)
    (h₂ : ∀ j, j ≠ i → f.appLE _ ⊤ hf (relRatio S i j) =
        g.appLE _ ⊤ hg (relRatio S i j)) :
    f = g := by
  refine prod.hom_ext h₁ (hom_ext_chart i hf hg ?_)
  simp only [appLE_relRatio] at h₂
  exact h₂

theorem exists_hom_relChart (g : T ⟶ S) (v : Idx → Γ(T, ⊤)) :
    ∃ f : T ⟶ S ⨯ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ relChart S i,
    f ≫ prod.fst = g ∧
    ∀ j : Idx, f.appLE _ _ hf (relRatio S i j) = v j := by
  obtain ⟨h, hh, hv⟩ := exists_hom_chart i v
  have hf : ⊤ ≤ prod.lift g h ⁻¹ᵁ relChart S i := by
    change ⊤ ≤ (prod.lift g h ≫ prod.snd) ⁻¹ᵁ chart i
    rwa [prod.lift_snd]
  refine ⟨_, hf, prod.lift_fst _ _, fun j ↦ ?_⟩
  erw [appLE_relRatio, Scheme.Hom.appLE_congr_hom (prod.lift_snd ..)]
  exact hv j

variable (S)

local notation "U" => relChart S i
local notation "p" => 𝔸(Idx; S) ↘ S

def relChartMap : (U).toScheme ⟶ 𝔸(Idx; S) :=
  AffineSpace.homOfVector ((U).ι ≫ prod.fst)
    (fun j ↦ (U).topIso.inv (relRatio S i j))

lemma relChartMap_over :
    relChartMap S i ≫ p = (U).ι ≫ prod.fst :=
  AffineSpace.homOfVector_over ..

lemma relChartMap_coord (j : Idx) :
    (relChartMap S i).appTop (AffineSpace.coord S j) =
      (U).topIso.inv (relRatio S i j) :=
  AffineSpace.homOfVector_appTop_coord ..

lemma relChartMap_iso : IsIso (relChartMap S i) := by
  refine isIso_of_yoneda_map_bijective _ fun Z ↦ ⟨?_, ?_⟩
  · intro f g h
    change f ≫ relChartMap S i = g ≫ relChartMap S i at h
    have hm (a : Z ⟶ U) : ⊤ ≤ (a ≫ (U).ι) ⁻¹ᵁ U :=
      fun x _ ↦ (a x).2
    rw [← cancel_mono (U).ι]
    apply hom_ext_relChart i (hm f) (hm g)
    · rw [Category.assoc, Category.assoc, ← relChartMap_over, ← Category.assoc,
        ← Category.assoc, h]
    · intro j hj
      have hz := congrArg (fun a ↦ Scheme.Hom.appTop a
        (AffineSpace.coord S (⟨j, hj⟩ : Idx))) h
      dsimp only at hz
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, CommRingCat.comp_apply, relChartMap_coord,
        (U).topIso_inv_eq_appLE, Scheme.Hom.appLE_appTop_apply,
        Scheme.Hom.appLE_appTop_apply] at hz
      exact hz
  · intro f
    obtain ⟨g, hg, h₁, h₂⟩ := exists_hom_relChart i (f ≫ p)
      (fun j ↦ f.appTop (AffineSpace.coord S j))
    refine ⟨(U).liftHom g hg, AffineSpace.hom_ext ?_ ?_⟩
    · rw [Category.assoc, relChartMap_over, (U).liftHom_ι_assoc, h₁]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, relChartMap_coord,
        (U).topIso_inv_liftHom_appTop_apply, h₂ j]

/-- Identification of the relative chart with affine space. -/
def relChartIso : (U).toScheme ≅ 𝔸(Idx; S) :=
  have := relChartMap_iso S i
  asIso (relChartMap S i)

@[reassoc]
theorem relChartIso_hom_over :
    (relChartIso S i).hom ≫ p = (U).ι ≫ prod.fst :=
  relChartMap_over S i

theorem relChartIso_hom_coord (j : Idx) :
    (relChartIso S i).hom.appTop (AffineSpace.coord S j) =
      (U).topIso.inv (relRatio S i j) :=
  relChartMap_coord S i j

/-- Inclusion of affine space in relative projective space. -/
@[expose] def ofAffine : 𝔸(Idx; S) ⟶ S ⨯ PSpace ι :=
  (relChartIso S i).inv ≫ (U).ι

instance instIsOpenImmersionOfAffine : IsOpenImmersion (ofAffine S i) := by unfold ofAffine; infer_instance

@[reassoc (attr := simp)]
theorem ofAffine_fst : ofAffine S i ≫ prod.fst = p := by
  rw [ofAffine, Category.assoc, ← relChartIso_hom_over, Iso.inv_hom_id_assoc]

@[simp] theorem opensRange_ofAffine : (ofAffine S i).opensRange = U := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (U).opensRange_ι

theorem preimage_ofAffine : ofAffine S i ⁻¹ᵁ U = ⊤ :=
  top_le_iff.mp fun x _ ↦ ((relChartIso S i).inv x).2

theorem ofAffine_ratio (j : Idx) :
    (ofAffine S i).appLE _ ⊤ (preimage_ofAffine S i).ge (relRatio S i j) =
      AffineSpace.coord S j := by
  unfold ofAffine
  rw [← Scheme.Hom.appLE_appTop _ _ _ (U).ι_preimage_self.ge, CommRingCat.comp_apply,
      ← (U).topIso_inv_eq_appLE, ← relChartIso_hom_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

end Relative

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_ProjectiveLine_Line
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projective line and coordinates

`ProjectiveLine S` is the relative projective line, an abbreviation for
`S ⨯ PSpace (Fin 2)`. This file provides an API including
* `π`, projection, and `map`, base change
* `chart S i`, the open of nonvanishing i-th coordinate (i = 0, 1)
* `ofAffine S i`, open immersion of affine line onto the i-th chart
* `ofPoly R i`, similarly with Spec polynomial ring as source
* `mk`, `Lands.coord`: morphisms landing in a chart ↔ global sections
* `zero`, `infty`, closed immersions complementary to chart one, zero resp.

Signs/order: chart 0 contains zero, coordinate x₁/x₀.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Projective line over a base scheme. -/
abbrev ProjectiveLine (S : Scheme.{0}) : Scheme.{0} := S ⨯ PSpace (Fin 2)

namespace ProjectiveLine

variable {S T X Y : Scheme.{0}}

/-- Projection of the projective line. -/
def π (S : Scheme.{0}) : ProjectiveLine S ⟶ S := prod.fst

/-! ## Charts -/

/-- The open of nonvanishing i-th coordinate. -/
def chart (S : Scheme.{0}) (i : Fin 2) : (ProjectiveLine S).Opens :=
  PSpace.relChart S i

/-- That a morphism lands in the i-th chart. -/
def Lands (f : X ⟶ ProjectiveLine S) (i : Fin 2) : Prop :=
  ⊤ ≤ f ⁻¹ᵁ chart S i

variable {i j : Fin 2}

lemma Lands.mem {f : X ⟶ ProjectiveLine S} (h : Lands f i) (x : X) :
    f x ∈ chart S i :=
  h (show x ∈ (⊤ : X.Opens) from trivial)

lemma Lands.comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    Lands (g ≫ f) i :=
  fun x _ => h.mem (g x)

/-! ## Coordinates -/

lemma rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide

lemma eq_rev_of_ne (h : i ≠ j) : j = i.rev := by revert i j; decide

/-- Coordinate section (ratio) on a chart. -/
def ratio (S : Scheme.{0}) (i : Fin 2) : Γ(ProjectiveLine S, chart S i) :=
  PSpace.relRatio S i i.rev

/-- The coordinate of a morphism landing in a chart. -/
def Lands.coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) : Γ(X, ⊤) :=
  f.appLE _ _ h (ratio S i)

lemma coord_congr {f g : X ⟶ ProjectiveLine S} (e : f = g)
    (hf : Lands f i) (hg : Lands g i) : hf.coord = hg.coord := by
  subst e
  rfl

lemma coord_comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    (h.comp g).coord = g.appTop h.coord :=
  (Scheme.Hom.appLE_appTop_apply ..).symm

lemma Lands.ext {f g : X ⟶ ProjectiveLine S} (hf : Lands f i) (hg : Lands g i)
    (h : f ≫ π S = g ≫ π S)
    (c : hf.coord = hg.coord) : f = g := by
  refine PSpace.hom_ext_relChart i hf hg h fun j hj => ?_
  rw [eq_rev_of_ne (Ne.symm hj)]
  exact c

/-! ## The affine line as a chart -/

/-- Inclusion of the i-th affine chart. -/
def ofAffine (S : Scheme.{0}) (i : Fin 2) : 𝔸(Unit; S) ⟶ ProjectiveLine S :=
  AffineSpace.reindex (fun _ => ()) S ≫ PSpace.ofAffine S i

lemma lands_PSpace (S : Scheme.{0}) (i : Fin 2) :
    Lands (S := S) (PSpace.ofAffine S i) i :=
  (PSpace.preimage_ofAffine S i).ge

lemma lands_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    Lands (ofAffine S i) i :=
  (lands_PSpace S i).comp _

@[reassoc (attr := simp)] lemma ofAffine_π (S : Scheme.{0}) (i : Fin 2) :
    ofAffine S i ≫ π S = 𝔸(Unit; S) ↘ S := by
  rw [ofAffine, π, Category.assoc, PSpace.ofAffine_fst, AffineSpace.reindex_over]

lemma coord_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    (lands_ofAffine S i).coord = AffineSpace.coord S () := by
  have h : (lands_PSpace S i).coord =
      AffineSpace.coord S (⟨i.rev, rev_ne i⟩ : {j // j ≠ i}) :=
    PSpace.ofAffine_ratio S i ⟨i.rev, rev_ne i⟩
  unfold ofAffine
  rw [coord_comp (lands_PSpace S i), h, AffineSpace.reindex_appTop_coord]

/-! ## Constructor -/

/-- Morphism to the projective line with a specified coordinate. -/
def mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) : X ⟶ ProjectiveLine S :=
  AffineSpace.homOfVector f (fun _ => x) ≫ ofAffine S i

lemma lands_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    Lands (mk i f x) i :=
  (lands_ofAffine ..).comp _

@[reassoc (attr := simp)] lemma mk_π (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    mk i f x ≫ π S = f := by
  rw [mk, Category.assoc, ofAffine_π, AffineSpace.homOfVector_over]

lemma coord_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    (lands_mk i f x).coord = x := by
  unfold mk
  rw [coord_comp (lands_ofAffine ..), coord_ofAffine, AffineSpace.homOfVector_appTop_coord]

lemma Lands.mk_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    mk i (f ≫ π S) h.coord = f :=
  (lands_mk ..).ext h (mk_π ..) (coord_mk ..)

@[reassoc] lemma comp_mk (i : Fin 2) (g : Y ⟶ X) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    g ≫ mk i f x = mk i (g ≫ f) (g.appTop x) := by
  refine ((lands_mk ..).comp g).ext (lands_mk ..) ?_ ?_
  · rw [Category.assoc, mk_π, mk_π]
  · rw [coord_comp (lands_mk ..), coord_mk, coord_mk]

lemma mk_inj (i : Fin 2) (f g : X ⟶ S) (x y : Γ(X, ⊤)) :
    mk i f x = mk i g y ↔ f = g ∧ x = y := by
  constructor
  · intro h
    refine ⟨(mk_π i f x).symm.trans ?_, ?_⟩
    · rw [h, mk_π]
    · simpa only [coord_mk] using coord_congr h (lands_mk ..) (lands_mk ..)
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Points -/

variable {A B : Type} [CommRing A] [CommRing B]

/-- Point with specified coordinate. -/
def mkPt (i : Fin 2) (s : S.pt A) (x : A) : (ProjectiveLine S).pt A :=
  ⟨mk i s.hom (Sp.global x)⟩

@[simp] lemma hom_mkPt (i : Fin 2) (s : S.pt A) (x : A) :
    (mkPt i s x).hom = mk i s.hom (Sp.global x) := rfl

@[simp] lemma π_pt_mkPt (i : Fin 2) (s : S.pt A) (x : A) :
    (π S).pt (mkPt i s x) = s :=
  Scheme.pt.ext (mk_π ..)

@[simp] lemma mkPt_map (i : Fin 2) (s : S.pt A) (x : A) (f : A →+* B) :
    (mkPt i s x).map f = mkPt i (s.map f) (f x) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_map, hom_mkPt, comp_mk, Sp.appTop_map_global, hom_mkPt, Scheme.pt.hom_map]

@[simp] lemma mkPt_inj (i : Fin 2) (s t : S.pt A) (x y : A) :
    mkPt i s x = mkPt i t y ↔ s = t ∧ x = y := by
  rw [Scheme.pt.ext_iff, hom_mkPt, hom_mkPt, mk_inj, ← Scheme.pt.ext_iff,
    Sp.global.injective.eq_iff]

/-! ## Zero and infinity -/

end ProjectiveLine

/-! ## Spec of a polynomial ring -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Density
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Schematic density, closure

* Maps to schematic images are schematically dominant.
* Lifting and uniqueness against separated and closed maps.
* A criterion for closure to give a model.
-/

section

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

variable {X Y Z W S T : Scheme.{u}}

namespace IsSchemeTheoreticallyDominant

lemma ker_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSchemeTheoreticallyDominant f] :
    (f ≫ g).ker = g.ker := by
  rw [Scheme.Hom.ker_comp, f.ker_eq_bot, Scheme.IdealSheafData.map_bot]

attribute [local simp] pullback.lift_fst pullback.lift_snd

end IsSchemeTheoreticallyDominant

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites presented by points; concrete model of sheaves

For Godement cohomology and its applications throughout OAI.NumberTheory.Transcendence, we use
sites with a specified jointly conservative family of points. The coverage then
needs no separate field: an object is covered iff all its point fibers are.

A sheaf is represented by sets at those points, with a notion of which families
on site objects ("charts") are sections. Besides being quite convenient for
manual proofs about stalks, this model lets us make inverse images, maps of
sites over points, Godement resolutions, etc. **strictly** functorial. This
is useful for computing cohomology on diagrams with minimal casting.

This file gives baseline data structures. Interop with standard mathlib site
notions is provided separately.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v

/-- A category ("charts") with a collection of flat functors to sets ("points").
We'll give it the topology of covers detected by the points. -/
structure Site where
  Obj : Type u
  [cat : Category.{0} Obj]
  pt : Type u
  ptOver : Obj → pt → Type
  map {U V : Obj} (f : U ⟶ V) (p : pt) : ptOver U p → ptOver V p
  map_id {U : Obj} (p : pt) (x : ptOver U p) : map (𝟙 U) p x = x
  map_comp {U V W : Obj} (f : U ⟶ V) (g : V ⟶ W) (p : pt) (x : ptOver U p) :
    map (f ≫ g) p x = map g p (map f p x)
  inhabited (p : pt) : ∃ U, Nonempty (ptOver U p)
  refine_pair {p : pt} {U V : Obj} (x : ptOver U p) (y : ptOver V p) :
    ∃ (W : Obj) (z : ptOver W p) (f : W ⟶ U) (g : W ⟶ V),
      map f p z = x ∧ map g p z = y
  refine_eq {U V : Obj} (f g : U ⟶ V) {p : pt} (x : ptOver U p) :
    map f p x = map g p x →
    ∃ (W : Obj) (z : ptOver W p) (i : W ⟶ U), map i p z = x ∧ i ≫ f = i ≫ g

attribute [instance] Site.cat
attribute [simp] Site.map_id Site.map_comp

/-- Type of (possibly discontinuous) sections of `A` over `U`. -/
abbrev Site.Fam (S : Site) (A : S.pt → Type*) (U : S.Obj) :=
  ∀ p, S.ptOver U p → A p

/-- The structure of a sheaf with given stalks. -/
structure Sheets {S : Site.{u}} (A : S.pt → Type v) where
  Good {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Good s) :
    Good (fun p y => s p (S.map f p y))
  locality {U : S.Obj} {s : S.Fam A U} (h : ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      Good (fun q z => s q (S.map f q z))) : Good s
  exists_good {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Good s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Good s) (ht : Good t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)

namespace Sheets

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}

/-- Global section predicate. -/
def Global (a : Sheets A) (s : ∀ p, A p) : Prop :=
  ∀ U, a.Good (U := U) (fun p _ => s p)

def Map (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, a.Good s → b.Good (fun p x => f p (s p x))

def Map₂ (a : Sheets A) (b : Sheets B) (c : Sheets C) (f : ∀ p, A p → B p → C p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄,
    a.Good s → b.Good t → c.Good (fun p x => f p (s p x) (t p x))

@[ext]
structure Hom (a : Sheets A) (b : Sheets B) where
  app : ∀ p, A p → B p
  map : a.Map b app

instance instCoeFunHomForallForall {a : Sheets A} {b : Sheets B} :
    CoeFun (a.Hom b) (fun _ => ∀ p, A p → B p) :=
  ⟨Hom.app⟩

end Sheets

structure Sh (S : Site.{u}) where
  carrier : S.pt → Type v
  sheets : Sheets carrier

variable {S : Site}

instance instCoeFunShForallPtType {S : Site.{u}} : CoeFun (Sh.{u,v} S) (fun _ => S.pt → Type v) :=
  ⟨Sh.carrier⟩

abbrev Sh.Hom (A : Sh S) (B : Sh S) := A.sheets.Hom B.sheets

/-- A geometric map of pointed sites. The `over` data specify the inverse
images of representables, on-the-nose on the stalks. -/
structure Geom (S : Site) (T : Site) where
  pt : S.pt → T.pt
  «over» (U : T.Obj) : Sheets (S := S) (fun p => T.ptOver U (pt p))
  map {U V : T.Obj} (f : U ⟶ V) :
    («over» U).Map («over» V) (fun p => T.map f (pt p))

structure Sheets.Additive {A : S.pt → Type*} [∀ p, AddCommGroup (A p)] (a : Sheets A) : Prop where
  zero : a.Global (fun _ => 0)
  add : a.Map₂ a a (fun _ => (· + ·))
  neg : a.Map a (fun _ => (- ·))

instance instCoeFunGeomForallPt {T : Site} : CoeFun (Geom S T) (fun _ => S.pt → T.pt) :=
  ⟨Geom.pt⟩

attribute [class] Sheets.Additive

structure AbSh (S : Site.{u}) where
  stalk : S.pt → AddCommGrpCat.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive

attribute [instance] AbSh.additive

@[ext]
structure AbSh.Hom (A : AbSh S) (B : AbSh S) where
  app : ∀ p, A.stalk p →+ B.stalk p
  map : A.sheets.Map B.sheets (fun p => app p)

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)

attribute [instance] RingSh.instCommRing

instance instCoeFunRingShForallPtType {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩

structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)

attribute [instance] ModSh.instAddCommGroup ModSh.instModule

instance instCoeFunModShForallPtType {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩

namespace RingSh

variable (R : RingSh S)

abbrev Fam := S.Fam R
abbrev Raw := ∀ p, R p

instance instAdditiveStalkSheets : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg

/-- The regular module over a sheaf of rings. -/
abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul

end RingSh

variable {R : RingSh S}

namespace ModSh

variable (M : ModSh R)

abbrev Fam := S.Fam M
abbrev Raw := ∀ p, M p
abbrev Good {U : S.Obj} := M.sheets.Good (U := U)

instance instAdditiveStalkSheets : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg

end ModSh

/-- Morphism of sheaves of rings on the same site. -/
@[ext] structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

/-- Morphism of modules over the same sheaf of rings. -/
@[ext] structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

namespace RingSh.Hom

variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}

instance instCoeFunForallRingHomStalk : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩

def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end RingSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}

instance instCoeFunForallLinearMapStalkIdStalk : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩

def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end ModSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)

instance instZero : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩

instance instAdd : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩

instance instNeg : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩

instance instSub : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩

@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl

end ModSh.Hom

@[ext] structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

@[ext] structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

@[ext] structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)

instance instCoeFunEquivForallRingEquivStalk {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩

instance instCoeFunEquivForallLinearEquivStalkIdStalk {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Core API. Generation from a basis; chart and constant sheaves;
sections are maps from chart sheaves; abelian group structure. -/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Site

theorem refine_square (S : Site) {U V W : S.Obj} (f : V ⟶ U) (g : W ⟶ U)
    {p : S.pt} (x : S.ptOver V p) (y : S.ptOver W p) (h : S.map f p x = S.map g p y) :
    ∃ (Z : S.Obj) (z : S.ptOver Z p) (i : Z ⟶ V) (j : Z ⟶ W),
      S.map i p z = x ∧ S.map j p z = y ∧ i ≫ f = j ≫ g := by
  obtain ⟨Z, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  obtain ⟨Z', z', k, rfl, e⟩ := S.refine_eq (i ≫ f) (j ≫ g) z (by simpa using h)
  exact ⟨Z', z', k ≫ i, k ≫ j, S.map_comp .., S.map_comp .., by simpa using e⟩

end Site

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}

namespace Sheets

lemma Good.congr {s t : S.Fam A U} (hs : a.Good s)
    (h : ∀ p x, s p x = t p x) : a.Good t :=
  (show s = t from funext fun p => funext (h p)) ▸ hs

lemma Good.res {s : S.Fam A U} (hs : a.Good s) (f : V ⟶ U) :
    a.Good (fun p y => s p (S.map f p y)) :=
  a.res f hs

lemma exists_good_over (a : Sheets A) {p : S.pt} (x : S.ptOver U p) (v : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : S.Fam A V, a.Good s ∧ s p y = v := by
  obtain ⟨W, z, t, ht, rfl⟩ := a.exists_good v
  obtain ⟨V, y, i, j, rfl, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, i, rfl, _, ht.res j, rfl⟩

lemma Map.id (a : Sheets A) : a.Map a (fun _ x => x) :=
  fun _ _ h => h

lemma Map.comp {f : ∀ p, A p → B p} {g : ∀ p, B p → C p}
    (hg : b.Map c g) (hf : a.Map b f) : a.Map c (fun p x => g p (f p x)) :=
  fun _ _ h => hg (hf h)

lemma Map.global {f : ∀ p, A p → B p} (hf : a.Map b f) {s : ∀ p, A p} (hs : a.Global s) :
    b.Global (fun p => f p (s p)) :=
  fun U => hf (hs U)

/-- Maps injective on stalks reflect goodness. -/
lemma Map.reflect {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hinj : ∀ p, Function.Injective (f p)) {s : S.Fam A U}
    (h : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := a.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, e'⟩ := b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W, z, j ≫ i, S.map_comp .., (ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'

@[ext] lemma ext {a a' : Sheets A} (h : ∀ U (s : S.Fam A U), a.Good s ↔ a'.Good s) :
    a = a' := by
  have e : @a.Good = @a'.Good := funext fun U => funext fun s => propext (h U s)
  cases a
  cases a'
  cases e
  rfl

lemma eq_of_le {a a' : Sheets A} (h : a.Map a' (fun _ x => x)) : a = a' :=
  ext fun _ _ => ⟨fun hs => h hs, fun hs => h.reflect (fun _ => Function.injective_id) hs⟩

def id (a : Sheets A) : a.Hom a := ⟨_, Map.id _⟩

def Hom.comp (g : b.Hom c) (f : a.Hom b) : a.Hom c :=
  ⟨_, g.map.comp f.map⟩

@[simp] lemma id_app (a : Sheets A) (p : S.pt) (x : A p) : a.id p x = x := rfl
@[simp] lemma Hom.comp_app (g : b.Hom c) (f : a.Hom b) (p : S.pt) (x : A p) :
    g.comp f p x = g p (f p x) := rfl

/-- A basis of sections, not required to be local. -/
structure Basis (A : S.pt → Type*) where
  Basic {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Basic s) :
    Basic (fun p y => s p (S.map f p y))
  exists_basic {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Basic s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Basic s) (ht : Basic t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)

namespace Basis

variable (e : Basis A)

def Local (s : S.Fam A U) : Prop :=
  ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      e.Basic (fun q z => s q (S.map f q z))

lemma local_of_basic {s : S.Fam A U} (h : e.Basic s) : e.Local s :=
  fun p x => ⟨U, x, 𝟙 U, S.map_id p x, e.res _ h⟩

lemma local_res {s : S.Fam A U} (h : e.Local s) (f : V ⟶ U) :
    e.Local (fun p y => s p (S.map f p y)) := by
  intro p x
  obtain ⟨W, y, g, he, hb⟩ := h p (S.map f p x)
  obtain ⟨Z, z, i, j, hx, _, sq⟩ := S.refine_square f g x y he.symm
  refine ⟨Z, z, i, hx, ?_⟩
  simpa only [← S.map_comp, sq] using e.res j hb

def generate : Sheets A where
  Good := e.Local
  res f _ h := e.local_res h f
  locality h p x := by
    obtain ⟨V, y, i, rfl, h'⟩ := h p x
    obtain ⟨W, z, j, rfl, hb⟩ := h' p y
    exact ⟨W, z, j ≫ i, S.map_comp .., by simpa using hb⟩
  exists_good v := by
    obtain ⟨U, x, s, hs, h⟩ := e.exists_basic v
    exact ⟨U, x, s, e.local_of_basic hs, h⟩
  local_eq hs ht _ x h := by
    obtain ⟨V, y, i, rfl, hsb⟩ := hs _ x
    obtain ⟨W, z, j, rfl, htb⟩ := e.local_res ht i _ y
    obtain ⟨Z, z', k, rfl, he⟩ := e.local_eq (e.res j hsb) htb z h
    exact ⟨Z, z', k ≫ j ≫ i, by simp, by simpa using he⟩

lemma good {s : S.Fam A U} (h : e.Basic s) : e.generate.Good s :=
  e.local_of_basic h

lemma map {f : ∀ p, A p → B p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, e.Basic s → b.Good (fun p x => f p (s p x))) :
    e.generate.Map b f := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, i, h', hb⟩ := hs p x
  exact ⟨V, y, i, h', h hb⟩

lemma map₂ (e' : Basis B) {f : ∀ p, A p → B p → C p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄, e.Basic s → e'.Basic t →
      c.Good (fun p x => f p (s p x) (t p x))) :
    e.generate.Map₂ e'.generate c f := by
  intro U s t hs ht
  apply c.locality
  intro p x
  obtain ⟨V, y, i, rfl, hs'⟩ := hs p x
  obtain ⟨W, z, j, rfl, ht'⟩ := (ht.res i) p y
  exact ⟨W, z, j ≫ i, S.map_comp .., by simpa using h (e.res j hs') ht'⟩

end Basis

end Sheets

namespace Site

def chartBasis (S : Site) (U : S.Obj) : Sheets.Basis (S.ptOver U) where
  Basic {V} s := ∃ f : V ⟶ U, S.map f = s
  res g _ hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨g ≫ f, funext fun _ => funext fun _ => S.map_comp ..⟩
  exists_basic x := ⟨U, x, S.map (𝟙 U), ⟨𝟙 U, rfl⟩, S.map_id ..⟩
  local_eq hs ht _ x h := by
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨W, y, i, e, hi⟩ := S.refine_eq f g x h
    exact ⟨W, y, i, e, fun q z => by rw [← S.map_comp, ← S.map_comp, hi]⟩

def chart (S : Site) (U : S.Obj) : Sheets (S.ptOver U) :=
  (S.chartBasis U).generate

lemma chart_good (S : Site) {U V : S.Obj} (f : V ⟶ U) : (S.chart U).Good (S.map f) :=
  (S.chartBasis U).good ⟨f, rfl⟩

lemma chart_good_id (S : Site) (U : S.Obj) :
    (S.chart U).Good (U := U) (fun _ x => x) :=
  (S.chart_good (𝟙 U)).congr fun _ _ => S.map_id ..

end Site

namespace Sheets

lemma Good.map {s : S.Fam A U} (hs : a.Good s) : (S.chart U).Map a s :=
  (S.chartBasis U).map (by rintro V _ ⟨f, rfl⟩; exact hs.res f)

lemma Map.good {s : S.Fam A U} (hs : (S.chart U).Map a s) : a.Good s :=
  hs (S.chart_good_id U)

abbrev Sec (a : Sheets A) (U : S.Obj) := (S.chart U).Hom a

def mkSec (a : Sheets A) (s : S.Fam A U) (hs : a.Good s) : a.Sec U :=
  ⟨s, hs.map⟩

@[simp] lemma mkSec_app (s : S.Fam A U) (hs : a.Good s) :
    (a.mkSec s hs).app = s := rfl

lemma Hom.good (s : a.Sec U) : a.Good s :=
  s.map.good

def Hom.res (s : a.Sec U) (i : V ⟶ U) : a.Sec V :=
  a.mkSec _ (s.good.res i)

@[simp] lemma Hom.res_app (s : a.Sec U) (i : V ⟶ U) (p : S.pt) (x : S.ptOver V p) :
    s.res i p x = s p (S.map i p x) := rfl

def constBasis (S : Site) (X : Type*) : Basis (fun _ : S.pt => X) where
  Basic s := ∃ x : X, s = fun _ _ => x
  res _ _ hs := by obtain ⟨x, rfl⟩ := hs; exact ⟨x, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨U, y.some, fun _ _ => x, ⟨x, rfl⟩, rfl⟩
  local_eq hs ht _ x h := by
    obtain ⟨_, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := ht
    exact ⟨_, x, 𝟙 _, S.map_id .., fun _ _ => h⟩

def const (S : Site) (X : Type*) : Sheets (fun _ : S.pt => X) :=
  (constBasis S X).generate

lemma global_const {X : Type*} (S : Site) (x : X) :
    (const S X).Global (fun _ => x) :=
  fun _ => (constBasis S X).good ⟨x, rfl⟩

lemma map_from_const {X : Type*} {f : ∀ p, X → A p}
    (h : ∀ x, a.Global (fun p => f p x)) : (const S X).Map a f :=
  (constBasis S X).map (by rintro U _ ⟨x, rfl⟩; exact h x U)

lemma map_const (S : Site) {X Y : Type*} (f : X → Y) :
    (const S X).Map (const S Y) (fun _ => f) :=
  map_from_const fun _ => global_const S _

lemma map₂_const (S : Site) {X Y Z : Type*} (f : X → Y → Z) :
    (const S X).Map₂ (const S Y) (const S Z) (fun _ => f) :=
  (constBasis S X).map₂ (constBasis S Y) (by
    rintro U _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact global_const S _ U)

abbrev Sections (a : Sheets A) := (const S Unit).Hom a

def mkGlobal (a : Sheets A) (s : ∀ p, A p) (hs : a.Global s) : a.Sections :=
  ⟨fun p _ => s p, map_from_const fun _ => hs⟩

@[simp] lemma mkGlobal_app (s : ∀ p, A p) (hs : a.Global s) (p : S.pt) :
    a.mkGlobal s hs p () = s p := rfl

lemma Hom.isGlobal (s : a.Sections) : a.Global (fun p => s p ()) :=
  s.map.global (global_const S ())

end Sheets

def Site.yon (S : Site) (U : S.Obj) : Sh S := ⟨_, S.chart U⟩

def Site.yonMap (S : Site) {U V : S.Obj} (i : U ⟶ V) : (S.yon U).Hom (S.yon V) :=
  ⟨_, (S.chart_good i).map⟩

namespace Sheets

instance const_additive (S : Site) (X : Type*) [AddCommGroup X] :
    (const S X).Additive where
  zero := global_const S 0
  add := map₂_const S _
  neg := map_const S _

section

variable [∀ p, AddCommGroup (A p)]

lemma global_zero (a : Sheets A) [ha : a.Additive] : a.Global 0 := ha.zero
lemma good_zero (a : Sheets A) [a.Additive] (U : S.Obj) : a.Good (U := U) 0 :=
  a.global_zero U

variable [ha : a.Additive] {s t : S.Fam A U}

lemma Good.add (hs : a.Good s) (ht : a.Good t) : a.Good (s + t) := ha.add hs ht

lemma Good.neg (hs : a.Good s) : a.Good (-s) := ha.neg hs

lemma Good.sub (hs : a.Good s) (ht : a.Good t) : a.Good (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg

lemma Good.nsmul (hs : a.Good s) (n : ℕ) : a.Good (n • s) := by
  induction n with
  | zero => rw [zero_nsmul]; exact a.good_zero U
  | succ n ih => rw [succ_nsmul]; exact ih.add hs

lemma Good.zsmul (hs : a.Good s) (z : ℤ) : a.Good (z • s) := by
  cases z with
  | ofNat n => simpa using hs.nsmul n
  | negSucc n => simpa using (hs.nsmul (n+1)).neg

end

namespace Hom

lemma app_injective : Function.Injective (fun f : a.Hom b => f.app) := by
  intro f g h
  exact Hom.ext h

variable [∀ p, AddCommGroup (B p)] [b.Additive]

instance instZero : Zero (a.Hom b) :=
  ⟨⟨0, fun _ _ _ => b.good_zero _⟩⟩
instance instAdd : Add (a.Hom b) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩
instance instNeg : Neg (a.Hom b) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩
instance instSub : Sub (a.Hom b) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩
instance instSMulNat : SMul ℕ (a.Hom b) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩
instance instSMulInt : SMul ℤ (a.Hom b) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

instance instAddCommGroup : AddCommGroup (a.Hom b) :=
  Function.Injective.addCommGroup app app_injective rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : a.Hom b).app = 0 := rfl
@[simp] lemma add_app (f g : a.Hom b) : (f + g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : a.Hom b) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : a.Hom b) : (f - g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : a.Hom b) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : a.Hom b) : (z • f).app = z • f.app := rfl

end Hom

end Sheets

namespace AbSh

@[implicit_reducible]
def const (S : Site) (X : Type*) [AddCommGroup X] : AbSh S where
  stalk _ := AddCommGrpCat.of X
  sheets := Sheets.const S X
  additive := Sheets.const_additive S X

end AbSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Sections
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rings and modules of sections

`A.Sec U` denotes sections over a chart, `A.Sections` global sections,
`A.Over a` sections over an arbitrary sheaf of sets (= spread).
Sections can be evaluated like a function: `s p x`, where `x` is the lift of
the point `p`; for global sections use `s p ()`.

Implementation note: define bundled sheaves with `def` (preferably
`@[implicit_reducible]`), not `abbrev` which could break typeclass synthesis
for e.g. `A.sheets.Additive`. This applies also to `AbSh`.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

variable {D : S.pt → Type*} {d : Sheets D}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}

class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))

class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))

variable {a : Sheets A} {b : Sheets B} {U : S.Obj}

section

variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]

lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'

instance instSMulHom : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩

@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl

end

section

variable [∀ p, One (A p)] [∀ p, Mul (A p)]

lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one

lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U

variable [hm : a.HasMul]

lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'

instance instOneHom : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩

instance instMulHom : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩

@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl

@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl

end

section

variable [∀ p, CommRing (A p)]

lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

instance instPowHomNatOfHasMul [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩

lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n

lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n

@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl

variable [a.Additive] [a.HasMul]

instance instNatCastHom : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
instance instIntCastHom : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩

instance instCommRingHom : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl

@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl

variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]

instance instModuleHom : Module (d.Hom a) (d.Hom b) where
  one_smul f := Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app)

end

end Sheets

variable {R : RingSh S}

instance instHasMulStalkSheets (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul

instance instHasSMulStalkStalkSheetsSheets (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul

abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections

abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections

variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory

namespace RingSh

variable (R)

/-- Evaluation of sections. -/
def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Precomposition of sections. -/
def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)

variable {R} {T : RingSh S}

def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := by ext; exact map_one (f _)
  map_zero' := by ext; exact map_zero (f _)
  map_add' _ _ := by ext; exact map_add (f _) _ _
  map_mul' _ _ := by ext; exact map_mul (f _) _ _

def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _

def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _

end RingSh

namespace ModSh

variable (M : ModSh R)

def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)

variable {M} {N : ModSh R}

def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := by ext; exact map_add (f _) _ _
  map_smul' _ _ := by ext; exact map_smul (f _) _ _

def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _

def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _

end ModSh

namespace RingSh
variable (M : RingSh S)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : RingSh S}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end RingSh

namespace ModSh
variable (M : ModSh R)

@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl

@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl

@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl

variable {M} {N : ModSh R}

@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl

@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl

end ModSh

instance instHasMulConst (S : Site) (K : Type*) [CommRing K] : (Sheets.const S K).HasMul where
  one := Sheets.global_const S 1
  mul := Sheets.map₂_const S _

/-- Constant sheaf of rings. -/
@[implicit_reducible]
def RingSh.const (S : Site) (K : Type*) [CommRing K] : RingSh S where
  stalk _ := K
  sheets := Sheets.const S K
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := Sheets.good_one _ _
  good_mul := Sheets.Good.mul

@[implicit_reducible]
def ModSh.const (S : Site) (K : Type*) [CommRing K]
    (L : Type*) [AddCommGroup L] [Module K L] :
    ModSh (RingSh.const S K) where
  stalk _ := L
  instModule _ := ‹Module K L›
  sheets := Sheets.const S L
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h h' ↦ Sheets.map₂_const S (fun (x : K) (y : L) ↦ x • y) h h'

namespace RingSh.Equiv

variable {M : RingSh S} {N : RingSh S} {P : RingSh S}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl

def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end RingSh.Equiv

namespace ModSh.Equiv

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good

@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl

def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h

@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl

def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)

@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl

def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)

@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl

@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl

def «over» (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)

@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl

@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.over d).symm s p x = (f p).symm (s p x) := rfl

end ModSh.Equiv

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Geom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse image along a geometric map

A map is specified by points-to-points and by the inverse image on charts
(over those points). To pull a sheaf back, compose on stalks; as generators,
use all composites with sections of the inverse images of charts.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}

/-- Lift two plots simultaneously along chart maps near matching elements. -/
lemma lift_pair {W : T.Obj}
    (u : (f.over U).Sec D) (v : (f.over V).Sec D)
    {p : S.pt} (x : S.ptOver D p)
    (i : W ⟶ U) (j : W ⟶ V) (z : T.ptOver W (f p))
    (hu : u p x = T.map i _ z)
    (hv : v p x = T.map j _ z) :
    ∃ (E : S.Obj) (y : S.ptOver E p) (k : E ⟶ D) (w : (f.over W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t, u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t, v q (S.map k q t) = T.map j _ (w q t)) := by
  obtain ⟨D', x', k, rfl, w, hw, rfl⟩ := (f.over W).exists_good_over x z
  obtain ⟨E, y, l, rfl, hu'⟩ := (f.over U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E', y', m, rfl, hv'⟩ := (f.over V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E', y', m ≫ l ≫ k, (f.over W).mkSec _ ((hw.res l).res m), by simp, rfl, ?_, ?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'

def pullBasis (a : Sheets A) : Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U : T.Obj) (u : (f.over U).Sec D) (t : a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs := by
    obtain ⟨U, u, t, rfl⟩ := hs
    exact ⟨U, u.res i, t, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y, t, ht, rfl⟩ := a.exists_good x
    obtain ⟨D, d, u, hu, rfl⟩ := (f.over U).exists_good y
    exact ⟨D, d, _, ⟨U, Sheets.mkSec _ u hu, Sheets.mkSec _ t ht, rfl⟩, rfl⟩
  local_eq h₁ h₂ p x h := by
    obtain ⟨U, u, s, rfl⟩ := h₁
    obtain ⟨V, v, t, rfl⟩ := h₂
    obtain ⟨W, z, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
    obtain ⟨Z, z', k, rfl, he⟩ := a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu, hv]; exact h)
    obtain ⟨E, y, l, w, hy, _, hu', hv'⟩ := f.lift_pair u v x (k ≫ i) (k ≫ j) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E, y, l, hy, fun q t' => ?_⟩
    dsimp only
    rw [hu', hv']
    simpa using he _ (w q t')

def pullSheets (a : Sheets A) : Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate

lemma pull_good {u : S.Fam (fun p => T.ptOver U (f p)) D} (hu : (f.over U).Good u)
    {s : T.Fam A U} (hs : a.Good s) : (f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U, Sheets.mkSec _ _ hu, a.mkSec _ hs, rfl⟩

/-- Pullback generated by the sections over charts. -/
lemma from_pull {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U), (f.over U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U, u, t, rfl⟩; exact h t u.good)

lemma pull_map {m : ∀ q, A q → B q} (h : a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)

lemma pull_global {s : ∀ q, A q} (h : a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)) := by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U, y⟩ := T.inhabited (f p)
  obtain ⟨E, y, i, hi, u, hu, _⟩ := (f.over U).exists_good_over x y.some
  exact ⟨E, y, i, hi, f.pull_good hu (h U)⟩

lemma from_pull₂ {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → B (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U) (t : b.Sec U),
      (f.over U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m := by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U, u, s, rfl⟩ ⟨V, v, t, rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W, y, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
  obtain ⟨E, y', k, w, e, _, hu', hv'⟩ := f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E, y', k, e, (h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu', hv']

lemma pull_map₂ {m : ∀ q, A q → B q → C q} (h : a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)

lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.over U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)

instance pull_additive [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    (f.pullSheets a).Additive where
  zero := f.pull_global ha.zero
  add := f.pull_map₂ ha.add
  neg := f.pull_map ha.neg

def pullHom (s : a.Hom b) : (f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_, f.pull_map s.map⟩

def pullSec (s : a.Sec U) : (f.over U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p), fun _ _ hu => f.pull_good hu s.good⟩

def pullSections (s : a.Sections) : (f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)

@[simp] lemma pullHom_app (s : a.Hom b) (p : S.pt) : f.pullHom s p = s (f p) := rfl
@[simp] lemma pullSec_app (s : a.Sec U) (p : S.pt) : f.pullSec s p = s (f p) := rfl
@[simp] lemma pullSections_app (s : a.Sections) (p : S.pt) :
    f.pullSections s p () = s (f p) () := rfl

def pullAb (F : AbSh T) : AbSh S where
  stalk p := F.stalk (f p)
  sheets := f.pullSheets F.sheets
  additive := f.pull_additive F.sheets

def comp (g : Geom R S) : Geom R T where
  pt p := f (g p)
  «over» U := g.pullSheets (f.over U)
  map i := g.pull_map (f.map i)

def id (S : Site) : Geom S S where
  pt p := p
  «over» := S.chart
  map i := (S.chart_good i).map

/-- Extensionality. Step 1: point maps. Step 2: on charts the canonical comparison
is a map of sheaves (it is enough to check one direction). -/
theorem ext {f g : Geom S T} (h : ∀ p, f p = g p)
    (h' : ∀ U, (f.over U).Map (g.over U) (fun p x => h p ▸ x)) :
    f = g := by
  rcases f with ⟨pf, of_, mf⟩
  rcases g with ⟨pg, og, mg⟩
  obtain rfl : pf = pg := funext h
  obtain rfl : of_ = og := funext fun U => Sheets.eq_of_le (h' U)
  rfl

lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map

lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map

@[simp] lemma comp_id : f.comp (id S) = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _

@[simp] lemma id_comp : (id T).comp f = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _

end Geom

lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules over ringed sites

We consider maps of modules not just on the same ringed site, but relative to
an arbitrary geometric map and compatible ring map (`RingSh.Map`). Equivalently
they are maps from the pullback module. Many arguments with pullback modules are
simpler using relative maps plus the stalkwise base change predicate
(`ModSh.Map.IsBC`, in a subsequent file).

Under composition, raw maps `M.Raw → N.Raw` simply compose. This makes it
easy to relate different composites with propositionally equal base maps,
or work with prescribed base maps with the help of `ModSh.Map.compAs`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {Z : Site}

namespace Geom

variable (f : Geom X Y) {A : Y.pt → Type*} {B : Y.pt → Type*}

theorem pull_hasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) [ha : a.HasMul] :
    (f.pullSheets a).HasMul where
  one := f.pull_global ha.one
  mul := f.pull_map₂ ha.mul

theorem pull_hasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B)
    [h : a.HasSMul b] :
    (f.pullSheets a).HasSMul (f.pullSheets b) where
  smul := f.pull_map₂ h.smul

/-- Inverse image as a sheaf of rings. -/
@[implicit_reducible]
def pullRing (R : RingSh Y) : RingSh X where
  stalk p := R (f p)
  sheets := f.pullSheets R.sheets
  good_zero := f.pull_global R.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive R.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive R.sheets).neg h
  good_one := f.pull_global R.sheets.global_one _
  good_mul := fun h h' ↦ (f.pull_hasMul R.sheets).mul h h'

/-- Inverse image as a sheaf of modules. -/
@[implicit_reducible]
def pullMod {R : RingSh Y} (M : ModSh R) : ModSh (f.pullRing R) where
  stalk p := M (f p)
  instModule p := M.instModule (f p)
  sheets := f.pullSheets M.sheets
  good_zero := f.pull_global M.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive M.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive M.sheets).neg h
  good_smul := fun h h' ↦ (f.pull_hasSMul R.sheets M.sheets).smul h h'

end Geom

variable {f : Geom X Y} {g : Geom Y Z}

/-- Ring map relative to a geometric map. -/
@[ext]
structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)

variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

/-- Module map relative to a morphism of ringed sites. -/
@[ext]
structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)

namespace RingSh.Map

instance instCoeFunForallRingHomStalkPt : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩

variable (φ : Map f S R)

def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)

def comp (ψ : Map g T S) : Map (g.comp f) T R where
  stalk p := (φ p).comp (ψ (f p))
  good := ψ.good.pull_trans φ.good

@[simp] lemma comp_rawMap_apply (ψ : Map g T S) (s : T.Raw) :
    (φ.comp ψ).rawMap s = φ.rawMap (ψ.rawMap s) := rfl

def ofId {T : RingSh X} (h : T.Hom R) : Map (Geom.id X) T R where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good

def id (R : RingSh X) : Map (Geom.id X) R R := ofId (Hom.id R)

@[simp] lemma id_rawMap : (id R).rawMap = RingHom.id R.Raw := rfl

end RingSh.Map

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

instance instCoeFunForallLinearMapStalkPtStalkStalk : CoeFun (Map φ N M) (fun _ ↦ ∀ p, N (f p) →ₛₗ[φ p] M p) := ⟨stalk⟩

variable (u : Map φ N M)

def rawMap : N.Raw →ₛₗ[φ.rawMap] M.Raw where
  toFun s p := u p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (u p) _ _
  map_smul' _ _ := funext fun p ↦ (u p).map_smulₛₗ _ _

def comp (v : Map ψ P N) : Map (φ.comp ψ) P M where
  stalk p := by
    letI : RingHomCompTriple (ψ (f p)) (φ p) ((φ p).comp (ψ (f p))) := ⟨rfl⟩
    exact (LinearMap.comp (σ₁₃ := (φ p).comp (ψ (f p))) (u p) (v (f p)) :
      P (g (f p)) →ₛₗ[(φ p).comp (ψ (f p))] M p)
  good := v.good.pull_trans u.good

@[simp] lemma comp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.comp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def precomp {N' : ModSh S} (h : N'.Hom N) : Map φ N' M where
  stalk p := (u p).comp (h (f p))
  good := u.good.comp (f.pull_map h.good)

def postcomp {M' : ModSh R} (h : M.Hom M') : Map φ N M' where
  stalk p := (h p).comp (u p)
  good := h.good.comp u.good

@[simp] lemma precomp_stalk {N' : ModSh S} (h : N'.Hom N) (p : X.pt) :
    u.precomp h p = (u p).comp (h (f p)) := rfl
@[simp] lemma postcomp_stalk {M' : ModSh R} (h : M.Hom M') (p : X.pt) :
    u.postcomp h p = (h p).comp (u p) := rfl
@[simp] lemma precomp_rawMap_apply {N' : ModSh S} (h : N'.Hom N) (s : N'.Raw) :
    (u.precomp h).rawMap s = u.rawMap (h.rawMap s) := rfl
@[simp] lemma postcomp_rawMap_apply {M' : ModSh R} (h : M.Hom M') (s : N.Raw) :
    (u.postcomp h).rawMap s = h.rawMap (u.rawMap s) := rfl

variable {M' : ModSh R}

def ofId (h : M.Hom M') : Map (RingSh.Map.id R) M M' where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good

def id (M : ModSh R) : Map (RingSh.Map.id R) M M := ofId (Hom.id M)

@[simp] lemma id_rawMap_apply (s : M.Raw) : (id M).rawMap s = s := rfl

end ModSh.Map

section Sections

variable {D : X.pt → Type*} {E : Y.pt → Type*}
  {d : Sheets D} {e : Sheets E}

namespace RingSh.Map

variable (φ)

def «over» (h : d.Hom (f.pullSheets e)) : S.Over e →+* R.Over d where
  toFun s := {
    app p x := φ p (s (f p) (h p x))
    map := φ.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by ext; exact map_add (φ _) _ _
  map_mul' _ _ := by ext; exact map_mul (φ _) _ _
  map_one' := by ext; exact map_one (φ _)
  map_zero' := by ext; exact map_zero (φ _)

def sections : S.Sections →+* R.Sections :=
  φ.over {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }

@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : S.Over e) (p : X.pt) (x : D p) :
    φ.over h s p x = φ p (s (f p) (h p x)) := rfl

@[simp] lemma sections_apply (s : S.Sections) (p : X.pt) (x : Unit) :
    φ.sections s p x = φ p (s (f p) x) := rfl

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

def «over» (h : d.Hom (f.pullSheets e)) :
    N.Over e →ₛₗ[φ.over h] M.Over d where
  toFun s := {
    app p x := u p (s (f p) (h p x))
    map := u.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := by ext; exact map_add (u _) _ _
  map_smul' _ _ := by ext; exact LinearMap.map_smulₛₗ (u _) _ _

def sections : N.Sections →ₛₗ[φ.sections] M.Sections :=
  u.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }

@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : N.Over e) (p : X.pt) (x : D p) :
    u.over h s p x = u p (s (f p) (h p x)) := rfl

@[simp] lemma sections_apply (s : N.Sections) (p : X.pt) (x : Unit) :
    u.sections s p x = u p (s (f p) x) := rfl

end ModSh.Map

variable {U : X.Obj} {V : Y.Obj}

def RingSh.Map.sec (φ : RingSh.Map f S R) (h : (f.over V).Sec U) :
    S.Sec V →+* R.Sec U :=
  φ.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }

def ModSh.Map.sec (u : ModSh.Map φ N M) (h : (f.over V).Sec U) :
    N.Sec V →ₛₗ[φ.sec h] M.Sec U :=
  u.over {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }

@[simp] lemma RingSh.Map.sec_apply (φ : RingSh.Map f S R) (h : (f.over V).Sec U)
    (s : S.Sec V) (p : X.pt) (x : X.ptOver U p) :
    φ.sec h s p x = φ p (s (f p) (h p x)) := rfl

@[simp] lemma ModSh.Map.sec_apply (u : ModSh.Map φ N M) (h : (f.over V).Sec U)
    (s : N.Sec V) (p : X.pt) (x : X.ptOver U p) :
    u.sec h s p x = u p (s (f p) (h p x)) := rfl

end Sections

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The site of opens of a topological space
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace

/-- Site of opens; take all classical points. -/
abbrev TopSite (X : Type) [TopologicalSpace X] : Site where
  Obj := Opens X
  pt := X
  ptOver U x := PLift (x ∈ U)
  map f _ hx := ⟨f.le hx.down⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  inhabited _ := ⟨⊤, ⟨⟨trivial⟩⟩⟩
  refine_pair {_ U V} h k :=
    ⟨U ⊓ V, ⟨h.down, k.down⟩, inf_le_left.hom, inf_le_right.hom, rfl, rfl⟩
  refine_eq _ _ _ h _ := ⟨_, h, 𝟙 _, rfl, rfl⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Map to topological site induced by a continuous map. -/
abbrev TopSite.map (f : C(X, Y)) : Geom (TopSite X) (TopSite Y) where
  pt := f
  «over» U :=
    { Good := fun _ => True
      res := fun _ _ _ => trivial
      locality := fun _ => trivial
      exists_good := fun h => ⟨Opens.comap f U, h, fun _ h' => h', trivial, rfl⟩
      local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, rfl, fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _ := trivial

@[simp]
theorem TopSite.map_pt (f : C(X, Y)) : (TopSite.map f).pt = (f : X → Y) := rfl

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Reg
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for sheaves on a space

For sheaves with nonempty stalks (e.g. sheaves of groups), it's convenient
to work with total dependent functions `s` and a predicate `RegAt x s`
saying it is regular at a point, i.e., restricts to a section near `x`.

* `TopSheets A`: short for `Sheets (S := TopSite X) A`
* `Sheets.RegAt`, `Sheets.RegOn`
* `SheetGerms`: data of sheets specified via regularity predicate
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}

abbrev TopSheets (A : X → Type*) := Sheets (S := TopSite X) A

/-- Turn an eventually into an open neighborhood. -/
theorem TopSite.exists_open_forall {p : X → Prop} {x : X} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, p y := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hp
  exact ⟨⟨V, ho⟩, hx, fun _ hy => hV hy⟩

theorem TopSite.eventually_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx

theorem TopSite.exists_extend [∀ x, Nonempty (A x)] {U : Opens X}
    (s : (TopSite X).Fam A U) :
    ∃ t : ∀ x, A x, ∀ x h, t x = s x h := by
  classical
  refine ⟨fun x => if h : x ∈ U then s x ⟨h⟩ else Classical.ofNonempty, fun x h => ?_⟩
  exact dite_eq_left h.down

namespace Sheets

/-- The family `s` defines a section in a neighborhood of `x`. -/
def RegAt (a : TopSheets A) (x : X) (s : ∀ y, A y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ a.Good (U := U) (fun y _ => s y)

/-- The family `s` is regular at every point of `W` (equivalently in an
unspecified open neighborhood of `W`). Note this is not the same as restricting
to `W`, if `W` isn't open. -/
def RegOn (a : TopSheets A) (W : Set X) (s : ∀ y, A y) : Prop :=
  ∀ ⦃x⦄, x ∈ W → a.RegAt x s

variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}

theorem Good.regOn (h : a.Good (U := U) (fun y _ => s y)) : a.RegOn U s :=
  fun _ hx => ⟨U, hx, h⟩

theorem RegOn.good (h : a.RegOn U s) : a.Good (U := U) (fun y _ => s y) := by
  refine a.locality fun p hp => ?_
  obtain ⟨V, hx, hV⟩ := h hp.down
  exact ⟨U ⊓ V, ⟨hp.down, hx⟩, inf_le_left.hom, rfl, a.res inf_le_right.hom hV⟩

theorem regOn_iff_good :
    a.RegOn U s ↔ a.Good (U := U) (fun y _ => s y) :=
  ⟨RegOn.good, Good.regOn⟩

theorem RegAt.exists_regOn (h : a.RegAt x s) :
    ∃ U : Opens X, x ∈ U ∧ a.RegOn U s :=
  let ⟨U, hx, hU⟩ := h
  ⟨U, hx, hU.regOn⟩

theorem RegAt.eventually (h : a.RegAt x s) : ∀ᶠ y in 𝓝 x, a.RegAt y s :=
  let ⟨_, hx, hU⟩ := h.exists_regOn
  (TopSite.eventually_mem hx).mono fun _ hy => hU hy

theorem RegAt.congr (h : a.RegAt x s) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    a.RegAt x t := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (h.eventually.and hst)
  have hs : a.RegOn U s := fun _ hy => (hU _ hy).1
  refine ⟨U, hx, ?_⟩
  have he : (fun y (_ : PLift (y ∈ U)) => s y) = (fun y _ => t y) :=
    funext fun y => funext fun hy => (hU y hy.down).2
  rw [← he]
  exact hs.good

theorem RegAt.eventuallyEq (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and ht.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hut : a.RegOn U t := fun _ hy => (hU _ hy).2
  obtain ⟨V, hy, _, -, hV⟩ := a.local_eq hus.good hut.good ⟨hx⟩ he
  exact (TopSite.eventually_mem hy.down).mono fun _ hz => hV _ ⟨hz⟩

theorem Good.exists_extend [∀ x, Nonempty (A x)] {r : (TopSite X).Fam A U} (hr : a.Good r) :
    ∃ s, a.RegOn U s ∧ ∀ y h, s y = r y h := by
  obtain ⟨s, he⟩ := TopSite.exists_extend r
  refine ⟨s, regOn_iff_good.mpr ?_, he⟩
  have : (fun y _ => s y) = r := funext fun y => funext (he y)
  rw [this]
  exact hr

theorem exists_regAt [∀ x, Nonempty (A x)] (a : TopSheets A) (v : A x) :
    ∃ s, a.RegAt x s ∧ s x = v := by
  obtain ⟨U, hx, r, hr, he⟩ := a.exists_good v
  obtain ⟨s, hs, hs'⟩ := hr.exists_extend
  exact ⟨s, hs hx.down, (hs' x hx).trans he⟩

theorem Global.regAt (h : a.Global s) (x : X) : a.RegAt x s := ⟨⊤, trivial, h ⊤⟩

theorem Global.regOn (h : a.Global s) (W : Set X) : a.RegOn W s := fun x _ => h.regAt x

theorem global_of_regAt (h : ∀ x, a.RegAt x s) : a.Global s :=
  fun _ => regOn_iff_good.mp (fun x _ => h x)

@[simp] theorem regOn_univ : a.RegOn Set.univ s ↔ a.Global s :=
  ⟨fun h => global_of_regAt (fun _ => h (Set.mem_univ _)), fun h => h.regOn _⟩

section

variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}

theorem Map.regAt (hf : a.Map b f) (hs : a.RegAt x s) :
    b.RegAt x (fun y => f y (s y)) :=
  let ⟨U, hx, hU⟩ := hs
  ⟨U, hx, hf hU⟩

theorem Map₂.regAt (hg : a.Map₂ b d g) (hs : a.RegAt x s) (hr : b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)) := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hur : b.RegOn U r := fun _ hy => (hU _ hy).2
  exact ⟨U, hx, hg hus.good hur.good⟩

variable [∀ x, Nonempty (A x)]

theorem map_of_regAt (h : ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y))) :
    a.Map b f := by
  intro V s hs
  obtain ⟨s', hs', he⟩ := hs.exists_extend
  have he' : (fun y _ => s' y) = s := funext fun y => funext (he y)
  rw [← he']
  exact RegOn.good fun y hy => h y s' (hs' hy)

theorem eq_of_regAt {a' : TopSheets A}
    (h : ∀ x s, a.RegAt x s ↔ a'.RegAt x s) : a = a' := by
  have h1 : a.Map a' (fun _ x => x) := map_of_regAt fun x s => (h x s).mp
  have h2 : a'.Map a (fun _ x => x) := map_of_regAt fun x s => (h x s).mpr
  have : @a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs, fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this

variable [∀ x, Nonempty (B x)]

theorem map₂_of_regAt
    (h : ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y))) :
    a.Map₂ b d g := by
  intro V s r hs hr
  obtain ⟨s', hs', hse⟩ := hs.exists_extend
  obtain ⟨r', hr', hre⟩ := hr.exists_extend
  have hse' : (fun y _ => s' y) = s := funext fun y => funext (hse y)
  have hre' : (fun y _ => r' y) = r := funext fun y => funext (hre y)
  rw [← hse', ← hre']
  exact RegOn.good fun y hy => h y s' r' (hs' hy) (hr' hy)

end

section Additive

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem regAt_zero (a : TopSheets A) [a.Additive] (x : X) : a.RegAt x 0 :=
  (Additive.zero (a := a) inferInstance).regAt x

theorem RegAt.add (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s + t) :=
  (Additive.add (a := a) inferInstance).regAt hs ht

theorem RegAt.neg (hs : a.RegAt x s) : a.RegAt x (-s) :=
  (Additive.neg (a := a) inferInstance).regAt hs

end Additive

end Sheets

/-- Data of a sheaf on a space by a predicate of regularity at a point.
Equivalently `TopSheets A` if all stalks are nonempty. -/
structure SheetGerms (A : X → Type*) where
  RegAt (x : X) (s : ∀ y, A y) : Prop
  congr {x s t} : RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → RegAt x t
  eventually {x s} : RegAt x s → ∀ᶠ y in 𝓝 x, RegAt y s
  exists_regAt {x : X} (v : A x) : ∃ s, RegAt x s ∧ s x = v
  local_eq {x s t} : RegAt x s → RegAt x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y

namespace SheetGerms

variable (g : SheetGerms A)

def sheets : TopSheets A where
  Good {U} s := ∀ x ∈ U, ∃ t, g.RegAt x t ∧ ∀ᶠ y in 𝓝 x, ∀ h, t y = s y h
  res f _ hs x hx := by
    obtain ⟨t, ht, he⟩ := hs x (f.le hx)
    exact ⟨t, ht, he.mono fun _ hy _ => hy _⟩
  locality h x hx := by
    obtain ⟨V, hy, f, -, hV⟩ := h x ⟨hx⟩
    obtain ⟨t, ht, he⟩ := hV x hy.down
    refine ⟨t, ht, ?_⟩
    filter_upwards [he, TopSite.eventually_mem hy.down] with y he' hy' h'
    rw [he' ⟨hy'⟩]
  exists_good v := by
    obtain ⟨s, hs, he⟩ := g.exists_regAt v
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, ⟨hx⟩, fun y _ => s y,
      fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩, he⟩
  local_eq {U s t} hs ht x hx he := by
    obtain ⟨s', hs', hse⟩ := hs x hx.down
    obtain ⟨t', ht', hte⟩ := ht x hx.down
    have he' : s' x = t' x := by rw [hse.self_of_nhds hx, hte.self_of_nhds hx, he]
    obtain ⟨V, hy, hV⟩ :=
      TopSite.exists_open_forall ((g.local_eq hs' ht' he').and (hse.and hte))
    refine ⟨U ⊓ V, ⟨hx.down, hy⟩, inf_le_left.hom, rfl, fun y hz => ?_⟩
    obtain ⟨hst, hss, htt⟩ := hV y hz.down.2
    rw [← hss, ← htt, hst]

@[simp]
theorem regAt_sheets {x : X} {s : ∀ y, A y} : g.sheets.RegAt x s ↔ g.RegAt x s := by
  constructor
  · rintro ⟨U, hx, hs⟩
    obtain ⟨t, ht, he⟩ := hs x hx
    exact g.congr ht ((he.and (TopSite.eventually_mem hx)).mono fun _ hy => hy.1 ⟨hy.2⟩)
  · intro hs
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, hx, fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩⟩

end SheetGerms

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_TopSite_Local
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local API for inverse image, sections, constant sheaves
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Sheets

section Pull

variable {A : X → Type*} {B : Y → Type*} {a : TopSheets A} {b : TopSheets B}
variable {x : X} {U : Opens Y}

variable (f : C(X, Y))

theorem Good.pull {s : (TopSite Y).Fam B U} (h : b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U := Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D := Opens.comap f U) (U := U) (u := fun _ h => h) trivial h

theorem RegAt.pull {s : ∀ y, B y} (h : b.RegAt (f x) s) :
    ((TopSite.map f).pullSheets b).RegAt x (fun z => s (f z)) :=
  let ⟨_, hx, hU⟩ := h
  ⟨_, hx, hU.pull f⟩

def Hom.pullOpen (s : b.Sec U) : ((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)

@[simp]
theorem Hom.pullOpen_app (s : b.Sec U) (x : X) (h) :
    s.pullOpen f x h = s (f x) h := rfl

variable {f}

theorem regAt_pull_iff [∀ y, Nonempty (B y)] {s : ∀ x, B (f x)} :
    ((TopSite.map f).pullSheets b).RegAt x s ↔
      ∃ t, b.RegAt (f x) t ∧ ∀ᶠ z in 𝓝 x, t (f z) = s z := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := b.exists_regAt (s x)
    exact ⟨t, ht, (ht.pull f).eventuallyEq hs he⟩
  · rintro ⟨t, ht, he⟩
    exact (ht.pull f).congr he

variable {m : ∀ x, B (f x) → A x}

theorem map_pull_iff [∀ y, Nonempty (B y)] :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ x s, b.RegAt (f x) s → a.RegAt x (fun z => m z (s (f z))) := by
  constructor
  · exact fun h _ _ hs => h.regAt (hs.pull f)
  · intro h
    refine map_of_regAt fun x s hs => ?_
    obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp hs
    exact (h x t ht).congr (he.mono fun z => congrArg (m z))

end Pull

section Good

variable {A : X → Type*} {a : TopSheets A} {x : X} {U V : Opens X}
variable {s : (TopSite X).Fam A U} {t : (TopSite X).Fam A V}

theorem Good.eventuallyEq (hs : a.Good s) (ht : a.Good t)
    {hx kx} (h : s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x, ∀ hy ky, s y hy = t y ky := by
  let i : U ⊓ V ⟶ U := inf_le_left.hom
  let j : U ⊓ V ⟶ V := inf_le_right.hom
  obtain ⟨_, hz, _, -, hW⟩ := a.local_eq (hs.res i) (ht.res j)
    (p := x) ⟨hx.down, kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩

theorem Good.isOpen_eq (hs : a.Good s) (ht : a.Good t) :
    IsOpen {x | ∃ hx kx, s x hx = t x kx} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, kx, h⟩
  filter_upwards [TopSite.eventually_mem hx.down, TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩, ⟨ky⟩, eq _ _⟩

theorem good_of_isOpen_eq
    (h : ∀ (V : Opens X) (t : (TopSite X).Fam A V), a.Good t →
      IsOpen {x | ∃ hx kx, s x hx = t x kx}) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, kx, t, ht, e⟩ := a.exists_good (s x hx)
  let W : Opens X := ⟨_, h V t ht⟩
  have i : W ≤ U := by rintro _ ⟨hy, -⟩; exact hy.down
  have j : W ≤ V := by rintro _ ⟨_, ky, -⟩; exact ky.down
  refine ⟨W, ⟨hx, kx, e.symm⟩, i.hom, rfl, (ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy', ky, e'⟩ := hy.down
  exact e'.symm

/-- Reflection of the section property along `f` inducing the final
topology on `U`. -/
theorem good_of_pull (f : C(Y, X))
    (hf : ∀ W : Set X, W ⊆ U → IsOpen (f ⁻¹' W) → IsOpen W)
    (h : ((TopSite.map f).pullSheets a).Good (U := Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s := by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy, -⟩ := h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)

end Good

end Sheets

namespace TopSite

abbrev val (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev subtype (W : Set X) := map (val W)

end TopSite

namespace Sheets

section Subtype

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Restriction to a subspace. -/
abbrev onSet (a : TopSheets A) (W : Set X) : TopSheets (fun x : W => A x) :=
  (TopSite.subtype W).pullSheets a

theorem good_iff_global_onSet {s : (TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩) := by
  constructor
  · intro hs V
    have h : V ≤ Opens.comap (TopSite.val U) U := fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho

def secEquivOnSet (a : TopSheets A) (U : Opens X) : a.Sec U ≃ (a.onSet U).Sections where
  toFun s := mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t := mkSec _ (fun x hx => t ⟨x, hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem secEquivOnSet_app (s : a.Sec U) (x : U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp]
theorem secEquivOnSet_symm_app (s : (a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

end Subtype

section Extension

variable {A : X → Type*} {a : TopSheets A} {U : Opens X}

/-- Create a section from a family regular on an open set. -/
def RegOn.sec {s : ∀ x, A x} (h : a.RegOn U s) : a.Sec U := mkSec _ _ h.good

@[simp] theorem RegOn.sec_app {s : ∀ x, A x} (h : a.RegOn U s) (x hx) :
    h.sec x hx = s x := rfl

namespace Hom

variable [∀ x, Zero (A x)] (s : a.Sec U)

open Classical in
/-- Extend a section as a family on the whole space, by zero (of course, not
necessarily regular outside its domain). -/
def extend (x : X) : A x :=
  if h : x ∈ U then s x ⟨h⟩ else 0

@[simp]
theorem extend_of_mem {x : X} (h : x ∈ U) : s.extend x = s x ⟨h⟩ :=
  dite_eq_left h

@[simp]
theorem extend_of_notMem {x : X} (h : x ∉ U) : s.extend x = 0 :=
  dite_eq_right h

theorem regOn_extend : a.RegOn U s.extend :=
  Good.regOn (s.good.congr fun _ h => (s.extend_of_mem h.down).symm)

@[simp]
theorem sec_extend : s.regOn_extend.sec = s :=
  Hom.ext (funext fun _ => funext fun h => s.extend_of_mem h.down)

end Hom

section

variable [∀ x, AddCommGroup (A x)] [a.Additive]

@[simp]
theorem Hom.extend_zero : (0 : a.Sec U).extend = 0 := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx

@[simp]
theorem Hom.extend_add (s t : a.Sec U) : (s + t).extend = s.extend + t.extend := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx, Pi.add_apply, extend_of_mem _ hx, extend_of_mem _ hx]
    rfl
  · simp [hx]

def extendAddHom (a : TopSheets A) [a.Additive] (U : Opens X) :
    a.Sec U →+ ∀ x, A x where
  toFun := Hom.extend
  map_zero' := Hom.extend_zero
  map_add' := Hom.extend_add

@[simp] theorem extendAddHom_apply (s : a.Sec U) : a.extendAddHom U s = s.extend := rfl

end

end Extension

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Top
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modules on ordinary ringed spaces

Here `M : ModSh R`, `R : RingSh (TopSite X)` where `X` is a space.
For `s : M.Raw` (an arbitrary assignment of a stalk element to each point),
we have

* `M.RegAt x s`, regularity at a point
* `M.RegOn W s`, regularity on **a neighborhood** of a set
* `M.HomRegOn N W f`, a stalkwise linear map sends regular germs to
  regular germs at each point of `W`. Beware: this is a pointwise condition;
  e.g. even for a singleton it does *not* transport to a neighborhood
  in general. Typically take `W` open.
* `ModSh.GermData` for constructing sheaves from a regularity predicate.
-/

section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {x : X} {U V : Opens X} {W : Set X}

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
variable {a : TopSheets A} {b : TopSheets B} {s t : ∀ x, A x}

section

variable [∀ x, SMul (A x) (B x)] [hs : a.HasSMul b] {m : ∀ x, B x}

lemma RegAt.smul (h : a.RegAt x s) (h' : b.RegAt x m) : b.RegAt x (s • m) :=
  hs.smul.regAt h h'

end

section

variable [∀ x, One (A x)] [∀ x, Mul (A x)]

lemma regAt_one (a : TopSheets A) [a.HasMul] (x : X) : a.RegAt x 1 :=
  a.global_one.regAt x

variable [hm : a.HasMul]

lemma RegAt.mul (h : a.RegAt x s) (h' : a.RegAt x t) : a.RegAt x (s * t) :=
  hm.mul.regAt h h'

end

/-- Reflection of regularity by an injective family of maps. -/
lemma regAt_reflect [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (hs : b.RegAt x (fun y ↦ f y (s y))) :
    a.RegAt x s := by
  obtain ⟨t, ht, e⟩ := a.exists_regAt (s x)
  apply ht.congr
  filter_upwards [hi, (hf ht).eventuallyEq hs (congrArg _ e)] with y h h' using h h'

lemma good_of_regAt [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ x ∈ U, ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    {r : (TopSite X).Fam A U} (hr : a.Good r) :
    b.Good (fun y h ↦ f y (r y h)) := by
  obtain ⟨t, ht, e⟩ := hr.exists_extend
  have h : b.RegOn U (fun y ↦ f y (t y)) := fun y hy ↦ hf y hy (ht hy)
  exact h.good.congr (fun y hy ↦ congrArg (f y) (e y hy))

end Sheets

variable {R : RingSh (TopSite X)}

namespace RingSh

variable (M : RingSh (TopSite X))

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regAt_one (x : X) : M.RegAt x 1 := M.sheets.regAt_one x

end RingSh

namespace ModSh

variable (M : ModSh R)

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x

end ModSh

namespace ModSh

/-- Preservation of regularity on a set. Typically take `W` open; see caveat above. -/
def HomRegOn (M : ModSh R) (N : ModSh R) (W : Set X)
    (f : ∀ x, M x →ₗ[R x] N x) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃s⦄, M.RegAt x s → N.RegAt x (fun y ↦ f y (s y))

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

namespace HomRegOn

variable (hf : M.HomRegOn N W f)
include hf

omit hf

lemma good (h : M.HomRegOn N U f) {s : M.Fam U} (hs : M.Good s) :
    N.Good (fun y hy ↦ f y (s y hy)) :=
  Sheets.good_of_regAt (f := fun x ↦ f x) (fun _ hx _ ht ↦ h hx ht) hs

/-- Induced map on sections. -/
def sec (h : M.HomRegOn N U f) : M.Sec U →ₗ[R.Sec U] N.Sec U where
  toFun s := N.sheets.mkSec _ (h.good s.good)
  map_add' s t := by ext; exact map_add (f _) _ _
  map_smul' _ _ := by ext; exact map_smul (f _) _ _

@[simp]
lemma sec_apply (h : M.HomRegOn N U f) (s : M.Sec U) (x : X) (hx) :
    h.sec s x hx = f x (s x hx) := rfl

def hom (h : M.HomRegOn N Set.univ f) : M.Hom N :=
  ⟨f, Sheets.map_of_regAt fun _ _ ht ↦ h (Set.mem_univ _) ht⟩

@[simp] lemma hom_stalk (h : M.HomRegOn N Set.univ f) : h.hom.stalk = f := rfl

end HomRegOn
end ModSh

structure RingSh.GermData (A : X → Type*) [∀ x, CommRing (A x)] extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  one {p} : RegAt p 1
  mul {p s t} : RegAt p s → RegAt p t → RegAt p (s * t)

structure ModSh.GermData (R : RingSh (TopSite X)) (A : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
    extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  smul {p a s} : R.RegAt p a → RegAt p s → RegAt p (a • s)

variable {A : X → Type*}

lemma SheetGerms.additive_mk [∀ x, AddCommGroup (A x)] (d : SheetGerms A)
    (zero : ∀ x, d.RegAt x 0)
    (add : ∀ x s t, d.RegAt x s → d.RegAt x t → d.RegAt x (s+t))
    (neg : ∀ x s, d.RegAt x s → d.RegAt x (-s)) :
    d.sheets.Additive where
  zero := Sheets.global_of_regAt fun x ↦ d.regAt_sheets.mpr (zero x)
  add := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (add _ _ _ (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))
  neg := Sheets.map_of_regAt fun _ _ h ↦ d.regAt_sheets.mpr (neg _ _ (d.regAt_sheets.mp h))

namespace RingSh.GermData

variable [∀ x, CommRing (A x)] (d : RingSh.GermData A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasMul : d.sheets.HasMul where
  one := Sheets.global_of_regAt fun _ ↦ d.regAt_sheets.mpr d.one
  mul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.mul (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))

@[implicit_reducible]
def ringSh : RingSh (TopSite X) where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_one := d.hasMul.one _
  good_mul := fun h h' ↦ d.hasMul.mul h h'

@[simp] lemma regAt_ringSh {s : ∀ x, A x} : d.ringSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end RingSh.GermData

namespace ModSh.GermData

variable [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
  (d : ModSh.GermData R A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasSMul : R.sheets.HasSMul d.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.smul h (d.regAt_sheets.mp h'))

@[implicit_reducible]
def modSh : ModSh R where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_smul := fun h h' ↦ d.hasSMul.smul h h'

@[simp] lemma regAt_modSh {s : ∀ x, A x} : d.modSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end ModSh.GermData

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_TopMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Maps of modules on spaces
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
  {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {g : C(Y, Z)}
  {φ : RingSh.Map (TopSite.map f) S R}
variable {U : Opens X} {V : Opens Y} {x : X} {W : Set X}

def TopSite.secLE (h : U ≤ Opens.comap f V) : ((map f).over V).Sec U :=
  Sheets.mkSec _ (fun _ hx ↦ ⟨h hx.down⟩) trivial

namespace RingSh.Map

variable (φ)

lemma regAt {s : S.Raw} (h : S.RegAt (f x) s) : R.RegAt x (φ.rawMap s) :=
  φ.good.regAt (h.pull f)

/-- Restriction to any pair of opens. -/
def appLE (h : U ≤ Opens.comap f V) : S.Sec V →+* R.Sec U :=
  φ.sec (TopSite.secLE h)

def app (V : Opens Y) : S.Sec V →+* R.Sec (Opens.comap f V) :=
  φ.appLE le_rfl

@[simp] lemma appLE_apply (h : U ≤ Opens.comap f V) (s : S.Sec V) (x : X) (hx) :
    φ.appLE h s x hx = φ x (s (f x) ⟨h hx.down⟩) := rfl

@[simp] lemma app_apply (s : S.Sec V) (x : X) (hx) :
    φ.app V s x hx = φ x (s (f x) hx) := rfl

/-- Composition, strictly over the composite continuous map. -/
def topComp (ψ : Map (TopSite.map g) T S) : Map (TopSite.map (g.comp f)) T R where
  stalk x := (φ x).comp (ψ (f x))
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ φ.regAt (ψ.regAt h)

@[simp] lemma topComp_stalk (ψ : Map (TopSite.map g) T S) (x : X) :
    φ.topComp ψ x = (φ x).comp (ψ (f x)) := rfl

@[simp] lemma topComp_rawMap (ψ : Map (TopSite.map g) T S) :
    (φ.topComp ψ).rawMap = φ.rawMap.comp ψ.rawMap := rfl

def topId (R : RingSh (TopSite X)) : Map (TopSite.map (.id X)) R R where
  stalk x := RingHom.id (R x)
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ h

@[simp] lemma topId_stalk (x : X) : topId R x = RingHom.id (R x) := rfl

@[simp] lemma topId_rawMap : (topId R).rawMap = RingHom.id _ := rfl

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

lemma regAt {s : N.Raw} (h : N.RegAt (f x) s) : M.RegAt x (u.rawMap s) :=
  u.good.regAt (h.pull f)

def appLE (h : U ≤ Opens.comap f V) : N.Sec V →ₛₗ[φ.appLE h] M.Sec U :=
  u.sec (TopSite.secLE h)

def app (V : Opens Y) : N.Sec V →ₛₗ[φ.app V] M.Sec (Opens.comap f V) :=
  u.appLE le_rfl

@[simp] lemma appLE_apply (h : U ≤ Opens.comap f V) (s : N.Sec V) (x : X) (hx) :
    u.appLE h s x hx = u x (s (f x) ⟨h hx.down⟩) := rfl

@[simp] lemma app_apply (s : N.Sec V) (x : X) (hx) :
    u.app V s x hx = u x (s (f x) hx) := rfl

variable {P : ModSh T} {ψ : RingSh.Map (TopSite.map g) T S}

def topComp (v : Map ψ P N) : Map (φ.topComp ψ) P M where
  stalk x := u.comp v x
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ u.regAt (v.regAt h)

@[simp] lemma topComp_stalk_apply (v : Map ψ P N) (x : X) (s : P (g (f x))) :
    u.topComp v x s = u x (v (f x) s) := rfl

@[simp] lemma topComp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.topComp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def topId (M : ModSh R) : Map (RingSh.Map.topId R) M M where
  stalk x := id M x
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ h

@[simp] lemma topId_stalk_apply (x : X) (s : M x) : topId M x s = s := rfl

@[simp] lemma topId_rawMap_apply (s : M.Raw) : (topId M).rawMap s = s := rfl

end ModSh.Map

namespace ModSh

/-- As `HomRegOn`, for a relative map. -/
def MapRegOn (φ : RingSh.Map (TopSite.map f) S R)
    (N : ModSh S) (M : ModSh R) (W : Set X)
    (u : ∀ x, N (f x) →ₛₗ[φ x] M x) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃s⦄, N.RegAt (f x) s → M.RegAt x (fun y ↦ u y (s (f y)))

lemma Map.mapRegOn (u : Map φ N M) (W : Set X) : MapRegOn φ N M W u :=
  fun _ _ _ h ↦ u.regAt h

namespace MapRegOn

variable {u : ∀ x, N (f x) →ₛₗ[φ x] M x}

lemma regAt_pull (h : MapRegOn φ N M W u) (hx : x ∈ W) {s : ∀ x, N (f x)}
    (hs : ((TopSite.map f).pullMod N).RegAt x s) :
    M.RegAt x (fun y ↦ u y (s y)) := by
  obtain ⟨t, ht, e⟩ := Sheets.regAt_pull_iff.mp hs
  exact (h hx ht).congr (e.mono fun y ↦ congrArg (u y))

lemma good (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V)
    {s : N.Fam V} (hs : N.Good s) :
    M.Good (fun y hy ↦ u y (s (f y) ⟨e hy.down⟩) : M.Fam U) :=
  Sheets.good_of_regAt (a := ((TopSite.map f).pullMod N).sheets)
    (f := fun x ↦ u x) (fun _ hx _ ↦ h.regAt_pull hx)
    ((hs.pull f).res (CategoryTheory.homOfLE e))

def appLE (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V) :
    N.Sec V →ₛₗ[φ.appLE e] M.Sec U where
  toFun s := M.sheets.mkSec _ (h.good e s.good)
  map_add' _ _ := by ext; exact map_add (u _) _ _
  map_smul' _ _ := by ext; exact LinearMap.map_smulₛₗ (u _) _ _

@[simp] lemma appLE_apply (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V)
    (s : N.Sec V) (x : X) (hx) :
    h.appLE e s x hx = u x (s (f x) ⟨e hx.down⟩) := rfl

end MapRegOn
end ModSh

namespace RingSh

abbrev onSet (R : RingSh (TopSite X)) (W : Set X) : RingSh (TopSite W) :=
  (TopSite.subtype W).pullRing R

def secEquivOnSet (R : RingSh (TopSite X)) (U : Opens X) :
    R.Sec U ≃+* (R.onSet U).Sections where
  toEquiv := R.sheets.secEquivOnSet U
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma secEquivOnSet_apply (s : R.Sec U) (x : U) :
    R.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp] lemma secEquivOnSet_symm_apply (s : (R.onSet U).Sections) (x hx) :
    (R.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

end RingSh

namespace ModSh

abbrev onSet (M : ModSh R) (W : Set X) : ModSh (R.onSet W) :=
  (TopSite.subtype W).pullMod M

def secEquivOnSet (M : ModSh R) (U : Opens X) :
    M.Sec U ≃+ (M.onSet U).Sections where
  __ := M.sheets.secEquivOnSet U
  map_add' _ _ := rfl

@[simp] lemma secEquivOnSet_apply (s : M.Sec U) (x : U) :
    M.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp] lemma secEquivOnSet_symm_apply (s : (M.onSet U).Sections) (x hx) :
    (M.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

variable {P : ModSh R}

def HomRegOn.onSet {u : ∀ x, M x →ₗ[R x] P x} (h : M.HomRegOn P W u) :
    (M.onSet W).Hom (P.onSet W) where
  stalk x := u x
  good := Sheets.map_pull_iff.mpr fun x s hs ↦
    Sheets.RegAt.pull (b := P.sheets) (x := x) (TopSite.val W)
      (s := fun y ↦ u y (s y)) (h x.property hs)

@[simp] lemma HomRegOn.onSet_stalk {u : ∀ x, M x →ₗ[R x] P x}
    (h : M.HomRegOn P W u) (x : W) (v : M x) :
    h.onSet x v = u x v := rfl

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

structure LineBundle (R : RingSh (TopSite X)) where
  sheets : TopSheets (fun x : X => R x)
  trivialization (x : X) :
    ∃ u : R.Rawˣ, ∀ᶠ y in 𝓝 x, ∀ s, sheets.RegAt y s ↔ R.RegAt y (↑(u⁻¹) * s)

namespace LineBundle

abbrev RegAt (L : LineBundle R) (x : X) (s : R.Raw) := L.sheets.RegAt x s
def RegOn (L : LineBundle R) (W : Set X) (s : R.Raw) := ∀ ⦃x⦄, x ∈ W → L.RegAt x s
def Reg (L : LineBundle R) (s : R.Raw) := ∀ x, L.RegAt x s

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem exists_frame (L : LineBundle R) (x : X) : ∃ u : R.Rawˣ, L.RegAt x u := by
  obtain ⟨u, hu⟩ := L.trivialization x
  refine ⟨u, (hu.self_of_nhds u).mpr ?_⟩
  rw [Units.inv_mul]
  exact R.regAt_one x

theorem RegAt.left_mul (hs : L.RegAt x s) (ht : R.RegAt x t) :
    L.RegAt x (t * s) := by
  obtain ⟨u, hu⟩ := L.trivialization x
  apply (hu.self_of_nhds _).mpr
  rw [mul_left_comm]
  exact ht.mul ((hu.self_of_nhds _).mp hs)

theorem isUnit_apply (u : R.Rawˣ) (x : X) : IsUnit (u.val x) :=
  u.isUnit.map (Pi.evalRingHom R x)

theorem RegAt.mul_frame_iff (hu : L.RegAt x u) :
    L.RegAt x (s * u.val) ↔ R.RegAt x s :=
  ⟨Sheets.regAt_reflect (f := fun y z => z * u.val y) (fun _ => hu.left_mul)
    (Eventually.of_forall fun y => (isUnit_apply u y).isRegular.right),
    hu.left_mul⟩

theorem RegAt.frame_iff (hu : L.RegAt x u) :
    L.RegAt x s ↔ R.RegAt x (↑(u⁻¹) * s) := by
  rw [← hu.mul_frame_iff, mul_comm _ u.val, Units.mul_inv_cancel_left]

theorem RegAt.eventually (h : L.RegAt x s) : ∀ᶠ y in 𝓝 x, L.RegAt y s :=
  Sheets.RegAt.eventually h

@[ext]
theorem ext (h : ∀ x s, L.RegAt x s ↔ M.RegAt x s) : L = M := by
  have : L.sheets = M.sheets := Sheets.eq_of_regAt h
  cases L; cases M; exact (LineBundle.mk.injEq ..).mpr this

theorem ext_frame (h : ∀ x, ∃ u : R.Rawˣ, L.RegAt x u ∧ M.RegAt x u) : L = M :=
  ext fun x _ =>
    let ⟨_, h₁, h₂⟩ := h x
    h₁.frame_iff.trans h₂.frame_iff.symm

@[simp] theorem regAt_zero (L : LineBundle R) (x : X) : L.RegAt x 0 := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_zero]
  exact R.regAt_zero x

theorem RegAt.add (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s + t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_add]
  exact (hu.frame_iff.mp hs).add (hu.frame_iff.mp ht)

theorem RegAt.neg (hs : L.RegAt x s) : L.RegAt x (-s) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_neg]
  exact (hu.frame_iff.mp hs).neg

instance instAdditiveStalkSheets (L : LineBundle R) : L.sheets.Additive where
  zero := Sheets.global_of_regAt (L.regAt_zero)
  add := Sheets.map₂_of_regAt fun _ _ _ => RegAt.add
  neg := Sheets.map_of_regAt fun _ _ => RegAt.neg

instance instHasSMulStalkSheetsSheets (L : LineBundle R) : R.sheets.HasSMul L.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' => RegAt.left_mul h' h

@[implicit_reducible]
def toMod (L : LineBundle R) : ModSh R where
  stalk := R
  sheets := L.sheets
  good_zero := L.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := Sheets.Good.smul

@[simp] theorem toMod_regAt : L.toMod.RegAt x s ↔ L.RegAt x s := Iff.rfl
@[simp] theorem toMod_regOn : L.toMod.RegOn U s ↔ L.RegOn U s := Iff.rfl

instance instOne : One (LineBundle R) :=
  ⟨⟨R.sheets, fun _ => ⟨1, Eventually.of_forall fun _ _ => by
    rw [inv_one, Units.val_one, one_mul]⟩⟩⟩

@[simp] theorem toMod_one : (1 : LineBundle R).toMod = R.self := rfl
@[simp] theorem one_regAt : (1 : LineBundle R).RegAt x s ↔ R.RegAt x s := Iff.rfl
@[simp] theorem one_regOn : (1 : LineBundle R).RegOn U s ↔ R.RegOn U s := Iff.rfl

theorem regAt_one (R : RingSh (TopSite X)) (x : X) :
    (1 : LineBundle R).RegAt x 1 :=
  R.regAt_one x

/-- Local frames with regular transition functions define a line. -/
structure Atlas (R : RingSh (TopSite X)) where
  Frame (x : X) (u : R.Rawˣ) : Prop
  eventually {x : X} {u : R.Rawˣ} : Frame x u → ∀ᶠ y in 𝓝 x, Frame y u
  cover (x : X) : ∃ u, Frame x u
  compat {x : X} {u v : R.Rawˣ} : Frame x u → Frame x v → R.RegAt x (↑(u⁻¹) * v.val)

def atlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x u
  eventually := RegAt.eventually
  cover := L.exists_frame
  compat hu hv := hu.frame_iff.mp hv

namespace Atlas

section

variable (a : Atlas R) (N : ModSh R)

def Twisted (x : X) (n : N.Raw) : Prop :=
  ∃ u, a.Frame x u ∧ N.RegAt x ((u⁻¹).val • n)

variable {a} {N}

theorem twisted_iff {n : N.Raw} (hu : a.Frame x u) :
    a.Twisted N x n ↔ N.RegAt x ((u⁻¹).val • n) := by
  refine ⟨?_, fun h => ⟨u, hu, h⟩⟩
  rintro ⟨v, hv, h⟩
  have := (a.compat hu hv).smul h
  rwa [← mul_smul, mul_assoc, Units.mul_inv, mul_one] at this

variable (a) (N)

def twistData : ModSh.GermData R N where
  RegAt := a.Twisted N
  congr h e := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, h.congr (e.mono fun y hy =>
      congrArg (fun z : N y => (u⁻¹).val y • z) hy)⟩
  eventually h := by
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [a.eventually hu, h.eventually] with _ h₁ h₂ using ⟨u, h₁, h₂⟩
  exists_regAt {x} z := by
    obtain ⟨u, hu⟩ := a.cover x
    obtain ⟨w, hw⟩ := MulAction.surjective (isUnit_apply u x).unit z
    obtain ⟨n, hn, rfl⟩ := N.exists_regAt w
    exact ⟨u.val • n, ⟨u, hu, by rwa [← mul_smul, Units.inv_mul, one_smul]⟩, hw⟩
  local_eq h h' e := by
    obtain ⟨u, hu, h⟩ := h
    exact (h.eventuallyEq ((twisted_iff hu).mp h')
      (by rw [Pi.smul_apply', Pi.smul_apply', e])).mono fun y hy =>
        MulAction.injective (isUnit_apply (u⁻¹) y).unit hy
  zero {x} := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, hu, by rw [smul_zero]; apply N.regAt_zero⟩
  add h h' := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_add]; exact h.add ((twisted_iff hu).mp h')⟩
  neg h := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_neg]; exact h.neg⟩
  smul h h' := by
    obtain ⟨u, hu, h'⟩ := h'
    exact ⟨u, hu, by rw [smul_comm]; exact h.smul h'⟩

theorem twistData_iff (hu : a.Frame x u) {n : N.Raw} :
    (a.twistData N).sheets.RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  (a.twistData N).regAt_sheets.trans (twisted_iff hu)

end

/-- Line bundle constructed from local frames. -/
def line (a : Atlas R) : LineBundle R where
  sheets := (a.twistData R.self).sheets
  trivialization x := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, (a.eventually hu).mono fun _ hy _ => a.twistData_iff R.self hy⟩

theorem regAt_line (a : Atlas R) (h : a.Frame x u) : a.line.RegAt x u := by
  refine (a.twistData_iff R.self h).mpr ?_
  change R.RegAt _ (↑(u⁻¹) * u.val)
  rw [Units.inv_mul]
  exact R.regAt_one x

end Atlas

end LineBundle

/-- Twist of a module by a line bundle. -/
abbrev ModSh.twist (M : ModSh R) (L : LineBundle R) : ModSh R :=
  { (L.atlas.twistData M).modSh with
    stalk := M
    instAddCommGroup := M.instAddCommGroup
    instModule := M.instModule }

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem RegAt.twist_iff (hu : L.RegAt x u) {N : ModSh R} {n : N.Raw} :
    (N.twist L).RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  L.atlas.twistData_iff N hu

instance instMul : Mul (LineBundle R) :=
  ⟨fun L M => {
    sheets := (M.toMod.twist L).sheets
    trivialization x := by
      obtain ⟨u, hu⟩ := L.exists_frame x
      obtain ⟨v, hv⟩ := M.exists_frame x
      refine ⟨u * v, ?_⟩
      filter_upwards [hu.eventually, hv.eventually] with y hy hy' s
      rw [mul_inv_rev, Units.val_mul, mul_assoc]
      exact (hy.twist_iff (N := M.toMod)).trans hy'.frame_iff
  }⟩

theorem RegAt.line_mul_iff (hu : L.RegAt x u) :
    (L * M).RegAt x s ↔ M.RegAt x (↑(u⁻¹) * s) :=
  hu.twist_iff (N := M.toMod)

theorem RegAt.mul (hs : L.RegAt x s) (ht : M.RegAt x t) :
    (L * M).RegAt x (s * t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.line_mul_iff, ← mul_assoc]
  exact ht.left_mul (hu.frame_iff.mp hs)

def invAtlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x ↑(u⁻¹)
  eventually := RegAt.eventually
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u⁻¹, by rwa [inv_inv]⟩
  compat hu hv := by
    have := hv.frame_iff.mp hu
    rwa [inv_inv, mul_comm] at this

instance instInv : Inv (LineBundle R) := ⟨fun L => L.invAtlas.line⟩

theorem RegAt.inv (hu : L.RegAt x u) :
    (L⁻¹).RegAt x ↑(u⁻¹) :=
  L.invAtlas.regAt_line (show L.RegAt x ↑(u⁻¹⁻¹) by rwa [inv_inv])

instance instCommGroup : CommGroup (LineBundle R) where
  mul_assoc L M N := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    obtain ⟨w, hw⟩ := N.exists_frame x
    exact ⟨u * v * w, (hu.mul hv).mul hw, by rw [mul_assoc u]; exact hu.mul (hv.mul hw)⟩
  mul_comm L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    exact ⟨u * v, hu.mul hv, by rw [mul_comm u]; exact hv.mul hu⟩
  one_mul L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [one_mul] using (regAt_one R x).mul hu, hu⟩
  mul_one L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [mul_one] using hu.mul (regAt_one R x), hu⟩
  inv_mul_cancel L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨1, by simpa only [Units.inv_mul, Units.val_one] using hu.inv.mul hu, regAt_one R x⟩

theorem RegAt.exists_inv (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∃ t, (L⁻¹).RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨t, ht, rfl⟩ := (L⁻¹).sheets.exists_regAt v
  have := hs.mul ht
  rw [mul_inv_cancel] at this
  exact ⟨t, ht, this.eventuallyEq (regAt_one R x) hv⟩

theorem RegAt.eventually_isUnit (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  let ⟨_, _, e⟩ := hs.exists_inv h
  e.mono fun _ hy => isUnit_iff_exists_inv.mpr ⟨_, hy⟩

section unitize

variable {ι : Type*} {A : ι → Type*} [∀ i, Monoid (A i)]

open Classical in
/-- Modify a family to be pointwise a unit, keeping values where already a unit. -/
def unitize (f : ∀ i, A i) : (∀ i, A i)ˣ :=
  (show IsUnit (fun i => if IsUnit (f i) then f i else 1) from
    Pi.isUnit_iff.mpr <| by
      intro i
      split
      · assumption
      · exact isUnit_one).unit

open Classical in
theorem unitize_apply {f : ∀ i, A i} {i} (h : IsUnit (f i)) :
    (unitize f).val i = f i :=
  ite_eq_left h

end unitize

@[simp] theorem regOn_zero (L : LineBundle R) (U : Set X) : L.RegOn U 0 :=
  fun x _ => L.regAt_zero x

@[simp] theorem reg_zero (L : LineBundle R) : L.Reg 0 :=
  fun x => L.regAt_zero x

theorem Reg.mul (hs : L.Reg s) (ht : M.Reg t) :
    (L * M).Reg (s * t) :=
  fun x => (hs x).mul (ht x)

theorem Reg.regOn (hs : L.Reg s) (U : Set X) : L.RegOn U s :=
  fun x _ => hs x

@[simp] theorem regOn_univ : L.RegOn Set.univ s ↔ L.Reg s :=
  ⟨fun h x => h (Set.mem_univ x), fun h => h.regOn _⟩

@[simp] theorem sheets_regOn : L.sheets.RegOn U s ↔ L.RegOn U s := Iff.rfl

def principalAtlas (u : R.Rawˣ) : Atlas R where
  Frame _ v := u = v
  eventually h := Eventually.of_forall fun _ => h
  cover _ := ⟨u, rfl⟩
  compat := by
    rintro x _ _ rfl rfl
    rw [Units.inv_mul]
    exact R.regAt_one x

/-- Change of discontinuous framing by a unit.
`principal R u * L` is obtained from `L` via multiplication by `u`. -/
def principal (R : RingSh (TopSite X)) : R.Rawˣ →* LineBundle R where
  toFun u := (principalAtlas u).line
  map_one' := ext_frame fun x => ⟨1, Atlas.regAt_line _ rfl, regAt_one R x⟩
  map_mul' u v := ext_frame fun _ =>
    ⟨u * v, Atlas.regAt_line _ rfl,
      ((principalAtlas u).regAt_line rfl).mul ((principalAtlas v).regAt_line rfl)⟩

theorem reg_principal (R : RingSh (TopSite X)) (u : R.Rawˣ) : (principal R u).Reg u :=
  fun _ => (principalAtlas u).regAt_line rfl

@[simp]
theorem regAt_principal_mul :
    (principal R u * L).RegAt x (u.val * s) ↔ L.RegAt x s := by
  rw [(reg_principal R u x).line_mul_iff, Units.inv_mul_cancel_left]

@[simp]
theorem reg_principal_mul :
    (principal R u * L).Reg (u.val * s) ↔ L.Reg s :=
  forall_congr' fun _ => regAt_principal_mul

/-- The equivalence relation of being isomorphic as line bundles. -/
def Isomorphic (L M : LineBundle R) : Prop :=
  ∃ u, principal R u * L = M

namespace Isomorphic

@[refl]
theorem refl (L : LineBundle R) : L.Isomorphic L :=
  ⟨1, by rw [map_one, one_mul]⟩

@[symm]
theorem symm (h : L.Isomorphic M) : M.Isomorphic L := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_LinePull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pullback of line bundles

The discontinuous framing model makes this strictly functorial.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open LineBundle Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
variable {f : C(X, Y)} {g : C(Y, Z)}
variable (φ : RingSh.Map (TopSite.map f) S R) (ψ : RingSh.Map (TopSite.map g) T S)
variable {x : X} {U : Set X} {L L' : LineBundle S}

namespace RingSh.Map

def lineAtlas (L : LineBundle S) : LineBundle.Atlas R where
  Frame x v := ∃ u : S.Rawˣ, L.RegAt (f x) u ∧ Units.map φ.rawMap.toMonoidHom u = v
  eventually := by
    rintro x _ ⟨u, hu, rfl⟩
    exact (f.continuous.continuousAt.eventually hu.eventually).mono fun _ h => ⟨u, h, rfl⟩
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    exact ⟨_, u, hu, rfl⟩
  compat := by
    rintro x _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have := φ.regAt (hu.frame_iff.mp hv)
    rw [← map_inv]
    rwa [map_mul] at this

theorem regAt_lineAtlas {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineAtlas L).line.RegAt x (φ.rawMap s) := by
  obtain ⟨u, hu⟩ := L.exists_frame (f x)
  rw [((φ.lineAtlas L).regAt_line ⟨u, hu, rfl⟩).frame_iff, ← map_inv]
  have := φ.regAt (hu.frame_iff.mp hs)
  rwa [map_mul] at this

def lineMap : LineBundle S →* LineBundle R where
  toFun L := (φ.lineAtlas L).line
  map_one' := ext_frame fun x => ⟨1,
    by simpa only [map_one, Units.val_one] using φ.regAt_lineAtlas (LineBundle.regAt_one S (f x)),
    LineBundle.regAt_one R x⟩
  map_mul' L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    obtain ⟨v, hv⟩ := M.exists_frame (f x)
    exact ⟨Units.map φ.rawMap.toMonoidHom (u * v),
      φ.regAt_lineAtlas (hu.mul hv),
      by rw [map_mul]; exact (φ.regAt_lineAtlas hu).mul (φ.regAt_lineAtlas hv)⟩

theorem regAt_lineMap {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineMap L).RegAt x (φ.rawMap s) :=
  φ.regAt_lineAtlas hs

theorem reg_lineMap {s : S.Raw} (hs : L.Reg s) :
    (φ.lineMap L).Reg (φ.rawMap s) :=
  fun x => φ.regAt_lineMap (hs (f x))

@[simp]
theorem topId_lineMap :
    (topId R).lineMap = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro L
  exact ext_frame fun x =>
    let ⟨u, hu⟩ := L.exists_frame x
    ⟨u, (topId R).regAt_lineMap hu, hu⟩

@[simp]
theorem topComp_lineMap :
    (φ.topComp ψ).lineMap = φ.lineMap.comp ψ.lineMap := by
  apply MonoidHom.ext
  intro L
  exact ext_frame fun x =>
    let ⟨u, hu⟩ := L.exists_frame (g (f x))
    ⟨Units.map (φ.topComp ψ).rawMap.toMonoidHom u,
      (φ.topComp ψ).regAt_lineMap hu, φ.regAt_lineMap (ψ.regAt_lineMap hu)⟩

/-- Pullback comparison map. On stalks it is the ring map, so identifies
the target with base change of the source. -/
def mapLine (L : LineBundle S) :
    ModSh.Map φ L.toMod (φ.lineMap L).toMod where
  stalk x := {
    toFun := φ x
    map_add' := map_add _
    map_smul' := fun _ _ => map_mul (φ x) _ _ }
  good := Sheets.map_pull_iff.mpr fun _ _ hs => φ.regAt_lineMap hs

@[simp] theorem mapLine_stalk_apply (L : LineBundle S) (x : X) (a : S (f x)) :
    φ.mapLine L x a = φ x a := rfl

@[simp] theorem mapLine_rawMap_apply (L : LineBundle S) (s : S.Raw) :
    (φ.mapLine L).rawMap s = φ.rawMap s := rfl

end RingSh.Map

namespace ModSh

variable {N : ModSh S} {M : ModSh R} {φ}

theorem MapRegOn.twist {u : ∀ x, N (f x) →ₛₗ[φ x] M x} (h : MapRegOn φ N M U u)
    (L : LineBundle S) :
    MapRegOn φ (N.twist L) (M.twist (φ.lineMap L)) U u := by
  intro x hx s hs
  obtain ⟨v, hv⟩ := L.exists_frame (f x)
  have hv' : (φ.lineMap L).RegAt x ↑(Units.map φ.rawMap.toMonoidHom v) := φ.regAt_lineMap hv
  rw [hv'.twist_iff, ← map_inv]
  exact (h hx (hv.twist_iff.mp hs)).congr (Eventually.of_forall fun y => (u y).map_smulₛₗ _ _)

def Map.twist (u : Map φ N M) (L : LineBundle S) :
    Map φ (N.twist L) (M.twist (φ.lineMap L)) where
  stalk := u.stalk
  good := Sheets.map_pull_iff.mpr fun x _ h =>
    (u.mapRegOn Set.univ).twist L (Set.mem_univ x) h

@[simp] theorem Map.twist_stalk (u : Map φ N M) (L : LineBundle S) (x : X) :
    u.twist L x = u x := rfl

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_UnitOpen
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/

section

namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

lemma mem_unitOpen : x ∈ X.unitOpen s ↔ ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  mem_interior_iff_mem_nhds

lemma isUnit_of_mem_unitOpen (h : x ∈ X.unitOpen s) : IsUnit (s x) :=
  (mem_unitOpen.mp h).self_of_nhds

lemma le_unitOpen : U ≤ X.unitOpen s ↔ ∀ x ∈ U, IsUnit (s x) :=
  ⟨fun h _ hx => isUnit_of_mem_unitOpen (h hx), fun h _ hx =>
    mem_unitOpen.mpr (mem_of_superset (U.isOpen.mem_nhds hx) (fun y hy => h y hy))⟩

lemma unitOpen_eq_top : X.unitOpen s = ⊤ ↔ IsUnit s := by
  rw [eq_top_iff, le_unitOpen, Pi.isUnit_iff]
  simp

lemma unitOpen_congr {t : X.Raw} (e : ∀ x ∈ U, s x = t x) :
    U ⊓ X.unitOpen s = U ⊓ X.unitOpen t := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [← e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)

variable (X)

@[simp] lemma unitOpen_one : X.unitOpen 1 = ⊤ :=
  unitOpen_eq_top.mpr isUnit_one

@[simp] lemma unitOpen_zero : X.unitOpen 0 = ⊥ :=
  bot_unique fun _ hx => (not_isUnit_zero (isUnit_of_mem_unitOpen hx)).elim

@[simp] lemma unitOpen_coe_unit (u : X.Rawˣ) : X.unitOpen u = ⊤ :=
  unitOpen_eq_top.mpr u.isUnit

@[simp] lemma unitOpen_mul (s t : X.Raw) :
    X.unitOpen (s * t) = X.unitOpen s ⊓ X.unitOpen t := by
  ext x
  simp [mem_unitOpen, IsUnit.mul_iff, eventually_and]

variable {X}

@[simp]
lemma unitOpen_rawOf (X : Scheme.{u}) (U : X.Opens) (a : Γ(X, U)) :
    X.unitOpen (X.rawOf U a) = X.basicOpen a := by
  apply le_antisymm
  · intro x hx
    have hu := isUnit_of_mem_unitOpen hx
    by_cases h : x ∈ U
    · rw [X.rawOf_apply a h] at hu
      exact (X.mem_basicOpen a x h).mpr hu
    · simp [rawOf, h] at hu
  · exact le_unitOpen.mpr fun x hx => by
      rw [X.rawOf_apply a (X.basicOpen_le a hx)]
      exact (X.mem_basicOpen a x _).mp hx

namespace Hom

variable (f : X ⟶ Y)

@[simp] lemma isUnit_rawMap (s : Y.Raw) (x : X) :
    IsUnit (f.rawMap s x) ↔ IsUnit (s (f x)) :=
  isUnit_map_iff (f.mapOs x) _

/-! Additional API for restriction along open immersions. -/

lemma bijective_mapOs [IsOpenImmersion f] (x : X) : Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

end Hom

end

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Sheaf
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_rawOf _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

def germData : RingSh.GermData X.Os where
  RegAt := X.RegAt
  congr := RegAt.congr
  eventually := RegAt.eventually
  exists_regAt := X.exists_regAt
  local_eq := RegAt.eventuallyEq
  zero := X.regAt_zero _
  one := X.regAt_one _
  add := RegAt.add
  neg := RegAt.neg
  mul := RegAt.mul

/-- The structure sheaf. -/
@[implicit_reducible]
def 𝒪 : RingSh (TopSite X) :=
  X.germData.ringSh


lemma regAt_𝒪 {x : X} {s : X.Raw} : X.𝒪.RegAt x s ↔ X.RegAt x s :=
  X.germData.regAt_ringSh

lemma regOn_𝒪 {W : Set X} {s : X.Raw} : X.𝒪.RegOn W s ↔ X.RegOn W s :=
  ⟨fun h _ hx ↦ X.regAt_𝒪.mp (h hx), fun h _ hx ↦ X.regAt_𝒪.mpr (h _ hx)⟩

variable {X}

lemma RegAt.to𝒪 {x : X} {s : X.Raw} (h : X.RegAt x s) : X.𝒪.RegAt x s :=
  X.regAt_𝒪.mpr h

lemma RegOn.to𝒪 {W : Set X} {s : X.Raw} (h : X.RegOn W s) : X.𝒪.RegOn W s :=
  X.regOn_𝒪.mpr h

variable {Y Z : Scheme.{0}}

namespace Hom

variable (f : X ⟶ Y)

/-- Underlying continuous map. -/
abbrev cts : C(X, Y) := f.base.hom

/-- The induced map of structure sheaves. -/
@[implicit_reducible]
def map𝒪 : RingSh.Map (TopSite.map f.cts) Y.𝒪 X.𝒪 where
  stalk := f.mapOs
  good := Sheets.map_pull_iff.mpr fun x _ hs ↦
    X.regAt_𝒪.mpr ((Y.regAt_𝒪.mp hs).map f x)

lemma map𝒪_comp (g : Y ⟶ Z) :
    (f ≫ g).map𝒪 = f.map𝒪.topComp g.map𝒪 :=
  RingSh.Map.ext (funext (f.comp_mapOs g))

end Hom

variable (X)

/-- A regular function viewed as a section. -/
def toSec (U : X.Opens) (s : Γ(X, U)) : X.𝒪.Sec U :=
  X.𝒪.sheets.mkSec (fun x hx ↦ X.germOs U x hx.down s) <|
    (X.regOn_rawOf U s).to𝒪.good.congr fun _ hx ↦ X.rawOf_apply s hx.down

@[simp] lemma toSec_apply (U : X.Opens) (s : Γ(X, U)) (x : X) (hx) :
    X.toSec U s x hx = X.germOs U x hx.down s := rfl

/-- View a section as a regular function. -/
def fromSec (U : X.Opens) (s : X.𝒪.Sec U) : Γ(X, U) :=
  (X.regOn_𝒪.mp s.regOn_extend).sectionOf

@[simp] lemma germOs_fromSec (U : X.Opens) (s : X.𝒪.Sec U) (x : X) (hx : x ∈ U) :
    X.germOs U x hx (X.fromSec U s) = s x ⟨hx⟩ :=
  ((X.regOn_𝒪.mp s.regOn_extend).germOs_sectionOf x hx).trans (s.extend_of_mem hx)

/-- Ring identification on sections. -/
def secEquiv (U : X.Opens) : Γ(X, U) ≃+* X.𝒪.Sec U where
  toFun := X.toSec U
  invFun := X.fromSec U
  left_inv s := X.germOs_ext fun x hx ↦ X.germOs_fromSec U _ x hx
  right_inv s := by ext x hx; exact X.germOs_fromSec U s x hx.down
  map_add' _ _ := by ext x hx; exact map_add (X.germOs U x hx.down) _ _
  map_mul' _ _ := by ext x hx; exact map_mul (X.germOs U x hx.down) _ _

@[simp] lemma secEquiv_apply {U : X.Opens} (s : Γ(X, U)) (x : X) (hx) :
    X.secEquiv U s x hx = X.germOs U x hx.down s := rfl

@[simp] lemma germOs_secEquiv_symm {U : X.Opens} (s : X.𝒪.Sec U) (x : X) (hx : x ∈ U) :
    X.germOs U x hx ((X.secEquiv U).symm s) = s x ⟨hx⟩ :=
  X.germOs_fromSec U s x hx

@[simp] lemma secEquiv_extend {U : X.Opens} (s : Γ(X, U)) :
    (X.secEquiv U s).extend = X.rawOf U s := rfl

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open AlgebraicGeometry

variable {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
  {M : ModSh X.𝒪} {N : ModSh Y.𝒪} {P : ModSh Z.𝒪}

variable (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

/-- Compose over the composite of scheme morphisms. -/
def schemeComp : Map (f ≫ g).map𝒪 P M where
  stalk x := {
    toFun := fun s ↦ u x (v (f x) s)
    map_add' := (u.topComp v x).map_add
    map_smul' r s := by
      rw [show (f ≫ g).map𝒪 x r = (f.map𝒪.topComp g.map𝒪) x r from
        DFunLike.congr_fun (f.comp_mapOs g x) r]
      exact (u.topComp v x).map_smulₛₗ r s }
  good := (u.topComp v).good

@[simp] lemma schemeComp_stalk_apply (x : X) (s : P (g (f x))) :
    u.schemeComp v x s = u x (v (f x) s) := rfl

@[simp] lemma schemeComp_rawMap_apply (s : P.Raw) :
    (u.schemeComp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def schemeId (M : ModSh X.𝒪) : Map (𝟙 X : X ⟶ X).map𝒪 M M where
  stalk x := {
    toFun := fun s ↦ s
    map_add' _ _ := rfl
    map_smul' r s := by
      rw [show (𝟙 X : X ⟶ X).map𝒪 x r = r from
        DFunLike.congr_fun (Scheme.Hom.id_mapOs x) r]
      rfl }
  good := (topId M).good

@[simp] lemma schemeId_stalk_apply (x : X) (s : M x) :
    schemeId M x s = s := rfl

@[simp] lemma schemeId_rawMap_apply (s : M.Raw) : (schemeId M).rawMap s = s := rfl

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_LineScheme
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on schemes

Use `L : X.Line`. All the `OAI.NumberTheory.Transcendence.LineBundle` API applies.
In particular, `L.RegAt x s`, `L.RegOn U s`, `L.Reg s` predicate
regularity of `s : X.Raw` as a section of `L`.

* `f.lineMap` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : X.Rawˣ, X.principalLine u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace AlgebraicGeometry.Scheme

abbrev Line (X : Scheme.{0}) := LineBundle X.𝒪

/-- Synonym to make the `X.Raw` type explicit. -/
abbrev principalLine (X : Scheme.{0}) : X.Rawˣ →* X.Line :=
  LineBundle.principal X.𝒪

namespace Hom

def lineMap (f : X ⟶ Y) : Y.Line →* X.Line :=
  f.map𝒪.lineMap

@[simp]
theorem comp_lineMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).lineMap = f.lineMap.comp g.lineMap :=
  (congrArg RingSh.Map.lineMap (f.map𝒪_comp g)).trans
    (RingSh.Map.topComp_lineMap f.map𝒪 g.map𝒪)

end Hom

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem RegAt.frame_iff' (hu : L.RegAt x u.val) :
    L.RegAt x s ↔ X.RegAt x (↑(u⁻¹) * s) :=
  hu.frame_iff.trans X.regAt_𝒪

theorem RegOn.frame_iff' (hu : L.RegOn U u.val) :
    L.RegOn U s ↔ X.RegOn U (↑(u⁻¹) * s) :=
  ⟨fun h _ hx => (hu hx).frame_iff'.mp (h hx),
    fun h _ hx => (hu hx).frame_iff'.mpr (h _ hx)⟩

@[simp] theorem reg_principalLine_mul :
    (X.principalLine u * L).Reg (u.val * s) ↔ L.Reg s :=
  reg_principal_mul

theorem RegAt.mem_unitOpen (h : L.RegAt x s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  ⟨Scheme.isUnit_of_mem_unitOpen,
    fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

theorem Reg.mem_unitOpen (h : L.Reg s) : x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  (h x).mem_unitOpen

end

section

variable (f : X ⟶ Y) {L M : Y.Line} {s : Y.Raw} {U : Set Y}

theorem Reg.pull (h : L.Reg s) : (f.lineMap L).Reg (f.rawMap s) :=
  f.map𝒪.reg_lineMap h

theorem Reg.preimage_unitOpen (h : L.Reg s) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  ext x
  change f x ∈ Y.unitOpen s ↔ x ∈ X.unitOpen (f.rawMap s)
  rw [h.mem_unitOpen, (h.pull f).mem_unitOpen, f.isUnit_rawMap]

end

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Tautological
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# O(1) on projective space, and the universal property

* `PSpace.O1`, `PSpace.X`: the tautological quotient and its sections.
* `PSpace.HasCoords f s`: a morphism `f : T ⟶ PSpace ι` has homogeneous coordinates
  `s : ι → T.Raw`, meaning these agree with the pullbacks of `PSpace.X` up to scalar.
  This predicate does *not* mention the line bundle. It implies existence of a unique
  `L : T.Line` such that all the `s` are regular as sections of `L`; then `L` is
  isomorphic to the pullback of O(1).
* For `h : L.Generates s` we have `h.hom` with `h.hasCoords`; this is the unique
  morphism with these coordinates.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {T T' : Scheme.{0}} {ι κ : Type} {L M : T.Line} {s t : ι → T.Raw}

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {σ τ : Type*}

/-- A family of generating global sections. -/
structure Generates (L : T.Line) (s : σ → T.Raw) : Prop where
  reg (i : σ) : L.Reg (s i)
  exists_isUnit (x : T) : ∃ i, IsUnit (s i x)

namespace Generates

variable {v : σ → T.Raw}

theorem exists_mem_unitOpen (h : L.Generates v) (x : T) :
    ∃ i, x ∈ T.unitOpen (v i) :=
  let ⟨i, hi⟩ := h.exists_isUnit x
  ⟨i, (h.reg i).mem_unitOpen.mpr hi⟩

theorem iSup_unitOpen (h : L.Generates v) :
    ⨆ i, T.unitOpen (v i) = ⊤ :=
  top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (h.exists_mem_unitOpen x)

theorem pull (h : L.Generates v) (p : T' ⟶ T) :
    (p.lineMap L).Generates (fun i => p.rawMap (v i)) :=
  ⟨fun i => (h.reg i).pull p, fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit (p x)
    ⟨i, hi.map (p.mapOs x)⟩⟩

theorem mul (h : L.Generates v) {w : τ → T.Raw} (h' : M.Generates w) :
    (L * M).Generates (fun ij : σ × τ => v ij.1 * w ij.2) :=
  ⟨fun _ => (h.reg _).mul (h'.reg _), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    let ⟨j, hj⟩ := h'.exists_isUnit x
    ⟨(i, j), hi.mul hj⟩⟩

theorem scale (h : L.Generates v) (u : T.Rawˣ) :
    (T.principalLine u * L).Generates (fun i => u.val * v i) :=
  ⟨fun i => reg_principalLine_mul.mpr (h.reg i), fun x =>
    let ⟨i, hi⟩ := h.exists_isUnit x
    ⟨i, (Pi.isUnit_iff.mp u.isUnit x).mul hi⟩⟩

end Generates
end
end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.PSpace

open LineBundle

/-- The standard coordinate sections of O(1). To give them as Raw sections,
we need an identification on each stalk; we use an arbitrary standard chart
containing the point. -/
def X (i : ι) : (PSpace ι).Raw :=
  fun x => (PSpace ι).germOs _ x (exists_mem_chart x).choose_spec (ratio _ i)

theorem isUnit_X (i : ι) (x : PSpace ι) :
    IsUnit (X i x) ↔ x ∈ chart i :=
  isUnit_germ_ratio ..

theorem X_mul_ratio (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    X i x * (PSpace ι).germOs _ x hi (ratio i j) = X j x :=
  germ_ratio_mul ..

theorem unitize_X {i : ι} {x : PSpace ι} (hi : x ∈ chart i) :
    (unitize (X i)).val x = X i x :=
  unitize_apply ((isUnit_X i x).mpr hi)

theorem regAt_ratio_X (i j : ι) (x : PSpace ι) (hi : x ∈ chart i) :
    (PSpace ι).RegAt x (↑(unitize (X i))⁻¹ * X j) := by
  refine ⟨_, hi, ratio i j, fun y hy => ?_⟩
  rw [Pi.mul_apply, ← X_mul_ratio i j y hy, ← mul_assoc]
  have h : ((unitize (X i))⁻¹).val y * X i y = 1 := by
    simpa only [Pi.mul_apply, Pi.one_apply, unitize_X hy] using
      congrFun (unitize (X i)).inv_mul y
  rw [h, one_mul]

def Xatlas (ι : Type) : LineBundle.Atlas (PSpace ι).𝒪 where
  Frame x u := ∃ i, x ∈ chart i ∧ u = unitize (X i)
  eventually := by
    rintro _ _ ⟨i, hi, rfl⟩
    filter_upwards [(chart i).isOpen.mem_nhds hi] with _ hy using ⟨i, hy, rfl⟩
  cover x :=
    let ⟨i, hi⟩ := exists_mem_chart x
    ⟨_, i, hi, rfl⟩
  compat := by
    rintro x _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    apply Scheme.RegAt.to𝒪
    apply (regAt_ratio_X i j x hi).congr
    filter_upwards [(chart j).isOpen.mem_nhds hj] with y hy
    rw [Pi.mul_apply, Pi.mul_apply, unitize_X hy]

/-- The tautological quotient line bundle. -/
def O1 (ι : Type) : (PSpace ι).Line := (Xatlas ι).line

theorem reg_X (i : ι) : (O1 ι).Reg (X i) := by
  intro x
  obtain ⟨j, hj⟩ := exists_mem_chart x
  have h : (O1 ι).RegAt x (↑(unitize (X j)) : (PSpace ι).Raw) :=
    (Xatlas ι).regAt_line ⟨j, hj, rfl⟩
  exact h.frame_iff'.mpr (regAt_ratio_X j i x hj)

@[simp]
theorem unitOpen_X (i : ι) : (PSpace ι).unitOpen (X i) = chart i := by
  refine SetLike.ext fun x => ?_
  rw [(reg_X i).mem_unitOpen, isUnit_X]

theorem generates_X (ι : Type) : (O1 ι).Generates X where
  reg := reg_X
  exists_isUnit x := by
    simp only [isUnit_X]
    exact exists_mem_chart x

theorem generates_pull_X (f : T ⟶ PSpace ι) :
    (f.lineMap (O1 ι)).Generates (fun i => f.rawMap (X i)) :=
  (generates_X ι).pull f

/-- Homogeneous coordinates for a morphism. -/
@[expose]
def HasCoords (f : T ⟶ PSpace ι) (s : ι → T.Raw) : Prop :=
  ∃ u : T.Rawˣ, ∀ i, u.val * f.rawMap (X i) = s i

theorem hasCoords_pull_X (f : T ⟶ PSpace ι) :
    HasCoords f (fun i => f.rawMap (X i)) :=
  ⟨1, fun i => by rw [Units.val_one, one_mul]⟩

variable {f g : T ⟶ PSpace ι}

namespace HasCoords

/-- The scalar in the definition of `HasCoords`, unique. -/
def unit (h : HasCoords f s) : T.Rawˣ := h.choose

theorem unit_mul (h : HasCoords f s) (i : ι) :
    h.unit.val * f.rawMap (X i) = s i :=
  h.choose_spec i

/-- The line bundle of the sections. -/
@[expose]
def line (h : HasCoords f s) : T.Line :=
  T.principalLine h.unit * f.lineMap (O1 ι)

theorem generates (h : HasCoords f s) : h.line.Generates s := by
  have := (generates_pull_X f).scale h.unit
  simp_rw [unit_mul] at this
  exact this

theorem exists_isUnit (h : HasCoords f s) (x : T) : ∃ i, IsUnit (s i x) :=
  h.generates.exists_isUnit x

theorem preimage_chart (h : HasCoords f s) (i : ι) :
    f ⁻¹ᵁ chart i = T.unitOpen (s i) := by
  rw [← unitOpen_X, (reg_X i).preimage_unitOpen, ← h.unit_mul, T.unitOpen_mul,
    T.unitOpen_coe_unit, top_inf_eq]

theorem mul_germ_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * f.mapOs x ((PSpace ι).germOs _ _ hx (ratio i j)) = s j x := by
  rw [← h.unit_mul i, ← h.unit_mul j, Pi.mul_apply, Pi.mul_apply, f.rawMap_apply,
    f.rawMap_apply, mul_assoc, ← map_mul, X_mul_ratio]

theorem mul_app_ratio (h : HasCoords f s) (i j : ι) (x : T) (hx : f x ∈ chart i) :
    s i x * T.germOs _ x hx (f.app _ (ratio i j)) = s j x := by
  rw [← f.mapOs_germOs]
  exact h.mul_germ_ratio ..

theorem mul_appLE_ratio (h : HasCoords f s) (i j : ι) {U : T.Opens}
    (hU : U ≤ f ⁻¹ᵁ chart i) (x : T) (hx : x ∈ U) :
    s i x * T.germOs U x hx (f.appLE _ _ hU (ratio i j)) = s j x := by
  exact (congrArg (s i x * ·) (T.germOs_res (homOfLE hU) x hx _)).trans
    (h.mul_app_ratio i j x _)

theorem comp (h : HasCoords f s) (p : T' ⟶ T) :
    HasCoords (p ≫ f) (fun i => p.rawMap (s i)) :=
  ⟨Units.map p.rawMap.toMonoidHom h.unit, fun i => by
    dsimp only
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, ← h.unit_mul i, map_mul]; rfl⟩

theorem scale (h : HasCoords f s) (u : T.Rawˣ) :
    HasCoords f (fun i => u.val * s i) :=
  ⟨u * h.unit, fun i => by rw [Units.val_mul, mul_assoc, h.unit_mul]⟩

theorem scale_of (h : HasCoords f s) (u : T.Rawˣ)
    (hu : ∀ i, u.val * s i = t i) : HasCoords f t := by
  rw [← funext hu]
  exact h.scale u

theorem exists_scale (hs : HasCoords f s) (ht : HasCoords f t) :
    ∃ u : T.Rawˣ, ∀ i, u.val * s i = t i :=
  ⟨ht.unit * hs.unit⁻¹, fun i => by
    rw [Units.val_mul, mul_assoc, ← hs.unit_mul i, Units.inv_mul_cancel_left, ht.unit_mul]⟩

theorem cross (hs : HasCoords f s) (ht : HasCoords f t) (i j : ι) :
    s i * t j = s j * t i := by
  obtain ⟨_, hu⟩ := hs.exists_scale ht
  rw [← hu, ← hu]
  ac_rfl

theorem of_cross (hs : HasCoords f s) (ht : ∀ x : T, ∃ i, IsUnit (t i x))
    (h : ∀ i j, s i * t j = s j * t i) : HasCoords f t := by
  have (x : T) : ∃ a, ∀ i, a * s i x = t i x := by
    obtain ⟨j, hj⟩ := hs.exists_isUnit x
    obtain ⟨a, ha⟩ := MulAction.surjective hj.unit (t j x)
    change s j x * a = _ at ha
    refine ⟨a, fun i => hj.mul_right_inj.mp ?_⟩
    rw [← mul_assoc, ha, mul_comm]
    exact congrFun (h i j) x
  choose a ha using this
  have hu : IsUnit a := Pi.isUnit_iff.mpr fun x => by
    obtain ⟨i, hi⟩ := ht x
    rw [← ha] at hi
    exact isUnit_of_mul_isUnit_left hi
  exact hs.scale_of hu.unit (fun i => funext fun x => ha x i)

theorem unique_unit (hf : HasCoords f s) (hg : HasCoords g s) (i : ι)
    (hi : IsUnit (s i)) : f = g := by
  have hf' : ⊤ ≤ f ⁻¹ᵁ chart i := by
    rw [hf.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  have hg' : ⊤ ≤ g ⁻¹ᵁ chart i := by
    rw [hg.preimage_chart, Scheme.unitOpen_eq_top.mpr hi]
  apply hom_ext_chart i hf' hg'
  intro j _
  apply T.germOs_ext
  intro x hx
  exact (Pi.isUnit_iff.mp hi x).mul_right_inj.mp
    ((hf.mul_appLE_ratio i j hf' x hx).trans (hg.mul_appLE_ratio i j hg' x hx).symm)

theorem unitOpen_isUnit (v : T.Raw) :
    IsUnit ((T.unitOpen v).ι.rawMap v) :=
  Pi.isUnit_iff.mpr fun x =>
    (Scheme.isUnit_of_mem_unitOpen x.property).map ((T.unitOpen v).ι.mapOs x)

theorem unique (hf : HasCoords f s) (hg : HasCoords g s) : f = g := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨i, hi⟩ := hf.generates.exists_mem_unitOpen x
  exact ⟨_, hi, (hf.comp _).unique_unit (hg.comp _) i (unitOpen_isUnit _)⟩

theorem of_local (h : ∀ x : T, ∃ (Z : Scheme.{0}) (p : Z ⟶ T),
      IsOpenImmersion p ∧ x ∈ Set.range p ∧
      HasCoords (p ≫ f) (fun i => p.rawMap (s i))) :
    HasCoords f s := by
  apply (hasCoords_pull_X f).of_cross
  · intro x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    obtain ⟨i, hi⟩ := hp.exists_isUnit y
    exact ⟨i, (p.isUnit_rawMap ..).mp hi⟩
  · intro i j
    funext x
    obtain ⟨_, p, _, ⟨y, rfl⟩, hp⟩ := h x
    apply (p.bijective_mapOs y).injective
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul]
    exact congrFun (((hasCoords_pull_X f).comp p).cross hp i j) y

theorem of_mul_appLE_ratio (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ chart i) (h : IsUnit (s i))
    (e : ∀ j, j ≠ i → ∀ x, s i x * T.germOs ⊤ x trivial (f.appLE _ _ hi (ratio i j)) = s j x) :
    HasCoords f s := by
  have hf := hasCoords_pull_X f
  have hu : IsUnit (f.rawMap (X i)) := Scheme.unitOpen_eq_top.mp (by
    rw [← hf.preimage_chart i]; exact top_le_iff.mp hi)
  let u := h.unit * hu.unit⁻¹
  have hui : u.val * f.rawMap (X i) = s i := by
    change (_ * _) * hu.unit.val = _
    rw [mul_assoc, Units.inv_mul, mul_one]
    rfl
  refine ⟨u, fun j => ?_⟩
  by_cases hj : j = i
  · rwa [hj]
  funext x
  rw [Pi.mul_apply, ← hf.mul_appLE_ratio i j hi x trivial, ← mul_assoc,
    ← Pi.mul_apply, hui, e j hj x]

end HasCoords

theorem exists_hom_unit (hs : ∀ i, L.Reg (s i)) (i : ι) (hi : IsUnit (s i)) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  have h : L.Reg (↑hi.unit : T.Raw) := by simpa using hs i
  have h' (j : ι) : T.RegOn (⊤ : T.Opens) (↑(hi.unit⁻¹) * s j) :=
    (h.regOn _).frame_iff'.mp ((hs j).regOn _)
  obtain ⟨f, hf, e⟩ := exists_hom_chart i (fun j => (h' j).sectionOf)
  refine ⟨f, HasCoords.of_mul_appLE_ratio i hf hi (fun j hj x => ?_)⟩
  erw [e ⟨j, hj⟩, Scheme.RegOn.germOs_sectionOf]
  exact congrFun (Units.mul_inv_cancel_left hi.unit (s j)) x

open Limits in
theorem exists_hom_of_cover (𝒰 : T.OpenCover)
    (h : ∀ i, ∃ f : 𝒰.X i ⟶ PSpace ι, HasCoords f (fun j => (𝒰.f i).rawMap (s j))) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  choose f hf using h
  have e (a b) : pullback.fst (𝒰.f a) (𝒰.f b) ≫ f a =
      pullback.snd (𝒰.f a) (𝒰.f b) ≫ f b := by
    have h₁ := (hf a).comp (pullback.fst (𝒰.f a) (𝒰.f b))
    have h₂ := (hf b).comp (pullback.snd (𝒰.f a) (𝒰.f b))
    simp only [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, pullback.condition] at h₁ h₂
    exact h₁.unique h₂
  refine ⟨𝒰.glueMorphisms f e, HasCoords.of_local fun x =>
    ⟨_, _, inferInstance, 𝒰.covers x, ?_⟩⟩
  rw [𝒰.ι_glueMorphisms]
  exact hf _

theorem exists_hom (h : L.Generates s) :
    ∃ f : T ⟶ PSpace ι, HasCoords f s := by
  let 𝒰 := T.openCoverOfIsOpenCover _ h.iSup_unitOpen
  exact exists_hom_of_cover 𝒰 fun i =>
    exists_hom_unit (h.pull (𝒰.f i)).reg i (HasCoords.unitOpen_isUnit _)

end AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.LineBundle.Generates

variable (h : L.Generates s)
include h

/-- The morphism associated to a family of generating sections. -/
def hom : T ⟶ PSpace ι := (PSpace.exists_hom h).choose

theorem hasCoords : PSpace.HasCoords h.hom s :=
  (PSpace.exists_hom h).choose_spec

@[simp] theorem pull_hom (p : T' ⟶ T) :
    (h.pull p).hom = p ≫ h.hom :=
  (h.pull p).hasCoords.unique (h.hasCoords.comp p)

@[simp] theorem scale_hom (u : T.Rawˣ) :
    (h.scale u).hom = h.hom :=
  (h.scale u).hasCoords.unique (h.hasCoords.scale u)

end OAI.NumberTheory.Transcendence.LineBundle.Generates

namespace AlgebraicGeometry.PSpace

@[simp] theorem generates_pull_X_hom (f : T ⟶ PSpace ι) :
    (generates_pull_X f).hom = f :=
  (generates_pull_X f).hasCoords.unique (hasCoords_pull_X f)

/-! ### Relative projective space -/

open Limits
variable (S : Scheme.{0})

/-- Relative coordinate sections. -/
abbrev relX (i : ι) : (S ⨯ PSpace ι).Raw :=
  (prod.snd : S ⨯ PSpace ι ⟶ _).rawMap (X i)

theorem hasCoords_relX : HasCoords prod.snd (relX S (ι := ι)) :=
  hasCoords_pull_X _

@[simp] theorem unitOpen_relX (i : ι) :
    (S ⨯ PSpace ι).unitOpen (relX S i) = relChart S i :=
  ((hasCoords_relX S).preimage_chart i).symm

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Segre
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Segre embedding

Prove it is mono from homogeneous coordinates. For finite index types
we conclude it is a closed immersion by properness.
-/

section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

/-- The Segre embedding. -/
def segre (ι κ : Type) : PSpace ι ⨯ PSpace κ ⟶ PSpace (ι × κ) :=
  ((generates_pull_X prod.fst).mul (generates_pull_X prod.snd)).hom

variable {ι κ : Type} {T : Scheme.{0}}

local notation "p" => (prod.fst : PSpace ι ⨯ PSpace κ ⟶ _)
local notation "q" => (prod.snd : PSpace ι ⨯ PSpace κ ⟶ _)

variable (ι κ)

theorem hasCoords_segre :
    HasCoords (segre ι κ)
      (fun ij => (p).rawMap (X ij.1) * (q).rawMap (X ij.2)) :=
  LineBundle.Generates.hasCoords _

variable {ι κ}

@[simp] theorem segre_preimage_chart (ij : ι × κ) :
    segre ι κ ⁻¹ᵁ chart ij = (p ⁻¹ᵁ chart ij.1) ⊓ (q ⁻¹ᵁ chart ij.2) := by
  rw [(hasCoords_segre ι κ).preimage_chart, Scheme.unitOpen_mul,
    (hasCoords_pull_X p).preimage_chart, (hasCoords_pull_X q).preimage_chart]

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_PBC_Chow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A Chow lemma

An elementary Chow lemma for proper schemes (irreducible, or lifting one point)
with projectivity using only products of projective lines. Used for reductions to
two types of maps in comparison questions.
-/

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory Limits

variable {S X Y D T : Scheme.{0}}

/-- Compositions of closed immersions and projective line projections. -/
inductive BoxProjective : {X Y : Scheme.{0}} → (X ⟶ Y) → Prop
  | closed {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] : BoxProjective f
  | line (X : Scheme.{0}) : BoxProjective (ProjectiveLine.π X)
  | comp {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} :
      BoxProjective f → BoxProjective g → BoxProjective (f ≫ g)

namespace BoxProjective

local notation "L" => PSpace (Fin 2)

/-- Combine any finite tuple of maps to P¹ into one box. -/
lemma box {J : Type} [Finite J] (v : J → (D ⟶ L)) :
    ∃ (B : Scheme.{0}) (m : D ⟶ B) (p : J → (B ⟶ L)), (∀ i, m ≫ p i = v i) ∧
      ∀ X : Scheme.{0}, BoxProjective (prod.fst : X ⨯ B ⟶ _) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (e i)
    exact ⟨B, m, fun i => p (e.symm i), fun i => (hp _).trans (congrArg v (e.apply_symm_apply i)), h⟩
  | h_empty =>
    refine ⟨_, terminal.from _, PEmpty.elim, fun i => i.elim, fun X => .closed (Limits.prod.rightUnitor X).hom⟩
  | h_option ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (.some i)
    refine ⟨_, prod.lift m (v none), fun i => i.elim prod.snd (fun j => prod.fst ≫ p j), ?_, ?_⟩
    · rintro (_|j)
      · exact prod.lift_snd ..
      · exact (prod.lift_fst_assoc ..).trans (hp j)
    · intro X
      simpa only [ProjectiveLine.π, prod.associator_inv, prod.lift_fst_assoc,
        prod.lift_fst] using
        (closed (Limits.prod.associator X B L).inv).comp ((line _).comp (h X))

section Chart

variable {J : Type}

open ProjectiveLine

def mark (S : Scheme.{0}) (j : J) : 𝔸(J; S) ⟶ ProjectiveLine S :=
  ProjectiveLine.mk 0 (𝔸(J; S) ↘ S) (AffineSpace.coord S j)

lemma mark_lands (S : Scheme.{0}) (j : J) : Lands (mark S j) 0 :=
  lands_mk ..

lemma mark_ext {f g : X ⟶ 𝔸(J; S)}
    (hb : f ≫ 𝔸(J; S) ↘ S = g ≫ 𝔸(J; S) ↘ S)
    (h : ∀ j, f ≫ mark S j = g ≫ mark S j) : f = g := by
  refine AffineSpace.hom_ext hb fun j => ?_
  specialize h j
  rw [mark, comp_mk, comp_mk, mk_inj] at h
  exact h.2

lemma denseFactor (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (g : X ⟶ Y) [Flat g] [Mono g] (l : D ⟶ X) (h : l ≫ g = d) :
    IsSchemeTheoreticallyDominant l :=
  .of_isPullback (pX := 𝟙 D) (f := d) (g := g)
    (.of_horiz_isIso_mono ⟨by rw [h, Category.id_comp]⟩)

end Chart

open ProjectiveLine

end BoxProjective

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_SFT
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
attribute [-simp] _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_pt _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.eval_raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separated schemes of finite type over S

A category wrapper over `S : Scheme`, with lightweight projections.
-/
section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X S T Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

/-- Separated and of finite type. -/
@[mk_iff] class IsSFT (f : X ⟶ S) : Prop extends
  IsSeparated f, QuasiCompact f, LocallyOfFiniteType f

lemma isSFT_eq : @IsSFT =
    (@IsSeparated ⊓ (@QuasiCompact ⊓ @LocallyOfFiniteType) :
      MorphismProperty Scheme) := by
  ext X Y f
  exact isSFT_iff f

set_option backward.isDefEq.respectTransparency.types false in
instance : MorphismProperty.IsMultiplicative @IsSFT := by
  rw [isSFT_eq]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : MorphismProperty.IsStableUnderBaseChange @IsSFT := by
  rw [isSFT_eq]
  infer_instance

instance instIsSFTIdScheme : IsSFT (𝟙 S) where

set_option backward.isDefEq.respectTransparency.types false in
instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsSFT f] [IsSFT g] : IsSFT (f ≫ g) :=
  MorphismProperty.comp_mem _ f g inferInstance inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT g] : IsSFT (pullback.fst f g) :=
  MorphismProperty.pullback_fst (P := @IsSFT) f g inferInstance


/-- Point over a base point. -/
abbrev Scheme.Hom.fiberPt (π : X ⟶ S) (s : S.pt R) :=
  {x : X.pt R // π.pt x = s}

/-- Separated schemes of finite type over S. -/
structure SFT (S : Scheme.{u}) where
  X : Scheme.{u}
  π : X ⟶ S
  [sft : IsSFT π]

abbrev SchFT (R : Type u) [CommRing R] := SFT (Sp R)

namespace SFT

attribute [instance] sft

/-- Point of an SFT scheme over a base point. -/
abbrev pt (A : SFT S) (s : S.pt R) := A.π.fiberPt s

structure Hom (A B : SFT S) where
  hom : A.X ⟶ B.X
  «over» : hom ≫ B.π = A.π

variable {A B C : SFT S}

lemma Hom.ext' (f g : Hom A B) (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance instCategory : Category (SFT S) where
  Hom := Hom
  id A := ⟨𝟙 A.X, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc,g.over,f.over]⟩
  id_comp f := Hom.ext' _ _ (Category.id_comp _)
  comp_id f := Hom.ext' _ _ (Category.comp_id _)
  assoc f g h := Hom.ext' _ _ (Category.assoc _ _ _)

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext' f g h

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 A.X := rfl
@[simp] lemma comp_hom (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

attribute [reassoc (attr := simp)] Hom.over

variable {s : S.pt R}

@[simp] lemma Hom.pt_over (f : A ⟶ B) (x : A.X.pt R) :
    B.π.pt (f.hom.pt x) = A.π.pt x := by
  rw [← Scheme.pt.pt_comp, f.over]

def Hom.pt (f : A ⟶ B) (x : A.pt s) : B.pt s :=
  ⟨f.hom.pt x.val, by rw [f.pt_over]; exact x.property⟩

@[simp] lemma pt_id (x : A.pt s) : (𝟙 A : A ⟶ A).pt x = x :=
  Subtype.ext (Scheme.pt.pt_id _)

@[simp] lemma pt_comp (f : A ⟶ B) (g : B ⟶ C) (x : A.pt s) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Subtype.ext (Scheme.pt.pt_comp _ _ _)

@[simps] def forget (S : Scheme.{u}) : SFT S ⥤ Scheme where
  obj := SFT.X
  map := Hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance instIsIsoSchemeHom (f : A ⟶ B) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget S).map f))

@[simp] lemma inv_hom (f : A ⟶ B) [IsIso f] : (inv f).hom = inv f.hom :=
  (forget S).map_inv f

@[simps] def isoMk (e : A.X ≅ B.X) (he : e.hom ≫ B.π = A.π) : A ≅ B where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, e.inv_hom_id_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id


@[reassoc (attr := simp)] lemma hom_inv_hom (e : A ≅ B) :
    e.hom.hom ≫ e.inv.hom = 𝟙 _ := by rw [← comp_hom, e.hom_inv_id, id_hom]

@[reassoc (attr := simp)] lemma inv_hom_hom (e : A ≅ B) :
    e.inv.hom ≫ e.hom.hom = 𝟙 _ := by rw [← comp_hom, e.inv_hom_id, id_hom]

@[simp] lemma hom_inv_pt (e : A ≅ B) (x : A.pt s) :
    e.inv.pt (e.hom.pt x) = x := by rw [← pt_comp, e.hom_inv_id, pt_id]

@[simp] lemma inv_hom_pt (e : A ≅ B) (x : B.pt s) :
    e.hom.pt (e.inv.pt x) = x := by rw [← pt_comp, e.inv_hom_id, pt_id]

end SFT

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Cart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product and base change for SFT schemes

Main objects and elementary API:

* `base S`: terminal; `prod A B`: product with `fst`, `snd`
* `Cart u A B`: cartesian arrow with respect to a morphism of bases `u`
* `baseChange` with chosen cartesian arrow `cart`
* `post`: change of base by postcomposing

We provide projected-product and cartesian-square calculations separately
from their pointwise counterparts (in further modules). In particular,
calculations without points may be done mainly with `simp` and the various
`ext` lemmas here.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SFT

universe u
variable {S T U V : Scheme.{u}} {A B C D E : SFT S}

/-! ## Terminal -/

abbrev base (S : Scheme.{u}) : SFT S := ⟨S, 𝟙 S⟩

def toBase (A : SFT S) : A ⟶ base S := ⟨A.π, Category.comp_id _⟩
@[simp] lemma toBase_hom : A.toBase.hom = A.π := rfl

/-! ## Product -/

def prod (A B : SFT S) : SFT S :=
  ⟨pullback A.π B.π, pullback.fst _ _ ≫ A.π⟩

def fst (A B : SFT S) : A.prod B ⟶ A :=
  ⟨pullback.fst _ _, rfl⟩

def snd (A B : SFT S) : A.prod B ⟶ B :=
  ⟨pullback.snd _ _, pullback.condition.symm⟩

theorem prod_pb (A B : SFT S) : IsPullback (fst A B).hom (snd A B).hom A.π B.π :=
  IsPullback.of_hasPullback A.π B.π

theorem prod_ext {f g : A ⟶ B.prod C} (h₁ : f ≫ fst _ _ = g ≫ fst _ _)
    (h₂ : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
  Hom.ext <| (prod_pb B C).hom_ext (congrArg Hom.hom h₁) (congrArg Hom.hom h₂)

def pair (f : A ⟶ B) (g : A ⟶ C) : A ⟶ B.prod C where
  hom := (prod_pb B C).lift f.hom g.hom (by rw [f.over, g.over])
  «over» := by rw [← (fst B C).over, (prod_pb B C).lift_fst_assoc, f.over]

@[reassoc (attr := simp)] theorem pair_fst (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ fst _ _ = f :=
  Hom.ext <| (prod_pb B C).lift_fst _ _ _

@[reassoc (attr := simp)] theorem pair_snd (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ snd _ _ = g :=
  Hom.ext <| (prod_pb B C).lift_snd _ _ _

@[simp] theorem pair_fst_snd (A B : SFT S) : pair (fst A B) (snd A B) = 𝟙 _ := by
  apply prod_ext <;> simp

def prodMap (f : A ⟶ B) (g : C ⟶ D) : A.prod C ⟶ B.prod D :=
  pair (fst _ _ ≫ f) (snd _ _ ≫ g)

@[reassoc (attr := simp)] theorem prodMap_fst (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ fst _ _ = fst _ _ ≫ f := pair_fst _ _

@[reassoc (attr := simp)] theorem prodMap_snd (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ snd _ _ = snd _ _ ≫ g := pair_snd _ _

@[simp] theorem prodMap_id (A B : SFT S) : prodMap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply prod_ext <;> simp

theorem prodMap_comp {F : SFT S} (f : A ⟶ B) (f' : B ⟶ C)
    (g : D ⟶ E) (g' : E ⟶ F) :
    prodMap (f ≫ f') (g ≫ g') = prodMap f g ≫ prodMap f' g' := by
  apply prod_ext <;> simp

def prodFunctor (S : Scheme.{u}) : SFT S × SFT S ⥤ SFT S where
  obj A := A.1.prod A.2
  map f := prodMap f.1 f.2
  map_id _ := prodMap_id _ _
  map_comp _ _ := prodMap_comp _ _ _ _

@[simp] lemma prodFunctor_obj (A : SFT S × SFT S) :
    (prodFunctor S).obj A = A.1.prod A.2 := rfl

@[simp] lemma prodFunctor_map {A B : SFT S × SFT S} (f : A ⟶ B) :
    (prodFunctor S).map f = prodMap f.1 f.2 := rfl

@[simps hom inv] def prodIso (e : A ≅ B) (d : C ≅ D) : A.prod C ≅ B.prod D where
  hom := prodMap e.hom d.hom
  inv := prodMap e.inv d.inv
  hom_inv_id := by rw [← prodMap_comp, e.hom_inv_id, d.hom_inv_id, prodMap_id]
  inv_hom_id := by rw [← prodMap_comp, e.inv_hom_id, d.inv_hom_id, prodMap_id]

/-! ## Cartesian arrows -/

@[ext] structure Cart (u : S ⟶ T) (A : SFT S) (B : SFT T) where
  hom : A.X ⟶ B.X
  pb : IsPullback hom A.π B.π u

variable {A' B' C' : SFT T} {u : S ⟶ T}

namespace Cart

@[reassoc (attr := simp)] lemma «over» (a : Cart u A A') :
    a.hom ≫ A'.π = A.π ≫ u := a.pb.w

variable {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'}
  {f : A ⟶ B} {g : A' ⟶ B'}

variable {v : T ⟶ U} {A'' B'' : SFT U}

def id (A : SFT S) : Cart (𝟙 S) A A := ⟨𝟙 _, .id_horiz _⟩

@[simp] lemma id_hom : (id A).hom = 𝟙 _ := rfl

def comp (a : Cart u A A') (a' : Cart v A' A'') : Cart (u ≫ v) A A'' :=
  ⟨a.hom ≫ a'.hom, a.pb.paste_horiz a'.pb⟩

@[simp] lemma comp_hom (a : Cart u A A') (a' : Cart v A' A'') :
    (a.comp a').hom = a.hom ≫ a'.hom := rfl

def cast (a : Cart u A A') {u' : S ⟶ T} (e : u = u') : Cart u' A A' :=
  ⟨a.hom, e ▸ a.pb⟩

@[simp] lemma cast_hom (a : Cart u A A') {u' : S ⟶ T} (e : u = u') :
    (a.cast e).hom = a.hom := rfl

end Cart

/-! ## Base change -/

/-! ## Postcomposition -/

abbrev post (A : SFT S) (u : S ⟶ T) [IsSFT u] : SFT T :=
  ⟨A.X, A.π ≫ u⟩

def Hom.post (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] : A.post u ⟶ B.post u :=
  ⟨f.hom, f.over_assoc u⟩

@[simp] lemma post_X (u : S ⟶ T) [IsSFT u] : (A.post u).X = A.X := rfl
@[simp] lemma post_π (u : S ⟶ T) [IsSFT u] : (A.post u).π = A.π ≫ u := rfl
@[simp] lemma post_hom (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] :
    (f.post u).hom = f.hom := rfl

@[simp] lemma post_id (u : S ⟶ T) [IsSFT u] : Hom.post (𝟙 A) u = 𝟙 _ := rfl
@[simp] lemma post_comp (f : A ⟶ B) (g : B ⟶ C) (u : S ⟶ T) [IsSFT u] :
    (f ≫ g).post u = f.post u ≫ g.post u := rfl

@[simps obj map] def postFunctor (u : S ⟶ T) [IsSFT u] : SFT S ⥤ SFT T where
  obj A := A.post u
  map f := f.post u
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Products and base change -/

namespace Cart

def base (u : S ⟶ T) : Cart u (SFT.base S) (SFT.base T) :=
  ⟨u, .id_vert u⟩

@[simp] lemma base_hom : (base u).hom = u := rfl

end Cart

@[reassoc (attr := simp)] lemma pair_fst_hom (f : A ⟶ B) (g : A ⟶ C) :
    (pair f g).hom ≫ (fst _ _).hom = f.hom := by rw [← comp_hom, pair_fst]

@[reassoc (attr := simp)] lemma pair_snd_hom (f : A ⟶ B) (g : A ⟶ C) :
    (pair f g).hom ≫ (snd _ _).hom = g.hom := by rw [← comp_hom, pair_snd]

@[reassoc (attr := simp)] lemma prodMap_fst_hom (f : A ⟶ B) (g : C ⟶ D) :
    (prodMap f g).hom ≫ (fst _ _).hom = (fst _ _).hom ≫ f.hom := by
  rw [← comp_hom, prodMap_fst, comp_hom]

@[reassoc (attr := simp)] lemma prodMap_snd_hom (f : A ⟶ B) (g : C ⟶ D) :
    (prodMap f g).hom ≫ (snd _ _).hom = (snd _ _).hom ≫ g.hom := by
  rw [← comp_hom, prodMap_snd, comp_hom]

/-! ## Coherence isomorphisms -/

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Yoneda
attribute [-simp] _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Working via points

Yoneda for affine tests (`Scheme.Hom.ofPt`) and accompanying API, including
pullbacks and detection of mono/iso, and relative versions (`SFT.Hom.ofPt`).
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry

namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X Y Z W : SFT S}
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable {s : S.pt A}

/-- Map on relative points along a ring map. -/
def pt.map (x : X.pt s) (f : A →+* B) : X.pt (s.map f) :=
  ⟨x.val.map f, by rw [Scheme.pt.pt_map, x.property]⟩

@[simp] lemma pt.map_val (x : X.pt s) (f : A →+* B) :
    (x.map f).val = x.val.map f := rfl

/-- Transport to specified equal fiber. -/
def pt.cast (x : X.pt s) {t : S.pt A} (e : s = t) : X.pt t := ⟨x.val, x.property.trans e⟩

@[simp] lemma pt.cast_val (x : X.pt s) {t : S.pt A} (e : s = t) : (x.cast e).val = x.val := rfl

@[simp] lemma Hom.pt_map (f : X ⟶ Y) (x : X.pt s) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Subtype.ext (Scheme.pt.pt_map ..)

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_ProjectiveLine_Gm
attribute [-simp] _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine line and Gm

`A1 R` and `Gm R` are `SchFT R`, built as spectra of polynomials and
Laurent polynomials respectively. We provide their universal properties
and base change in terms of the coordinate global section `coord`,
a unit in the case of `Gm`.

Main APIs:
* `lift`, `hom_ext` for morphisms of schemes into A¹ or Gm
* `ofCoord`, `sft_ext` for SchFT morphisms
* `cart` for the base-change cartesian arrow
* `ptEquiv` for points over a base point
* `sectionOf` for sections

In some simp lemmas we annotate `no_index X.X` so key matching is robust
with respect to projection reduction by simp.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable {A B : Type u} [CommRing A] [CommRing B]
variable {Y : Scheme.{u}} {X : SchFT R}

lemma A1.smooth_sp (R : Type u) [CommRing R] :
    Smooth (Sp.map (Polynomial.C (R := R))) := by
  rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
  apply (RingHom.smooth_algebraMap (R := R) (S := Polynomial R)).mpr
  exact {}

/-- Affine line. -/
@[implicit_reducible]
def A1 (R : Type u) [CommRing R] : SchFT R where
  X := Sp (Polynomial R)
  π := Sp.map Polynomial.C
  sft := by
    have := A1.smooth_sp R
    exact {}

namespace A1

instance instIsAffineX : IsAffine (A1 R).X :=
  inferInstanceAs (IsAffine (Sp (Polynomial R)))

instance instSmoothπ : Smooth (A1 R).π := smooth_sp R

lemma π_eq : (A1 R).π = Sp.map Polynomial.C := rfl

def coord (R : Type u) [CommRing R] : Γ((A1 R).X, ⊤) :=
  Sp.global Polynomial.X

lemma hom_ext {f g : Y ⟶ (A1 R).X}
    (h₁ : f ≫ (A1 R).π = g ≫ (A1 R).π)
    (h₂ : f.appTop (coord R) = g.appTop (coord R)) :
    f = g := by
  apply (Sp.adj (R := Polynomial R)).injective
  refine Polynomial.ringHom_ext (fun r => ?_) h₂
  rw [← Sp.adj_comp_map, ← Sp.adj_comp_map, ← π_eq, h₁]

def lift (π : Y ⟶ Sp R) (a : Γ(Y, ⊤)) : Y ⟶ (A1 R).X :=
  Sp.adj.symm (Polynomial.eval₂RingHom (Sp.adj π) a)

@[reassoc (attr := simp)] lemma lift_π (π : Y ⟶ Sp R) (a : Γ(Y, ⊤)) :
    lift π a ≫ (A1 R).π = π := by
  apply Sp.adj.injective
  ext r
  rw [π_eq, lift, Sp.adj_comp_map, Equiv.apply_symm_apply]
  exact Polynomial.eval₂_C _ _

@[simp] lemma lift_coord (π : Y ⟶ Sp R) (a : Γ(Y, ⊤)) :
    (lift π a).appTop (coord R) = a := by
  rw [lift, coord, Sp.adj_symm_appTop]
  exact Polynomial.eval₂_X _ _

end A1

open LaurentPolynomial

namespace Gm

def openEmbedding (R : Type u) [CommRing R] :
    Sp (LaurentPolynomial R) ⟶ (A1 R).X :=
  Sp.map Polynomial.toLaurent

instance instIsOpenImmersionOpenEmbedding : IsOpenImmersion (openEmbedding R) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial R)
    (Polynomial.X (R := R))

lemma openEmbedding_π :
    openEmbedding R ≫ (A1 R).π = Sp.map C := by
  rw [openEmbedding, A1.π_eq, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext Polynomial.toLaurent_C)

lemma smooth_sp (R : Type u) [CommRing R] :
    Smooth (Sp.map (C (R := R))) := by
  rw [← openEmbedding_π]
  infer_instance

end Gm

/-- Multiplicative group (as a scheme). -/
@[implicit_reducible]
def Gm (R : Type u) [CommRing R] : SchFT R where
  X := Sp (LaurentPolynomial R)
  π := Sp.map C
  sft := by
    have := Gm.smooth_sp R
    exact {}

namespace Gm

lemma π_eq : (Gm R).π = Sp.map C := rfl

/-- The open immersion Gm → A¹. -/
def toA1 (R : Type u) [CommRing R] : Gm R ⟶ A1 R :=
  ⟨openEmbedding R, openEmbedding_π⟩

def coord (R : Type u) [CommRing R] : (Γ((Gm R).X, ⊤))ˣ :=
  ((isUnit_T (R := R) 1).map Sp.global).unit

lemma coord_val :
    (coord R : Γ((Gm R).X, ⊤)) = Sp.global (LaurentPolynomial.T 1) := rfl

@[simp] lemma toA1_coord : (toA1 R).hom.appTop (A1.coord R) = ↑(coord R) := by
  change (Sp.map (Polynomial.toLaurent (R := R))).appTop (Sp.global Polynomial.X)
    = Sp.global (LaurentPolynomial.T 1)
  rw [Sp.appTop_map_global, Polynomial.toLaurent_X]

def lift (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) : Y ⟶ (Gm R).X :=
  Sp.adj.symm (LaurentPolynomial.eval₂ (Sp.adj π) a)

@[reassoc (attr := simp)] lemma lift_π (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) :
    lift π a ≫ (Gm R).π = π := by
  apply Sp.adj.injective
  ext r
  rw [π_eq, lift, Sp.adj_comp_map, Equiv.apply_symm_apply, eval₂_C]

@[simp] lemma lift_coord (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) :
    (lift π a).unitMap (coord R) = a := by
  apply Units.ext
  rw [lift, Scheme.Hom.val_unitMap, coord_val, Sp.adj_symm_appTop, eval₂_T,
      zpow_one]

@[simp] lemma lift_coord_val (π : Y ⟶ Sp R) (a : (Γ(Y, ⊤))ˣ) :
    (lift π a).appTop ↑(coord R) = ↑a :=
  congrArg Units.val (lift_coord π a)

end Gm

/-! ### Global units on affine schemes -/

namespace Sp

def globalUnit : Rˣ ≃* (Γ(Sp R, ⊤))ˣ :=
  Units.mapEquiv global.toMulEquiv

@[simp] lemma val_globalUnit (a : Rˣ) :
    ↑(globalUnit a) = global (a : R) := rfl

@[simp] lemma val_globalUnit_symm (u : (Γ(Sp R, ⊤))ˣ) :
    (globalUnit.symm u : R) = global.symm ↑u := rfl

@[simp] lemma unitMap_map_globalUnit (f : R →+* S) (a : Rˣ) :
    (map f).unitMap (globalUnit a) = globalUnit (Units.map f.toMonoidHom a) :=
  Units.ext (appTop_map_global f _)

end Sp

/-! ### Points -/

variable {s t : (Sp R).pt A}

namespace A1

lemma pt_ext {x y : (A1 R).X.pt A}
    (h₁ : (A1 R).π.pt x = (A1 R).π.pt y)
    (h₂ : x.evalΓ (coord R) = y.evalΓ (coord R)) : x = y := by
  apply Scheme.pt.ext
  apply hom_ext (congrArg Scheme.pt.hom h₁)
  rw [← Scheme.pt.global_evalΓ, ← Scheme.pt.global_evalΓ, h₂]

/-- Relative points of `A1` via coordinates. -/
def ptEquiv (s : (Sp R).pt A) : (A1 R).pt s ≃ A where
  toFun x := x.val.evalΓ (coord R)
  invFun a := ⟨⟨lift s.hom (Sp.global a)⟩, Scheme.pt.ext (lift_π _ _)⟩
  right_inv a := by
    change Sp.global.symm ((lift _ _).appTop (coord R)) = a
    simp
  left_inv x := by
    apply Subtype.ext
    refine pt_ext (Eq.trans (Scheme.pt.ext (lift_π _ _)) x.property.symm) ?_
    change Sp.global.symm ((lift _ _).appTop (coord R)) = _
    simp

@[simp] lemma ptEquiv_cast (x : (A1 R).pt s) (e : s = t) :
    ptEquiv t (x.cast e) = ptEquiv s x := rfl

@[simp] lemma ptEquiv_map (x : (A1 R).pt s) (f : A →+* B) :
    ptEquiv (s.map f) (x.map f) = f (ptEquiv s x) :=
  x.val.evalΓ_map _ _

end A1

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Atlas
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a terminal object from charts

Consider a property of test maps `Y → X` that is local on the source,
e.g. making a particular ideal Cartier. We want a terminal object among
tests. Sometimes it's easier to construct terminal objects on an atlas,
i.e., on each of a family of open conditions on tests.

We'll glue using Mathlib's colimit for locally directed systems of opens,
indexed by finite conjunctions of the conditions.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TerminalAtlas
universe u

structure Problem (X : Scheme.{u}) where
  good {Y : Scheme.{u}} : (Y ⟶ X) → Prop
  comp_open {Y Z : Scheme.{u}} (g : Z ⟶ Y) [IsOpenImmersion g] {f : Y ⟶ X} :
    good f → good (g ≫ f)
  of_local {Y : Scheme.{u}} (f : Y ⟶ X) :
    (∀ y : Y, ∃ (Z : Scheme.{u}) (g : Z ⟶ Y) (_ : IsOpenImmersion g),
      y ∈ Set.range g ∧ good (g ≫ f)) → good f

variable {X Y Z W : Scheme.{u}}

/-- A natural open condition on tests. -/
structure Condition (P : Problem X) where
  atPoint {Y : Scheme.{u}} : (Y ⟶ X) → Y → Prop
  isOpen {Y : Scheme.{u}} {f : Y ⟶ X} : P.good f → IsOpen {y | atPoint f y}
  natural {Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ X} :
    P.good f → P.good g → ∀ (i : Z ⟶ Y), i ≫ f = g →
    ∀ z, atPoint f (i z) ↔ atPoint g z

variable {P : Problem X}

/-- Terminal object for tests satisfying the condition at all points. -/
structure Final (C : Condition P) (p : Y ⟶ X) : Prop where
  good : P.good p
  holds (y : Y) : C.atPoint p y
  lift {Z : Scheme.{u}} (f : Z ⟶ X) :
    P.good f → (∀ z, C.atPoint f z) → ∃! g, g ≫ p = f

end OAI.NumberTheory.Transcendence.TerminalAtlas
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal sheaves, stalks and effective Cartier divisors
Definitions complementing Mathlib's `IdealSheafData`.
-/

section
noncomputable section

namespace AlgebraicGeometry.Scheme

open scoped nonZeroDivisors

universe u

namespace IdealSheafData

variable {X : Scheme.{u}}

/-- The stalk of a quasi-coherent ideal. -/
def stalk (I : X.IdealSheafData) (x : X) : Ideal (X.Os x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.germOs U x hx)

/-- Ideal of finite type. -/
def FG (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

/-- Condition that this ideal defines an effective Cartier divisor. -/
structure IsCartier (I : X.IdealSheafData) : Prop where
  fg : I.FG
  exists_stalk (x : X) : ∃ a ∈ (X.Os x)⁰, I.stalk x = Ideal.span {a}

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

namespace IdealSheafData

lemma exists_affine_nhds {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, p y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, h⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp h
  exact ⟨⟨U, hU⟩, hx, fun _ hy ↦ h hy⟩

lemma exists_mem_affine (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨U, hx, -⟩ := exists_affine_nhds (x := x) (eventually_true _)
  exact ⟨U, hx⟩

section affineAux

lemma map_germOs_res {U V : X.Opens} (i : V ⟶ U) (J : Ideal Γ(X, U))
    (x : X) (hx : x ∈ V) :
    (J.map (X.presheaf.map i.op).hom).map (X.germOs V x hx) =
      J.map (X.germOs U x (i.le hx)) := by
  rw [Ideal.map_map, RingHom.ext (f := RingHom.comp _ _) (X.germOs_res i x hx)]

lemma ideal_ext {U : X.Opens} (hU : IsAffineOpen U) {J K : Ideal Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      J.map (X.germOs U x hx) = K.map (X.germOs U x hx)) : J = K :=
  hU.ideal_ext_iff.mpr h

lemma mem_ideal_of_germs {U : X.Opens} (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    {s : Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      X.germOs U x hx s ∈ J.map (X.germOs U x hx)) : s ∈ J :=
  hU.mem_ideal_iff.mpr h

lemma isLocalization_germ {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    letI := (X.germOs U x hx).toAlgebra
    IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.Os x) :=
  hU.isLocalization_stalk ⟨x,hx⟩

end affineAux

section stalk

variable (I J : X.IdealSheafData) {U : X.affineOpens} {x : X}

@[simp]
lemma map_germOs_ideal (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    (I.ideal U).map (X.germOs U x hx) = I.stalk x := by
  unfold stalk
  refine le_antisymm (le_iSup₂_of_le U hx le_rfl)
    (iSup₂_le fun V hx' ↦ ?_)
  obtain ⟨W, hx'', h⟩ := exists_affine_nhds
    ((U.1.isOpen.eventually_mem hx).and (V.1.isOpen.eventually_mem hx'))
  have i : W ≤ U := fun y hy ↦ (h y hy).1
  have j : W ≤ V := fun y hy ↦ (h y hy).2
  rw [← map_germOs_res (homOfLE i) _ x hx'', ← map_germOs_res (homOfLE j) _ x hx'']
  erw [I.map_ideal i, I.map_ideal j]

lemma mem_ideal_iff {s : Γ(X, U)} :
    s ∈ I.ideal U ↔ ∀ (x : X) (hx : x ∈ U.1), X.germOs U x hx s ∈ I.stalk x := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ mem_ideal_of_germs U.2 fun x hx ↦ ?_⟩
  · rw [← I.map_germOs_ideal U x hx]
    exact Ideal.mem_map_of_mem _ hs
  · rw [I.map_germOs_ideal]
    exact h x hx

lemma germOs_mem_stalk {s : Γ(X, U)} (hs : s ∈ I.ideal U) (x : X) (hx : x ∈ U.1) :
    X.germOs U x hx s ∈ I.stalk x :=
  I.mem_ideal_iff.mp hs x hx

lemma ideal_le_iff :
    I.ideal U ≤ J.ideal U ↔ ∀ x ∈ U.1, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y hy
    rw [← I.map_germOs_ideal U y hy, ← J.map_germOs_ideal U y hy]
    exact Ideal.map_mono h
  · intro h s hs
    exact J.mem_ideal_iff.mpr fun y hy ↦ h y hy (I.germOs_mem_stalk hs y hy)

lemma le_iff_stalk : I ≤ J ↔ ∀ x, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y
    obtain ⟨V, hy⟩ := exists_mem_affine y
    exact (I.ideal_le_iff J).mp (h V) y hy
  · intro h V
    exact (I.ideal_le_iff J).mpr fun y _ ↦ h y

lemma stalk_mono : Monotone (stalk (X := X)) := fun _ _ h ↦ (le_iff_stalk _ _).mp h

lemma ext_stalk {I J : X.IdealSheafData} (h : ∀ x, I.stalk x = J.stalk x) : I = J :=
  le_antisymm ((le_iff_stalk _ _).mpr fun x ↦ (h x).le)
    ((le_iff_stalk _ _).mpr fun x ↦ (h x).ge)

lemma mem_support_iff_stalk_le :
    x ∈ I.support ↔ I.stalk x ≤ IsLocalRing.maximalIdeal _ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  rw [mem_support_iff_of_mem hx, mem_zeroLocus_iff,
    ← I.map_germOs_ideal V x hx, Ideal.map_le_iff_le_comap]
  exact ⟨fun h s hs ↦ mt (X.mem_basicOpen s x hx).mpr (h s hs),
    fun h s hs ↦ mt (X.mem_basicOpen s x hx).mp (h hs)⟩

lemma mem_support_iff_stalk_ne_top :
    x ∈ I.support ↔ I.stalk x ≠ ⊤ :=
  I.mem_support_iff_stalk_le.trans ⟨fun h ↦ ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top h, IsLocalRing.le_maximalIdeal⟩

variable (x)

@[simp] lemma stalk_top : stalk ⊤ x = ⊤ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_top _

@[simp] lemma stalk_bot : stalk ⊥ x = ⊥ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_bot

@[simp] lemma stalk_sup : stalk (I ⊔ J) x = I.stalk x ⊔ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_sup ..

@[simp] lemma stalk_mul : stalk (I * J) x = I.stalk x * J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_mul ..

@[simp] lemma stalk_pow (n : ℕ) : stalk (I ^ n) x = I.stalk x ^ n := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_pow ..

@[simp] lemma stalk_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData) :
    stalk (∏ i ∈ s, I i) x = ∏ i ∈ s, (I i).stalk x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.prod_insert h, stalk_mul, ih]

@[simp] lemma stalk_iSup {ι : Sort*} (I : ι → X.IdealSheafData) :
    stalk (⨆ i, I i) x = ⨆ i, (I i).stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx, IdealSheafData.gci.gc.l_iSup,
    iSup_apply, Ideal.map_iSup]

@[simp] lemma stalk_inf :
    (I ⊓ J).stalk x = I.stalk x ⊓ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_inf (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V) (J.ideal V)

@[simp] lemma stalk_radical :
    I.radical.stalk x = (I.stalk x).radical := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_radical (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V)

end stalk

/-- An arbitrary family of ideals of stalks. -/
abbrev IdealFamily (X : Scheme.{u}) := (x : X) → Ideal (X.Os x)

section QC

variable {x : X} {I I' : IdealFamily X} {U V : X.Opens}

/-- A family of ideals is generated on `U` by sections of `J`. -/
def Represents (I : IdealFamily X) {U : X.Opens} (J : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), J.map (X.germOs U x hx) = I x

/-- A family of ideals is quasi-coherent at `x`. -/
def QCAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (J : Ideal Γ(X, U)), Represents I J

lemma represents_ideal (K : X.IdealSheafData) (U : X.affineOpens) :
    Represents K.stalk (K.ideal U) :=
  K.map_germOs_ideal U

lemma qcAt_stalk (K : X.IdealSheafData) (x : X) : QCAt x K.stalk := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  exact ⟨V, hx, _, K.represents_ideal V⟩

lemma Represents.res {J : Ideal Γ(X, U)} (h : Represents I J)
    (i : V ⟶ U) :
    Represents I (J.map (X.presheaf.map i.op).hom) :=
  fun y hy ↦ (map_germOs_res i J y hy).trans (h y (i.le hy))

lemma QCAt.exists_affine_nhds (h : QCAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (J : Ideal Γ(X, U)), Represents I J := by
  obtain ⟨W,hx,J,h⟩ := h
  obtain ⟨U,hx,hU⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨U,hx,fun y hy ↦ (hU y hy).2,_, h.res (homOfLE fun y hy ↦ (hU y hy).1)⟩

def persist (I : IdealFamily X) (x : X) : Ideal (X.Os x) where
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, s y ∈ I y}
  zero_mem' := ⟨_, X.regAt_zero x, rfl, .of_forall fun y ↦ (I y).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl,h₁⟩ ⟨t,ht,rfl,h₂⟩
    exact ⟨_, hs.add ht, rfl, (h₁.and h₂).mono fun y hy ↦ (I y).add_mem hy.1 hy.2⟩
  smul_mem' := by
    rintro b _ ⟨t,ht,rfl,h₂⟩
    obtain ⟨s,hs,rfl⟩ := X.exists_regAt b
    exact ⟨_, hs.mul ht, rfl, h₂.mono fun y hy ↦ (I y).mul_mem_left (s y) hy⟩

lemma le_persist (h : QCAt x I) : I x ≤ persist I x := by
  obtain ⟨W,hx,J,h⟩ := h
  rw [← h x hx, Ideal.map_le_iff_le_comap]
  intro t ht
  refine ⟨_, X.regOn_rawOf W t x hx, X.rawOf_apply t hx, ?_⟩
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [X.rawOf_apply t hy, ← h y hy]
  exact Ideal.mem_map_of_mem _ ht

lemma QCAt.eventually_mem (h : QCAt x I) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I x) : ∀ᶠ y in 𝓝 x, s y ∈ I y := by
  obtain ⟨t,ht,e,h⟩ := le_persist h hx
  filter_upwards [ht.eventuallyEq hs e, h] with y e hy
  rwa [← e]

lemma eventually_mem_stalk (I : X.IdealSheafData) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I.stalk x) : ∀ᶠ y in 𝓝 x, s y ∈ I.stalk y :=
  (I.qcAt_stalk x).eventually_mem hs hx

lemma QCAt.eventually_top (h : QCAt x I) (hx : I x = ⊤) :
    ∀ᶠ y in 𝓝 x, I y = ⊤ :=
  (h.eventually_mem (X.regAt_one x) (hx.ge Submodule.mem_top)).mono
    fun _ hy ↦ (Ideal.eq_top_iff_one _).mpr hy

lemma Represents.comap {J : Ideal Γ(X, U)} (h : Represents I J) (f : Y ⟶ X) :
    Represents (fun y ↦ (I (f y)).map (f.mapOs y)) (J.map (f.app U).hom) := by
  intro y hy
  dsimp only
  rw [← h (f y) hy, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun φ : Γ(X, U) →+* Y.Os y ↦ J.map φ) (RingHom.ext fun t ↦ ?_)
  exact (f.mapOs_germOs U y hy t).symm

lemma QCAt.comap (f : Y ⟶ X) (y : Y) (h : QCAt (f y) I) :
    QCAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,J,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,h.comap f⟩

lemma compact_directed {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    {ι : Type*} [Nonempty ι] (p : ι → Z → Prop)
    (hd : Directed (· ≤ ·) p) (cov : ∀ z ∈ s, ∃ i, ∀ᶠ y in 𝓝 z, p i y) :
    ∃ i, ∀ z ∈ s, p i z := by
  obtain ⟨i,hi⟩ := hs.elim_directed_cover (fun i ↦ interior {z | p i z})
    (fun _ ↦ isOpen_interior) (by
      intro z hz
      obtain ⟨i,h⟩ := cov z hz
      exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr h⟩)
    (fun i j ↦ by
      obtain ⟨k,h₁,h₂⟩ := hd i j
      exact ⟨k,interior_mono (fun z ↦ h₁ z), interior_mono (fun z ↦ h₂ z)⟩)
  exact ⟨i,fun _ hz ↦ interior_subset (hi hz)⟩

/-- Ideal defined by requiring membership in a family of ideals at every stalk in an open. -/
def sections (I : IdealFamily X) (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ (x : X) (hx : x ∈ U), (I x).comap (X.germOs U x hx)

lemma mem_sections {s : Γ(X, U)} :
    s ∈ sections I U ↔ ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ I x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

lemma Represents.sections_eq (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) : sections I U = J := by
  refine le_antisymm (fun s hs ↦ mem_ideal_of_germs hU fun y hy ↦ ?_)
    (fun s hs ↦ mem_sections.mpr fun y hy ↦ ?_)
  · rw [h y hy]
    exact mem_sections.mp hs y hy
  · rw [← h y hy]
    exact Ideal.mem_map_of_mem _ hs

lemma Represents.exists_power (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let i := homOfLE (X.basicOpen_le f)
  have hm : X.presheaf.map i.op s ∈ J.map (X.presheaf.map i.op).hom := by
    rw [← (h.res i).sections_eq (hU.basicOpen f)]
    refine mem_sections.mpr fun y hy ↦ ?_
    rw [X.germOs_res i y hy]
    exact hs y _ ((X.mem_basicOpen f y _).mp hy)
  have := hU.isLocalization_basicOpen f
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (.powers f) Γ(X, X.basicOpen f) J s).mp hm
  rw [h.sections_eq hU]
  exact ⟨n,hn⟩

lemma exists_power_mem_sections (hc : IsCompact (U : Set X)) (h : ∀ x ∈ U, QCAt x I)
    (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let p (n : ℕ) (x : X) := ∀ hx : x ∈ U, X.germOs U x hx (f ^ n * s) ∈ I x
  suffices ∃ n, ∀ x ∈ U, p n x by
    obtain ⟨n,hn⟩ := this
    exact ⟨n, mem_sections.mpr fun x hx ↦ hn x hx hx⟩
  refine compact_directed hc p (Monotone.directed_le ?_) ?_
  · intro m n hm y hy hy'
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, map_mul]
    exact (I y).mul_mem_left _ (hy hy')
  · intro y hy
    obtain ⟨W,hy,r,J,hJ⟩ := (h y hy).exists_affine_nhds (U.isOpen.eventually_mem hy)
    let i : W.1 ⟶ U := homOfLE fun z ↦ r z
    obtain ⟨n,hn⟩ := hJ.exists_power W.2 (X.presheaf.map i.op s) (X.presheaf.map i.op f)
      (fun z hz ↦ by
        rw [X.germOs_res i z hz, X.germOs_res i z hz]
        exact hs z _)
    refine ⟨n, (W.1.isOpen.eventually_mem hy).mono fun z hz _ ↦ ?_⟩
    rw [← X.germOs_res i z hz, map_mul, map_pow]
    exact mem_sections.mp hn z hz

lemma germ_fraction (hU : IsAffineOpen U) (hx : x ∈ U) (a : X.Os x) :
    ∃ (b : X.Os x) (s : Γ(X, U)), IsUnit b ∧ b * a = X.germOs U x hx s := by
  let := (X.germOs U x hx).toAlgebra
  have := isLocalization_germ hU x hx
  obtain ⟨⟨s,t⟩,h⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl a
  exact ⟨_, s, IsLocalization.map_units _ t, (mul_comm ..).trans h⟩

lemma represents_sections (hU : IsAffineOpen U) (h : ∀ x ∈ U, QCAt x I) :
    Represents I (sections I U) := by
  intro x hx
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hs ↦ mem_sections.mp hs x hx) ?_
  intro a ha
  obtain ⟨b,s,hb,e⟩ := germ_fraction hU hx a
  rw [← Ideal.unit_mul_mem_iff_mem _ hb, e] at ha ⊢
  have he := (h x hx).eventually_mem (X.regOn_rawOf U s x hx)
    (by rwa [X.rawOf_apply s hx])
  obtain ⟨W,hx',hW⟩ := exists_affine_nhds he
  obtain ⟨f,hf,hxf⟩ := hU.exists_basicOpen_le (V := W.1) ⟨x,hx'⟩ hx
  obtain ⟨n,hn⟩ := exists_power_mem_sections hU.isCompact h s f
    (fun y hy hu ↦ by
      rw [← X.rawOf_apply s hy]
      exact hW y (hf ((X.mem_basicOpen f y hy).mpr hu)))
  have hu : IsUnit (X.germOs U x hx f) := (X.mem_basicOpen f x hx).mp hxf
  rw [← Ideal.unit_mul_mem_iff_mem _ (hu.pow n), ← map_pow, ← map_mul]
  exact Ideal.mem_map_of_mem _ hn

/-- Construct a quasi-coherent ideal from stalks that are locally generated by sections. -/
def ofStalk (I : IdealFamily X) (h : ∀ x, QCAt x I) : X.IdealSheafData where
  ideal W := sections I W
  map_ideal_basicOpen W f :=
    (((represents_sections W.2 (fun y _ ↦ h y)).res
      (homOfLE (X.basicOpen_le f))).sections_eq (W.2.basicOpen f)).symm

lemma ofStalk_ideal (h : ∀ x, QCAt x I) (W : X.affineOpens) :
    (ofStalk I h).ideal W = sections I W := rfl

@[simp] lemma stalk_ofStalk (h : ∀ x, QCAt x I) : (ofStalk I h).stalk = I := by
  funext y
  obtain ⟨W, hy⟩ := exists_mem_affine y
  rw [← map_germOs_ideal _ W y hy, ofStalk_ideal]
  exact represents_sections W.2 (fun z _ ↦ h z) y hy

@[simp] lemma sections_stalk (I : X.IdealSheafData) (W : X.affineOpens) :
    sections I.stalk W = I.ideal W :=
  (I.represents_ideal W).sections_eq W.2

end QC

end IdealSheafData

open IdealSheafData

namespace Hom

variable (f : X ⟶ Y)

lemma mem_ker_app_iff (U : Y.Opens) (t : Γ(Y, U)) :
    t ∈ RingHom.ker (f.app U).hom ↔
      ∀ (x : X) (hx : f x ∈ U), Y.germOs U (f x) hx t ∈ RingHom.ker (f.mapOs x) := by
  constructor
  · intro h x hx
    have h : f.app U t = 0 := RingHom.mem_ker.mp h
    rw [RingHom.mem_ker, f.mapOs_germOs, h, map_zero]
  · intro h
    apply RingHom.mem_ker.mpr
    change f.app U t = 0
    refine X.germOs_ext fun x hx ↦ ?_
    rw [map_zero, ← f.mapOs_germOs U x hx]
    exact RingHom.mem_ker.mp (h x hx)

lemma stalk_ker_le (x : X) : f.ker.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  obtain ⟨U,hx⟩ := exists_mem_affine (f x)
  rw [← f.ker.map_germOs_ideal U _ hx, Ideal.map_le_iff_le_comap]
  intro t ht
  exact (f.mem_ker_app_iff U t).mp (f.ideal_ker_le U ht) x hx

lemma le_ker_iff_stalk (I : Y.IdealSheafData) :
    I ≤ f.ker ↔ ∀ x, I.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  refine ⟨fun h x ↦ (stalk_mono h _).trans (f.stalk_ker_le x), fun h ↦ ?_⟩
  exact le_ofIdeals_iff.mpr fun U t ht ↦ (f.mem_ker_app_iff U t).mpr fun x hx ↦
    h x (I.germOs_mem_stalk ht _ hx)

lemma mem_stalk_ker_iff [QuasiCompact f] {y : Y} {s : Y.Raw}
    (hs : Y.RegAt y s) :
    s y ∈ f.ker.stalk y ↔ ∀ᶠ x in Filter.comap f (𝓝 y), f.rawMap s x = 0 := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ f.ker.stalk z}, f.ker.eventually_mem_stalk hs h,
      fun x hx ↦ RingHom.mem_ker.mp (f.stalk_ker_le x hx)⟩
  · rintro ⟨V,hV,h⟩
    obtain ⟨U,hy,hU⟩ := exists_affine_nhds ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hs.eventually)
    have hreg : Y.RegOn U s := fun z hz ↦ (hU z hz).2
    obtain ⟨t,ht⟩ := hreg.exists_section
    rw [← ht y hy]
    refine f.ker.germOs_mem_stalk (U := U) ?_ y hy
    rw [ker_apply, f.mem_ker_app_iff]
    intro x hx
    rw [ht _ hx]
    exact RingHom.mem_ker.mpr (@h x (hU _ hx).1)

lemma stalk_ker_of_isInducing [QuasiCompact f] (hf : IsInducing f) (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) := by
  refine le_antisymm (f.stalk_ker_le x) ?_
  intro a ha
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [f.mem_stalk_ker_iff hs, ← hf.nhds_eq_comap]
  exact (hs.map f x).eventuallyEq (X.regAt_zero x) (RingHom.mem_ker.mp ha)

lemma stalk_ker [IsClosedImmersion f] (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) :=
  f.stalk_ker_of_isInducing f.isClosedEmbedding.isInducing x

end Hom

namespace IdealSheafData

lemma ker_mapOs_subschemeι (I : X.IdealSheafData) (x : I.subscheme) :
    RingHom.ker (I.subschemeι.mapOs x) = I.stalk (I.subschemeι x) := by
  rw [← I.subschemeι.stalk_ker, ker_subschemeι]

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

lemma comap_le_iff_stalk (J : X.IdealSheafData) :
    I.comap f ≤ J ↔ ∀ x, (I.stalk (f x)).map (f.mapOs x) ≤ J.stalk x := by
  rw [← le_map_iff_comap_le, map, Hom.le_ker_iff_stalk]
  have e (y : J.subscheme) :
      I.stalk ((J.subschemeι ≫ f) y) ≤ RingHom.ker ((J.subschemeι ≫ f).mapOs y) ↔
      (I.stalk (f (J.subschemeι y))).map (f.mapOs (J.subschemeι y)) ≤
        J.stalk (J.subschemeι y) := by
    rw [Ideal.map_le_iff_le_comap, ← ker_mapOs_subschemeι, RingHom.comap_ker, Hom.comp_mapOs]
    rfl
  refine ⟨fun h x ↦ ?_, fun h y ↦ (e y).mpr (h _)⟩
  by_cases hx : J.stalk x = ⊤
  · exact le_top.trans hx.ge
  obtain ⟨y,rfl⟩ := J.range_subschemeι.ge (J.mem_support_iff_stalk_ne_top.mpr hx)
  exact (e y).mp (h y)

@[simp] lemma stalk_comap (x : X) :
    (I.comap f).stalk x = (I.stalk (f x)).map (f.mapOs x) := by
  refine le_antisymm ?_ ((I.comap_le_iff_stalk f _).mp le_rfl x)
  have h y := (I.qcAt_stalk _).comap f y
  have hle : I.comap f ≤ ofStalk _ h :=
    (I.comap_le_iff_stalk f _).mpr fun y ↦ by rw [stalk_ofStalk]
  have := stalk_mono hle x
  rw [stalk_ofStalk] at this
  exact this

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_FG
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

/-- A family of ideals is quasi-coherent of finite type at `x`. -/
def FGAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (K : Ideal Γ(X, U)), K.FG ∧ Represents I K

lemma FGAt.qcAt (h : FGAt x I) : QCAt x I := by
  obtain ⟨W,hx,K,-,h⟩ := h
  exact ⟨W,hx,K,h⟩

lemma FGAt.fg (h : FGAt x I) : (I x).FG := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  rw [← h x hx]
  exact Ideal.FG.map hK _

lemma FGAt.eventually (h : FGAt x I) : ∀ᶠ y in 𝓝 x, FGAt y I := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,K,hK,h⟩

lemma FGAt.exists_affine_nhds (h : FGAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (K : Ideal Γ(X, U)), K.FG ∧ Represents I K := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨V,hx,fun y hy ↦ (hV y hy).2, _, Ideal.FG.map hK _,
    h.res (homOfLE fun y hy ↦ (hV y hy).1)⟩

lemma FGAt.congr (h : FGAt x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : FGAt x J := by
  obtain ⟨W,hx,e,K,hK,h⟩ := h.exists_affine_nhds e
  exact ⟨W,hx,K,hK, fun y hy ↦ (h y hy).trans (e y hy)⟩

lemma FGAt.exists_span (h : FGAt x I) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, X.RegAt x (s i)) ∧
      ∀ᶠ y in 𝓝 x, I y = Ideal.span (Set.range fun i ↦ s i y) := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨n,t,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  refine ⟨n,fun i ↦ X.rawOf W (t i),fun i ↦ X.regOn_rawOf W (t i) x hx,?_⟩
  change Ideal.span _ = K at e
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  simp only [X.rawOf_apply _ hy, ← h y hy, ← e, Ideal.map_span, ← Set.range_comp,
    Function.comp_def]

lemma fgAt_span {ι : Sort*} [Finite ι] {s : ι → X.Raw} (h : ∀ i, X.RegAt x (s i)) :
    FGAt x (fun y ↦ Ideal.span (Set.range fun i ↦ s i y)) := by
  obtain ⟨W,hx,hW⟩ := exists_affine_nhds (eventually_all.mpr fun i ↦ (h i).eventually)
  have hreg i : X.RegOn W (s i) := fun y hy ↦ hW y hy i
  refine ⟨W,hx, Ideal.span (Set.range fun i ↦ (hreg i).sectionOf),
    Submodule.fg_span (Set.finite_range _), fun y hy ↦ ?_⟩
  simp only [Ideal.map_span, ← Set.range_comp, Function.comp_def, RegOn.germOs_sectionOf]

lemma fgAt_span_singleton {s : X.Raw} (h : X.RegAt x s) :
    FGAt x (fun y ↦ Ideal.span {s y}) := by
  simpa only [Set.range_const] using
    (fgAt_span (s := fun _ : Unit ↦ s) fun _ ↦ h)

lemma FGAt.eventually_le (h : FGAt x I) (h' : QCAt x J) (hle : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y := by
  obtain ⟨n,s,hs,e⟩ := h.exists_span
  rw [e.self_of_nhds, Ideal.span_le] at hle
  filter_upwards [e, eventually_all.mpr fun i ↦ h'.eventually_mem (hs i) (hle ⟨i,rfl⟩)]
    with y he hy
  rw [he, Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact hy i

lemma FGAt.comap (f : Y ⟶ X) (y : Y) (h : FGAt (f y) I) :
    FGAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,K,hK,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,Ideal.FG.map hK _,h.comap f⟩

lemma fgAt_top (x : X) : FGAt x (fun _ ↦ ⊤) :=
  ⟨⊤, trivial, ⊤, Ideal.fg_top _, fun _ _ ↦ Ideal.map_top _⟩

end FGAt

lemma exists_fg_subideal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (K : Ideal R) (h : (K.map φ).FG) :
    ∃ L : Ideal R, L ≤ K ∧ L.FG ∧ K.map φ ≤ L.map φ := by
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S)
    (φ '' (K : Set R))).mp h
  change K.map φ = Ideal.span (s : Set S) at e
  choose a ha hφ using fun i : s => hs i.2
  refine ⟨Ideal.span (Set.range a), Ideal.span_le.mpr ?_,
    Submodule.fg_span (Set.finite_range _), ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ha i
  · rw [e, Ideal.map_span]
    exact Ideal.span_mono fun x hx ↦ ⟨_, ⟨⟨x,hx⟩,rfl⟩, hφ ⟨x,hx⟩⟩

lemma Represents.fg {I : IdealFamily X} (hU : IsAffineOpen U) {K : Ideal Γ(X, U)}
    (h : Represents I K) (hfg : ∀ x ∈ U, FGAt x I) :
    K.FG := by
  classical
  let T := {L : Ideal Γ(X, U) // L ≤ K ∧ L.FG}
  have : Nonempty T := ⟨⟨⊥, bot_le, Submodule.fg_bot⟩⟩
  let p (L : T) (x : X) := ∀ hx : x ∈ U, I x ≤ L.1.map (X.germOs U x hx)
  have hd : Directed (· ≤ ·) p := by
    have hm (L M : T) (hle : L.1 ≤ M.1) : p L ≤ p M :=
      fun _ h hx ↦ (h hx).trans (Ideal.map_mono hle)
    intro L M
    exact ⟨⟨_,sup_le L.2.1 M.2.1, Submodule.FG.sup L.2.2 M.2.2⟩,
      hm _ _ le_sup_left, hm _ _ le_sup_right⟩
  have cov (x : X) (hx : x ∈ U) : ∃ L, ∀ᶠ y in 𝓝 x, p L y := by
    obtain ⟨L,hL,hf,e⟩ := exists_fg_subideal (X.germOs U x hx) K
      (by rw [h x hx]; exact (hfg x hx).fg)
    let J y := if hy : y ∈ U then L.map (X.germOs U y hy) else ⊥
    have hJ : QCAt x J := ⟨U,hx,L,fun y hy ↦ by simp [J,hy]⟩
    rw [h x hx] at e
    refine ⟨⟨L,hL,hf⟩, ((hfg x hx).eventually_le hJ (by simpa [J,hx])).mono fun y hy hys ↦ ?_⟩
    simpa [J,hys] using hy
  obtain ⟨L,hL⟩ := compact_directed hU.isCompact p hd cov
  have e : K = L.1 :=
    ideal_ext hU fun x hx ↦ le_antisymm
      ((h x hx).le.trans (hL x hx hx)) (Ideal.map_mono L.2.1)
  rw [e]
  exact L.2.2

section FG

variable {I J : X.IdealSheafData}

lemma FG.fgAt (h : I.FG) (x : X) : FGAt x I.stalk := by
  obtain ⟨W,hx⟩ := exists_mem_affine x
  exact ⟨W,hx,_,h W,I.represents_ideal W⟩

lemma fg_iff : I.FG ↔ ∀ x, FGAt x I.stalk :=
  ⟨FG.fgAt, fun h W ↦ (I.represents_ideal W).fg W.2 fun x _ ↦ h x⟩

lemma FG.eventually_stalk_le (h : I.FG) (hle : I.stalk x ≤ J.stalk x) :
    ∀ᶠ y in 𝓝 x, I.stalk y ≤ J.stalk y :=
  (h.fgAt x).eventually_le (J.qcAt_stalk x) hle

lemma FG.comap (h : I.FG) (f : Y ⟶ X) : (I.comap f).FG :=
  fg_iff.mpr fun y ↦ ((h.fgAt _).comap f y).congr (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)

lemma fg_ideal_iff (W : X.affineOpens) :
    (I.ideal W).FG ↔ ∀ x ∈ W.1, FGAt x I.stalk :=
  ⟨fun h _ hx ↦ ⟨W,hx,_,h,I.represents_ideal W⟩,
    (I.represents_ideal W).fg W.2⟩

lemma fgAt_comap_iff (I : X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    FGAt y (I.comap f).stalk ↔ FGAt (f y) I.stalk := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comap f y).congr
    (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)⟩
  obtain ⟨W,hy,hW⟩ := exists_affine_nhds h.eventually
  let V : X.affineOpens := ⟨f ''ᵁ W.1, W.2.image_of_isOpenImmersion f⟩
  refine (fg_ideal_iff V).mp ?_ (f y) ⟨y,hy,rfl⟩
  have h' := (fg_ideal_iff W).mpr hW
  rw [ideal_comap_of_isOpenImmersion] at h'
  rw [← Ideal.map_comap_of_surjective (f.appIso W).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso W).inv).2 (I.ideal V)]
  exact Ideal.FG.map h' _

end FG

open scoped nonZeroDivisors

section principal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A principal ideal defined by a nonzerodivisor. -/
def PrincipalCartier (I : Ideal R) : Prop :=
  ∃ a ∈ R⁰, I = Ideal.span {a}

namespace PrincipalCartier
variable {I J : Ideal R}

lemma of_le_span (h : PrincipalCartier I) {a : R} (hle : I ≤ Ideal.span {a}) : a ∈ R⁰ := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  exact (mul_mem_nonZeroDivisors.mp hb).1

end PrincipalCartier

lemma nonZeroDivisors_flat (φ : R →+* S) (hφ : φ.Flat) {a : R}
    (ha : a ∈ R⁰) : φ a ∈ S⁰ := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h : IsSMulRegular R a := fun _ _ ↦ (mul_cancel_left_mem_nonZeroDivisors ha).mp
  have h' : IsSMulRegular S (φ a) := IsSMulRegular.of_flat (S := S) h
  rw [mem_nonZeroDivisors_iff_left]
  exact fun _ e ↦ h' (e.trans (mul_zero _).symm)

lemma PrincipalCartier.map {I : Ideal R} (h : PrincipalCartier I) (φ : R →+* S)
    (hφ : φ.Flat) : PrincipalCartier (I.map φ) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨φ a, nonZeroDivisors_flat φ hφ ha, by rw [Ideal.map_span, Set.image_singleton]⟩

lemma PrincipalCartier.of_map {I : Ideal R} (φ : R →+* S) (hφ : Function.Bijective φ)
    (h : PrincipalCartier (I.map φ)) : PrincipalCartier I := by
  let e := RingEquiv.ofBijective φ hφ
  have h' := h.map e.symm.toRingHom (RingHom.Flat.of_bijective e.symm.bijective)
  have he : e.symm.toRingHom.comp φ = RingHom.id _ :=
    RingHom.ext fun x ↦ e.symm_apply_apply x
  rwa [Ideal.map_map, he, Ideal.map_id] at h'

end principal

lemma nonZeroDivisors_of_germOs (s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ (X.Os x)⁰) :
    s ∈ (Γ(X, U))⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  refine X.germOs_ext fun y hy ↦ (mul_cancel_left_mem_nonZeroDivisors (h y hy)).mp ?_
  rw [← map_mul, ← map_mul, ha, mul_zero]

lemma flat_germOs (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (X.germOs U x hx).Flat := by
  let := (X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.Os x) := hU.isLocalization_stalk ⟨x,hx⟩
  exact IsLocalization.flat _ p.primeCompl

section Cartier

variable {I J : X.IdealSheafData}

lemma IsCartier.principal (h : I.IsCartier) (x : X) : PrincipalCartier (I.stalk x) :=
  h.exists_stalk x

lemma IsCartier.comap (h : I.IsCartier) (f : Y ⟶ X) [Flat f] :
    (I.comap f).IsCartier := by
  refine ⟨h.fg.comap f, fun y ↦ ?_⟩
  rw [stalk_comap]
  exact (h.principal _).map (f.mapOs y) (Flat.stalkMap f y)

lemma isCartier_of_openImmersion (h : ∀ x : X,
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : IsOpenImmersion f),
      x ∈ Set.range f ∧ (I.comap f).IsCartier) : I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    exact (fgAt_comap_iff I f y).mp (h.fg.fgAt y)
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    have h' := h.principal y
    rw [stalk_comap] at h'
    exact PrincipalCartier.of_map (f.mapOs y)
      (ConcreteCategory.bijective_of_isIso (f.stalkMap y)) h'

end Cartier

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowups

Universal-property predicate `Scheme.IdealSheafData.IsBlowup`.
Formal consequences like compatibility with flat base change,
and the chart criterion for maps from affine pieces to a blowup.
-/

section
noncomputable section

open CategoryTheory Limits
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y Z W : Scheme.{u}}

/-- A blowup of the ideal `I`: a terminal test making the ideal effective Cartier. -/
structure IsBlowup (I : X.IdealSheafData) (p : Y ⟶ X) : Prop where
  isCartier : (I.comap p).IsCartier
  universal {Z : Scheme.{u}} (f : Z ⟶ X) (hf : (I.comap f).IsCartier) :
    ∃! g, g ≫ p = f

/-- The problem to which we apply terminal atlas gluing. -/
def blowupProblem (I : X.IdealSheafData) : Problem X where
  good p := (I.comap p).IsCartier
  comp_open g _ _ h := by rw [comap_comp]; exact h.comap g
  of_local p h := isCartier_of_openImmersion fun y ↦ by
    obtain ⟨Z,g,hg,hy,h⟩ := h y
    rw [comap_comp] at h
    exact ⟨Z,g,hg,hy,h⟩

variable {I : X.IdealSheafData} {p : Y ⟶ X}

namespace IsBlowup

def lift (h : I.IsBlowup p) (f : Z ⟶ X) (hf : (I.comap f).IsCartier) : Z ⟶ Y :=
  (h.universal f hf).exists.choose

@[reassoc (attr := simp)]
lemma lift_fac (h : I.IsBlowup p) (f : Z ⟶ X) (hf : (I.comap f).IsCartier) :
    h.lift f hf ≫ p = f :=
  (h.universal f hf).exists.choose_spec

end IsBlowup

namespace PrincipalCartier
open IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {I K : Ideal R}

lemma not_le_maximal_mul (h : PrincipalCartier I) : ¬ I ≤ maximalIdeal R * I := by
  obtain ⟨a,ha,rfl⟩ := h
  intro hle
  obtain ⟨z,hz,e⟩ := Ideal.mem_mul_span_singleton.mp
    (hle (Ideal.subset_span (Set.mem_singleton a)))
  have : z = 1 := (mul_cancel_right_mem_nonZeroDivisors ha).mp (e.trans (one_mul a).symm)
  subst z
  exact hz isUnit_one

lemma le_maximal_mul (h : PrincipalCartier I) (hle : K ≤ I) (hne : ¬ I ≤ K) :
    K ≤ maximalIdeal R * I := by
  obtain ⟨a,-,rfl⟩ := h
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hle hx)
  rw [mul_comm a b] at hx ⊢
  refine Ideal.mem_mul_span_singleton.mpr ⟨b, fun (hb : IsUnit b) ↦ hne ?_, rfl⟩
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact (K.unit_mul_mem_iff_mem hb).mp hx

lemma le_iff_map (h : PrincipalCartier I) (hle : K ≤ I)
    (φ : R →+* S) [IsLocalHom φ] (h' : PrincipalCartier (I.map φ)) :
    I ≤ K ↔ I.map φ ≤ K.map φ := by
  refine ⟨fun e ↦ Ideal.map_mono e, fun e ↦ ?_⟩
  by_contra hn
  have := e.trans (Ideal.map_mono (h.le_maximal_mul hle hn))
  rw [Ideal.map_mul] at this
  exact h'.not_le_maximal_mul (this.trans (Ideal.mul_mono_left (map_maximalIdeal_le φ)))

end PrincipalCartier

variable {K : X.IdealSheafData}

/-- Open condition on tests for `I` where the pullback is generated by `K`. -/
def chartCondition (hle : K ≤ I) : Condition I.blowupProblem where
  atPoint f x := (I.comap f).stalk x ≤ (K.comap f).stalk x
  isOpen {Y f} h :=
    isOpen_iff_mem_nhds.mpr fun _ hx ↦
      (show (I.comap f).IsCartier from h).fg.eventually_stalk_le hx
  natural {Y Z f g} hf hg i e z := by
    have h₁ := (show (I.comap f).IsCartier from hf).principal (i z)
    have h₂ := (show (I.comap g).IsCartier from hg).principal z
    rw [← e, comap_comp, stalk_comap] at h₂
    rw [← e, comap_comp, comap_comp, stalk_comap _ i, stalk_comap _ i]
    exact h₁.le_iff_map (stalk_mono (comap_mono _ hle) _) _ h₂

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Sp
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal sheaves on the spectrum of a ring

`Sp.ideal` passes from ideals to ideal sheaves.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Sp

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

open Scheme IdealSheafData

def idealEquivOfBijective (f : A →+* B) (h : Function.Bijective f) : Ideal A ≃+*o Ideal B where
  __ := (Ideal.relIsoOfBijective f h).symm
  map_mul' := Ideal.map_mul f
  map_add' x y := Ideal.map_sup f x y
  map_le_map_iff' := (Ideal.relIsoOfBijective f h).symm.le_iff_le

/-- On an affine scheme, ideal sheaves correspond to ideals of the ring.
Together with product and order compatibility. -/
def ideal : Ideal A ≃+*o (Sp A).IdealSheafData :=
  (idealEquivOfBijective (A := Γ(Sp A, ⊤)) (B := A) (ΓSpecIso (.of A)).hom.hom
    (ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.bijective).symm.trans
    equivOfIsAffine.symm

lemma ideal_eq (I : Ideal A) :
    Sp.ideal I = ofIdealTop (I.comap (ΓSpecIso (.of A)).hom.hom) := rfl

end AlgebraicGeometry.Sp
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Construction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Construction of blowups

Existence and affine chart description, by gluing terminal charts. No
separatedness, Noetherian, or even finite generation hypotheses.

* `IsBlowup.chartSpec`: spectrum of a blowup ring maps openly to blowup.
* `IsBlowup.isAffineOpen_stdChart`: standard affine opens.
* `IdealSheafData.blowup`: a chosen model.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

universe u
variable {R B : Type u} [CommRing R] [CommRing B]
variable {X Y : Scheme.{u}}

namespace Scheme

lemma dvd_of_germOs {U : X.Opens} (a b : Γ(X, U))
    (ha : ∀ x hx, X.germOs U x hx a ∈ (X.Os x)⁰)
    (hd : ∀ x hx, X.germOs U x hx a ∣ X.germOs U x hx b) : a ∣ b := by
  classical
  have ex : ∀ x, ∃ c, ∀ hx, X.germOs U x hx b = X.germOs U x hx a * c := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨c,h⟩ := hd x hx
      exact ⟨c,fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ False.elim (hx h)⟩
  choose c hc using ex
  have hr : X.RegOn U c := by
    intro x hx
    obtain ⟨s,hs,h⟩ := X.exists_regAt (c x)
    have e (y) (hy : y ∈ U) : X.rawOf U b y = X.rawOf U a y * c y := by
      rw [X.rawOf_apply b hy, X.rawOf_apply a hy, hc y hy]
    refine hs.congr ?_
    have he := (X.regOn_rawOf U b x hx).eventuallyEq
      ((X.regOn_rawOf U a x hx).mul hs) (by rw [Pi.mul_apply,h,e x hx])
    filter_upwards [he, U.isOpen.mem_nhds hx] with y h' hy
    rw [e y hy, Pi.mul_apply, X.rawOf_apply a hy] at h'
    exact (mul_cancel_left_mem_nonZeroDivisors (ha y hy)).mp h'.symm
  exact ⟨hr.sectionOf, X.germOs_ext fun x hx ↦ by
    rw [map_mul, hr.germOs_sectionOf]; exact hc x hx⟩

end Scheme

open Scheme Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Point
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating ideal sheaves at points -/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

open Scheme IdealSheafData

namespace Sp

lemma stalk_ideal (I : Ideal R) (x : Sp R) :
    (ideal I).stalk x = I.map ((Sp R).ptOs x).toRingHom := by
  let U : (Sp R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have e : (ideal I).ideal U = I.map global.toRingHom := by
    rw [ideal_eq]
    exact (equivOfIsAffine.apply_symm_apply (I.comap global.symm)).trans
      (Ideal.map_comap_of_equiv global).symm
  rw [← map_germOs_ideal _ U x trivial, e, Ideal.map_map]
  exact congrArg (fun φ : R →+* _ ↦ I.map φ)
    (RingHom.ext fun r ↦ (raw_eq_germ r x).symm.trans (raw_apply r x))

end Sp

namespace Scheme.IdealSheafData

/-- Evaluation (pullback) at an affine point. -/
def eval (I : X.IdealSheafData) (a : X.pt A) : Ideal A :=
  Sp.ideal.symm (I.comap a.hom)

variable (I J : X.IdealSheafData)

lemma ideal_eval (a : X.pt A) : Sp.ideal (I.eval a) = I.comap a.hom :=
  Sp.ideal.apply_symm_apply _

variable [IsLocalRing A]

lemma eval_eq (a : X.pt A) :
    I.eval a = (I.stalk a.support).map a.evalOs := by
  let b := Sp.pt (RingHom.id A)
  have e : a = a.hom.pt b := a.pt_hom_id.symm
  conv_rhs => rw [e, pt.evalOs_pt]
  change _ = (I.stalk (a.hom b.support)).map (b.evalOs.comp (a.hom.mapOs b.support))
  rw [← Ideal.map_map, ← stalk_comap, ← ideal_eval, Sp.stalk_ideal, Ideal.map_map]
  have : b.evalOs.comp ((Sp A).ptOs b.support).toRingHom = RingHom.id A := by
    rw [← Sp.toRingHom_map, b.ptOs_map_evalOs]
    exact Sp.toRingHom_pt _
  rw [this, Ideal.map_id]

lemma eval_eq' (a : X.pt A) (x : X) (h : a.support = x) :
    I.eval a = (I.stalk x).map (a.evalOs' x h) := by
  subst x
  exact eval_eq ..

@[simp]
lemma eval_ptOs (x : X) : I.eval (X.ptOs x) = I.stalk x := by
  rw [eval_eq' _ _ x (pt.support_ptOs x), pt.evalOs'_ptOs, Ideal.map_id]

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingDefs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinates, ring definitions

AG foundation. Parameters in the smooth sense (not necessarily vanishing).
The coordinates need not be global coordinates: the map to affine space
is required to be formally smooth (formally étale for a full chart).
-/

section
noncomputable section

open scoped TensorProduct
open scoped KaehlerDifferential

namespace RingHom

variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}

/-- A (partial) smooth coordinate system for `f`. -/
def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth

/-- A full étale coordinate system for `f`. -/
def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallyEtale

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinate systems and smoothness

AG foundation; predicates at a point. Based on fp + formal smoothness
and fp + formal étaleness; globally prefer `AlgebraicGeometry.Smooth`
and `AlgebraicGeometry.Etale`.
-/

section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Locally of finite presentation at a point. -/
def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)

/-- Smooth at a point. -/
structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth

/-- Étale at a point. -/
structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallyEtale

/-- Smoothness with a (possibly partial) relative coordinate system. -/
structure Coord (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalCoord z

/-- Smoothness with a full relative coordinate system. -/
structure Chart (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalChart z

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingBasic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, formal algebra

Using infinitesimal lifting to reason about relative coordinate systems
at the level of rings. We also use `UnramCoord` for the uniqueness property.
A `FormalChart` asserts both `FormalCoord` and `UnramCoord`.

`FormalCoord.lift` works for any nilpotent thickening; `UnramCoord.ext`
gives uniqueness. Conversely `FormalCoord.of_lift`, `UnramCoord.of_ext`
require only square-zero extensions of the given ring itself.

`FormalCoord.comp` etc.: argument order follows `FormallySmooth.comp`
(first hypothesis for the first hom, then the second). Also
`FormalCoord.postcomp` (second factor just formally smooth),
`FormalCoord.precomp` (first factor just formally smooth),
`FormalCoord.of_comp` (first factor has uniqueness for some coordinates).
-/

section
noncomputable section

namespace RingHom

universe u v w

open Function

variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}

lemma formallyEtale_iff :
    f.FormallyEtale ↔ f.FormallySmooth ∧ f.FormallyUnramified := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm

lemma FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth :=
  (formallyEtale_iff.mp hf).1

lemma FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified :=
  (formallyEtale_iff.mp hf).2

lemma FormallyEtale.of_bijective (hf : Bijective f) : f.FormallyEtale :=
  formallyEtale_iff.mpr ⟨.of_bijective hf, .of_surjective hf.2⟩

lemma FormallyEtale.id (R : Type*) [CommRing R] : (RingHom.id R).FormallyEtale :=
  .of_bijective bijective_id

lemma FormallyEtale.localization [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).FormallyEtale :=
  formallyEtale_algebraMap.mpr (.of_isLocalization M)

lemma FormallySmooth.of_comp (hf : f.FormallyUnramified)
    (h : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  algebraize [f, g, g.comp f]
  exact Algebra.FormallySmooth.of_restrictScalars R A B

lemma FormallySmooth.lift (hf : f.FormallySmooth)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  algebraize [f, r, p.comp r]
  let q : B →ₐ[R] C := ⟨p, fun _ ↦ rfl⟩
  let x : A →ₐ[R] C := ⟨a, RingHom.congr_fun h.symm⟩
  let y := Algebra.FormallySmooth.liftOfSurjective x q surj nilp
  exact ⟨y.toRingHom, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
    x q surj nilp), RingHom.ext y.commutes⟩

lemma FormallyUnramified.ext (hf : f.FormallyUnramified) {p : B →+* C}
    (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f) : a = b := by
  algebraize [f, b.comp f]
  let x : A →ₐ[R] B := ⟨a, RingHom.congr_fun hh⟩
  let y : A →ₐ[R] B := ⟨b, fun _ ↦ rfl⟩
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)

-- Self-thickening tests via the same universal square-zero extensions as Mathlib's
-- Algebra.FormallySmooth.of_comp_surjective,
-- Algebra.FormallyUnramified.iff_comp_injective_of_small.

lemma FormallySmooth.of_lift (h : ∀ ⦃D : Type max u v⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r) :
    f.FormallySmooth := by
  let := f.toAlgebra
  let P := Algebra.Generators.self R A
  let a := IsScalarTower.toAlgHom R P.Ring A
  let p := a.kerSquareLift
  have surj : Surjective p :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨b, h1, h2⟩ := h p.toRingHom surj sq _ p.comp_algebraMap
  exact Algebra.FormallySmooth.of_split a ⟨b, RingHom.congr_fun h2⟩
    (AlgHom.ext (RingHom.congr_fun h1))

lemma FormallyUnramified.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f → a = b) :
    f.FormallyUnramified := by
  let := f.toAlgebra
  let p := (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  constructor
  by_contra! hn
  obtain ⟨a, b, ne⟩ := (KaehlerDifferential.endEquiv R A).injective.nontrivial
  exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
    (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
    (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))

variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial

/-- Coordinates distinguishing infinitesimally close points. -/
def UnramCoord (f : R →+* A) (z : ι → A) : Prop :=
  (eval₂Hom f z).FormallyUnramified

lemma formalChart_iff : f.FormalChart z ↔ f.FormalCoord z ∧ f.UnramCoord z :=
  formallyEtale_iff

lemma FormalChart.formalCoord (h : f.FormalChart z) : f.FormalCoord z :=
  (formalChart_iff.mp h).1

lemma FormalChart.unramCoord (h : f.FormalChart z) : f.UnramCoord z :=
  (formalChart_iff.mp h).2

lemma FormalCoord.formallySmooth (h : f.FormalCoord z) : f.FormallySmooth := by
  have : (eval₂Hom f z).comp (algebraMap R _) = f := RingHom.ext (eval₂Hom_C _ _)
  rw [← this]
  exact .comp (formallySmooth_algebraMap.mpr inferInstance) h

lemma FormalCoord.lift (hf : f.FormalCoord z)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨b, hp, hb⟩ := FormallySmooth.lift hf surj nilp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  refine ⟨b, hp, RingHom.ext fun x ↦ ?_, fun i ↦ ?_⟩
  · simpa using RingHom.congr_fun hb (MvPolynomial.C x)
  · simpa using RingHom.congr_fun hb (X i)

lemma UnramCoord.ext (hf : f.UnramCoord z)
    {p : B →+* C} (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom, comp_eval₂Hom, hh, funext hz])

lemma FormalCoord.of_lift (h : ∀ ⦃D : Type max u v w⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq (r.comp MvPolynomial.C)
    (by rw [← RingHom.comp_assoc, hr]; exact RingHom.ext (eval₂Hom_C _ _))
    (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
  refine ⟨b, hp, ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact RingHom.congr_fun hb x
  · simpa using hz i

lemma UnramCoord.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f →
    (∀ i, a (z i) = b (z i)) → a = b) :
    f.UnramCoord z :=
  FormallyUnramified.of_ext fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
    (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
    (fun i ↦ by simpa using RingHom.congr_fun hab (X i))

lemma FormalCoord.restrict (h : f.FormalCoord z) {e : κ → ι} (he : Injective e) :
    f.FormalCoord (z ∘ e) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  choose w hw using fun i ↦ surj (z i)
  obtain ⟨b, hp, hb, hz⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr (extend e v w) (by
    intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hv j
    · rw [extend_apply' _ _ _ hi]
      exact hw i)
  exact ⟨b, hp, hb, fun j ↦ (hz (e j)).trans (he.extend_apply _ _ _)⟩

lemma UnramCoord.mono (h : f.UnramCoord z) {w : κ → A}
    (hw : Set.range z ⊆ Set.range w) : f.UnramCoord w := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab fun i ↦ ?_
  obtain ⟨j, hj⟩ := hw ⟨i, rfl⟩
  rw [← hj, he]

lemma formalCoord_empty [IsEmpty ι] : f.FormalCoord z ↔ f.FormallySmooth := by
  refine ⟨FormalCoord.formallySmooth, fun h ↦ FormalCoord.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
  obtain ⟨b, hp, hb⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr
  exact ⟨b, hp, hb, isEmptyElim⟩

lemma FormallyUnramified.unramCoord (h : f.FormallyUnramified) (z : ι → A) : f.UnramCoord z :=
  UnramCoord.of_ext fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab

lemma formalChart_X (R ι : Type*) [CommRing R] :
    (algebraMap R (MvPolynomial ι R)).FormalChart X := by
  have : eval₂Hom (algebraMap R (MvPolynomial ι R)) X = RingHom.id _ :=
    ringHom_ext (fun x ↦ eval₂Hom_C _ _ x) (by simp)
  rw [FormalChart, this]
  exact .id _

lemma FormalCoord.comp (hf : f.FormalCoord z) (hg : g.FormalCoord t) :
    (g.comp f).FormalCoord (Sum.elim (g ∘ z) t) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, ha, ha', hz⟩ := hf.lift surj ⟨2, sq⟩ hr (v ∘ Sum.inl) (fun i ↦ hv (.inl i))
  obtain ⟨b, hp, hb, ht⟩ := hg.lift surj ⟨2, sq⟩ (a := RingHom.id _) ha
    (v ∘ Sum.inr) (fun j ↦ hv (.inr j))
  refine ⟨b, hp, by rw [← RingHom.comp_assoc, hb, ha'], fun i ↦ ?_⟩
  cases i with
  | inl i => exact (RingHom.congr_fun hb (z i)).trans (hz i)
  | inr j => exact ht j

lemma UnramCoord.comp (hf : f.UnramCoord z) (hg : g.UnramCoord t) :
    (g.comp f).UnramCoord (Sum.elim (g ∘ z) t) := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ ?_
  refine hg.ext ⟨2, sq⟩ (ha.trans hb.symm) ?_ (fun j ↦ he (.inr j))
  exact hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb])
    hab (fun i ↦ he (.inl i))

lemma FormalCoord.postcomp (hf : f.FormalCoord z) (hg : g.FormallySmooth) :
    (g.comp f).FormalCoord (g ∘ z) := by
  unfold FormalCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma FormalChart.postcomp (hf : f.FormalChart z) (hg : g.FormallyEtale) :
    (g.comp f).FormalChart (g ∘ z) := by
  unfold FormalChart
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma FormalCoord.precomp (hg : g.FormalCoord t) (hf : f.FormallySmooth) :
    (g.comp f).FormalCoord t :=
  ((formalCoord_empty (z := Empty.elim)).mpr hf |>.comp hg).restrict Sum.inr_injective

lemma UnramCoord.precomp (hg : g.UnramCoord t) (hf : f.FormallyUnramified) :
    (g.comp f).UnramCoord t := by
  apply ((hf.unramCoord Empty.elim).comp hg).mono
  rintro _ ⟨(_|i), rfl⟩
  · contradiction
  · exact ⟨i, rfl⟩

lemma FormalChart.precomp (hg : g.FormalChart t) (hf : f.FormallyEtale) :
    (g.comp f).FormalChart t :=
  formalChart_iff.mpr ⟨hg.formalCoord.precomp hf.formallySmooth,
    hg.unramCoord.precomp hf.formallyUnramified⟩

lemma FormalCoord.of_precomp (h : (g.comp f).FormalCoord t) (hf : f.FormallyUnramified) :
    g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) v hv
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl) hb, ht⟩

lemma UnramCoord.of_precomp (h : (g.comp f).UnramCoord t) : g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc]) he

lemma FormalChart.of_precomp (h : (g.comp f).FormalChart t) (hf : f.FormallyUnramified) :
    g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_precomp hf, h.unramCoord.of_precomp⟩

lemma FormalCoord.formallySmooth_of_comp (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallySmooth :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)

lemma FormalChart.formallyEtale_of_comp (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallyEtale :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma locallyOfFinitePresentation_of_comp_ft (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    ((RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left)).mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show g (f x) ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ g ⁻¹ᵁ U from hxU)
  obtain ⟨W, hW, hxW, leW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ V from hxV)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, leW,
    RingHom.FinitePresentation.of_comp_finiteType _ ?_ (g.finiteType_appLE hU hV leV)⟩
  rw [← CommRingCat.hom_comp]
  erw [f.appLE_comp_appLE]
  exact (f ≫ g).finitePresentation_appLE hU hW _

namespace Scheme.Hom

variable {x : X}

lemma fpAt (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) : f.FPAt x :=
  ⟨⊤, trivial, inferInstance⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fp_iff_forall_fpAt : LocallyOfFinitePresentation f ↔ ∀ x, f.FPAt x := by
  refine ⟨fun _ ↦ fpAt f, fun h ↦ ?_⟩
  choose U hx hU using h
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) U
    (top_le_iff.mp ?_) hU
  exact fun x _ ↦ le_iSup U x (hx x)

lemma FPAt.shrink (h : f.FPAt x) {U : X.Opens} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ LocallyOfFinitePresentation (V.ι ≫ f) := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  rw [← X.homOfLE_ι (inf_le_right (a := U) (b := V)), Category.assoc]
  infer_instance

lemma FPAt.comp (hf : f.FPAt x) (hg : g.FPAt (f x)) : (f ≫ g).FPAt x := by
  obtain ⟨U, hx, hU⟩ := hg
  obtain ⟨V, leV, hxV, hV⟩ := hf.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  have : LocallyOfFinitePresentation (f.resLE U V leV ≫ U.ι) := by rwa [f.resLE_comp_ι]
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) U.ι
  refine ⟨V, hxV, ?_⟩
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc]
  infer_instance

lemma FPAt.of_comp_ft (h : (f ≫ g).FPAt x) {U : Y.Opens} (hx : f x ∈ U)
    [LocallyOfFiniteType (U.ι ≫ g)] : f.FPAt x := by
  obtain ⟨V, leV, hxV, hV⟩ := h.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc] at hV
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) (U.ι ≫ g)
  refine ⟨V, hxV, ?_⟩
  rw [← f.resLE_comp_ι leV]
  infer_instance

lemma FPAt.of_comp (h : (f ≫ g).FPAt x) (hg : g.FPAt (f x)) : f.FPAt x :=
  let ⟨_U, hx, _hU⟩ := hg
  h.of_comp_ft hx

lemma FPAt.of_open (h : (f ≫ g).FPAt x) [IsOpenImmersion f] : g.FPAt (f x) := by
  obtain ⟨U, hx, hU⟩ := h
  rw [← Category.assoc] at hU
  refine ⟨(U.ι ≫ f).opensRange, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rw [← isoOpensRange_inv_comp, Category.assoc]
  infer_instance

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}


lemma smoothAt (f : X ⟶ Y) [Smooth f] (x : X) : f.SmoothAt x :=
  ⟨f.fpAt x, mem_smoothLocus.mp ((f.smoothLocus_eq_top).ge (show x ∈ (⊤ : X.Opens) from trivial))⟩

lemma etaleAt (f : X ⟶ Y) [AlgebraicGeometry.Etale f] (x : X) : f.EtaleAt x :=
  ⟨f.fpAt x, RingHom.formallyEtale_iff.mpr
    ⟨(f.smoothAt x).formal, FormallyUnramified.stalkMap _ _⟩⟩

lemma smooth_iff_forall_smoothAt : Smooth f ↔ ∀ x, f.SmoothAt x := by
  refine ⟨fun _ ↦ f.smoothAt, fun h ↦ ?_⟩
  have := fp_iff_forall_fpAt.mpr (fun x ↦ (h x).fpAt)
  exact smoothLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦ mem_smoothLocus.mpr (h x).formal)

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Coord.smoothAt (h : f.Coord x z) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩

lemma Chart.coord (h : f.Chart x z) : f.Coord x z :=
  ⟨h.fpAt, h.formal.formalCoord⟩

lemma Chart.smoothAt (h : f.Chart x z) : f.SmoothAt x :=
  h.coord.smoothAt

lemma Coord.restrict (h : f.Coord x z) {e : κ → ι} (he : Function.Injective e) :
    f.Coord x (z ∘ e) :=
  ⟨h.fpAt, h.formal.restrict he⟩

lemma coord_empty [IsEmpty ι] : f.Coord x z ↔ f.SmoothAt x :=
  ⟨Coord.smoothAt, fun h ↦ ⟨h.fpAt, RingHom.formalCoord_empty.mpr h.formal⟩⟩

lemma SmoothAt.comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).SmoothAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

lemma Coord.postcomp (hf : f.Coord x z) (hg : g.SmoothAt (f x)) :
    (f ≫ g).Coord x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩

lemma Coord.precomp (hg : g.Coord (f x) t) (hf : f.SmoothAt x) :
    (f ≫ g).Coord x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩

lemma Coord.of_postcomp (h : (f ≫ g).Coord x z) (hg : g.EtaleAt (f x)) :
    f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩

lemma Coord.smoothAt_of_comp (h : (f ≫ g).Coord x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.SmoothAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallySmooth_of_comp hg.formal.unramCoord⟩

lemma Chart.precomp (hg : g.Chart (f x) t) (hf : f.EtaleAt x) :
    (f ≫ g).Chart x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩

lemma Chart.etaleAt_of_comp (h : (f ≫ g).Chart x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.EtaleAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallyEtale_of_comp hg.formal.unramCoord⟩

section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : A →+* B} {w : ι → A}

lemma _root_.RingHom.FormalCoord.of_postcomp_bijective
    (h : (b.comp a).FormalCoord (b ∘ w)) (hb : Function.Bijective b) : a.FormalCoord w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)

end

lemma bijective_stalk_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

lemma Coord.of_open (h : (f ≫ g).Coord x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Coord (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩

lemma SmoothAt.of_open (h : (f ≫ g).SmoothAt x) [IsOpenImmersion f] :
    g.SmoothAt (f x) :=
  (coord_empty (z := Empty.elim)).mp (Coord.of_open (coord_empty.mpr h))

lemma SmoothAt.eventually (h : f.SmoothAt x) : ∀ᶠ y in 𝓝 x, f.SmoothAt y := by
  obtain ⟨U, hx, hU⟩ := h.fpAt
  let a : U := ⟨x, hx⟩
  have ha : a ∈ (U.ι ≫ f).smoothLocus :=
    mem_smoothLocus.mpr (((U.ι.smoothAt a).comp h).formal)
  have hop := U.ι.isOpenEmbedding.isOpenMap _ (U.ι ≫ f).smoothLocus.isOpen
  apply mem_of_superset (hop.mem_nhds (show x ∈ _ from ⟨a, ha, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  exact SmoothAt.of_open ⟨Hom.fpAt _ _, mem_smoothLocus.mp hy⟩

section affine

variable {U : Y.Opens} {V : X.Opens}

lemma _root_.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs
    (hV : IsAffineOpen V) (hx : x ∈ V) : (X.germOs V x hx).FormallyEtale := by
  let := (X.germOs V x hx).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  exact RingHom.FormallyEtale.localization (R := Γ(X, V)) (A := X.Os x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl

end affine

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Lift
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

section
noncomputable section

open CategoryTheory Function

universe u

namespace RingHom

variable {R A : Type u} [CommRing R] [CommRing A]

lemma isLocalRing_of_thickening {D B : Type*} [CommRing D] [CommRing B]
    [IsLocalRing B] (p : D →+* B) (surj : Function.Surjective p) (h : IsNilpotent (ker p)) :
    IsLocalRing D := by
  have unit {x} (hx : IsUnit (p x)) : IsUnit x :=
    h.isUnit_quotient_mk_iff.mp ((isUnit_map_iff (quotientKerEquivOfSurjective surj) _).mp hx)
  have := p.domain_nontrivial
  exact ⟨fun {a b} hab ↦ (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show p a + p b = 1 by rw [← map_add, hab, map_one])).imp unit unit⟩

lemma FormalCoord.of_lift_small [Nontrivial A] {ι : Type*} {z : ι → A} {f : R →+* A}
    (h : ∀ ⦃D : Type u⦄ [CommRing D] (p : D →+* A),
    Function.Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  have : Small.{u} ι := by
    classical
    refine small_of_injective (f := z) fun i j hij ↦ ?_
    let p := (TrivSqZeroExt.fstHom A A A).toRingHom
    let v (k : ι) : TrivSqZeroExt A A := ⟨z k, if i = k then 1 else 0⟩
    obtain ⟨b, _, _, hb⟩ := h p (fun x ↦ ⟨⟨x, 0⟩, rfl⟩) (TrivSqZeroExt.kerIdeal_sq ..)
      ((algebraMap A _).comp f) (by ext; simp [p]) v (fun _ ↦ rfl)
    have hv : v i = v j := by rw [← hb, ← hb, hij]
    by_contra hn
    have : (1 : A) = 0 := by simpa [v, hn] using congrArg TrivSqZeroExt.snd hv
    exact one_ne_zero this
  let e := equivShrink.{u} ι
  suffices f.FormalCoord (z ∘ e.symm) by
    simpa [Function.comp_def] using this.restrict e.injective
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq r hr (v ∘ e)
    (fun i ↦ by simpa using hv (e i))
  exact ⟨b, hp, hb, fun i ↦ by simpa using hz (e.symm i)⟩

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

omit [IsLocalRing A] in
lemma ptOs_pt_map (r : X.Os x →+* A) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

lemma eval_ptOs_map (r : X.Os x →+* A)
    (h : ((X.ptOs x).map r).support = x) (s : X.Raw) :
    ((X.ptOs x).map r).eval s = r (s x) := by
  rw [eval_def' _ _ h, evalOs'_ptOs_map]

lemma Coord.of_lift (z : ι → X.Raw) (fp : f.FPAt x)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (r : S.pt B) (a : X.pt A), a.support = x → r.map p = f.pt a →
      ∀ v : ι → B, (∀ i, p (v i) = a.eval (z i)) →
      ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i) :
    f.Coord x (fun i ↦ z i x) := by
  refine ⟨fp, .of_lift_small fun D _ p surj sq r hr v hv ↦ ?_⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq ((S.ptOs (f x)).map r) (X.ptOs x)
    (support_ptOs _) (by rw [map_map, hr, pt_ptOs]) v (fun i ↦ by simpa using hv i)
  have hs : b.support = x := by rw [← support_map b p, hp, support_ptOs]
  refine ⟨b.evalOs' x hs, ptOs_map_injective x ?_, ptOs_map_injective _ ?_,
    fun i ↦ (eval_def' b x hs (z i)).symm.trans (hz i)⟩
  · rw [← map_map, ptOs_map_evalOs', hp, map_id]
  · rw [← ptOs_pt_map, ptOs_map_evalOs', hb]

lemma unramCoord_of_pt_ext (z : ι → X.Raw)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (a b : X.pt B), a.support = x → a.map p = b.map p →
      f.pt a = f.pt b → (∀ i, a.eval (z i) = b.eval (z i)) → a = b) :
    (f.mapOs x).UnramCoord (fun i ↦ z i x) := by
  refine .of_ext fun D _ p sq a b ha hb hab hz ↦ ?_
  have surj : Function.Surjective p := fun r ↦ ⟨a r, RingHom.congr_fun ha r⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  have hs : ((X.ptOs x).map a).support = x := by
    rw [← support_map _ p, map_map, ha, map_id, support_ptOs]
  have ht : ((X.ptOs x).map b).support = x := by
    rw [← support_map _ p, map_map, hb, map_id, support_ptOs]
  refine ptOs_map_injective x (h p surj sq _ _ hs (by rw [map_map, map_map, ha, hb])
    (by rw [ptOs_pt_map, ptOs_pt_map, hab]) fun i ↦ ?_)
  rw [eval_ptOs_map a hs, eval_ptOs_map b ht, hz]

lemma chart_iff {w : ι → X.Os x} :
    f.Chart x w ↔ f.Coord x w ∧ (f.mapOs x).UnramCoord w :=
  ⟨fun h ↦ ⟨h.coord, h.formal.unramCoord⟩, fun ⟨c, u⟩ ↦
    ⟨c.fpAt, RingHom.formalChart_iff.mpr ⟨c.formal, u⟩⟩⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_rawOf _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace AffineSpace

/-- Standard coordinates as raw functions. -/
def raw (S : Scheme.{u}) (i : n) : 𝔸(n; S).Raw :=
  𝔸(n; S).rawOf ⊤ (coord S i)

lemma regOn_raw (S : Scheme.{u}) (i : n) : 𝔸(n; S).RegOn Set.univ (raw S i) :=
  Scheme.regOn_rawOf _ ⊤ (coord S i)

lemma raw_apply (i : n) (x : 𝔸(n; S)) :
    raw S i x = (𝔸(n; S).germOs ⊤ x trivial) (coord S i) :=
  Scheme.rawOf_apply _ (coord S i) trivial

lemma rawMap_apply (f : X ⟶ 𝔸(n; S)) (i : n) (x : X) :
    f.rawMap (raw S i) x = (X.germOs ⊤ x trivial) (f.appTop (coord S i)) := by
  rw [Scheme.Hom.rawMap_apply, raw_apply]
  exact f.mapOs_germOs ..

lemma hom_ext_raw {f g : X ⟶ 𝔸(n; S)}
    (he : f ≫ 𝔸(n; S) ↘ S = g ≫ 𝔸(n; S) ↘ S)
    (hr : ∀ i, f.rawMap (raw S i) = g.rawMap (raw S i)) :
    f = g :=
  hom_ext he fun i ↦ X.germOs_ext fun x _ ↦ by rw [← rawMap_apply, ← rawMap_apply, hr]

@[simp]
lemma rawMap_homOfVector (f : X ⟶ S) (v : n → Γ(X, ⊤)) (i : n) :
    (homOfVector f v).rawMap (raw S i) = X.rawOf ⊤ (v i) := by
  funext x
  rw [rawMap_apply, homOfVector_appTop_coord, X.rawOf_apply (v i) trivial]

@[simp]
lemma rawMap_map (f : S ⟶ T) (i : n) :
    (map n f).rawMap (raw T i) = raw S i :=
  rawMap_homOfVector ..

@[simp]
lemma rawMap_reindex {m : Type u} (e : m → n) (S : Scheme.{u}) (i : m) :
    (reindex e S).rawMap (raw S i) = raw S (e i) :=
  rawMap_homOfVector ..

section
variable (f : X ⟶ S) (z : n → X.Raw) (hz : ∀ i, X.RegOn Set.univ (z i))

/-- The morphism whose coordinates are given regular raw functions. -/
def homOfRaw (h : ∀ i, X.RegOn Set.univ (z i)) : X ⟶ 𝔸(n; S) :=
  homOfVector f fun i ↦ Scheme.RegOn.sectionOf (U := ⊤) (h i)

@[reassoc (attr := simp)]
lemma homOfRaw_over : homOfRaw f z hz ≫ 𝔸(n; S) ↘ S = f :=
  homOfVector_over ..

@[simp]
lemma rawMap_homOfRaw (i : n) :
    (homOfRaw f z hz).rawMap (raw S i) = z i := by
  funext x
  erw [rawMap_apply, homOfRaw, homOfVector_appTop_coord, Scheme.RegOn.germOs_sectionOf]

include hz in
lemma exists_hom_raw :
    ∃ a : X ⟶ 𝔸(n; S), a ≫ 𝔸(n; S) ↘ S = f ∧ ∀ i, a.rawMap (raw S i) = z i :=
  ⟨homOfRaw f z hz, homOfRaw_over .., rawMap_homOfRaw _ _ _⟩

end

section pt

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The point with given coordinates. -/
def pt (a : S.pt A) (v : n → A) : 𝔸(n; S).pt A :=
  ⟨homOfRaw a.hom (Sp.raw ∘ v) fun _ _ _ ↦ Sp.regAt_raw _ _⟩

@[simp]
lemma pt_over (a : S.pt A) (v : n → A) :
    (𝔸(n; S) ↘ S).pt (pt a v) = a :=
  Scheme.pt.ext (homOfRaw_over ..)

/-- Coordinates of a point. For local points prefer evaluation of `raw`. -/
def ptCoord (a : 𝔸(n; S).pt A) (i : n) : A :=
  Sp.global.symm (a.hom.appTop (coord S i))

lemma raw_ptCoord (a : 𝔸(n; S).pt A) (i : n) :
    Sp.raw (ptCoord a i) = a.hom.rawMap (raw S i) := by
  funext x
  rw [Sp.raw_eq_germ, ptCoord, RingEquiv.apply_symm_apply, rawMap_apply]

lemma pt_ext {a b : 𝔸(n; S).pt A}
    (h : (𝔸(n; S) ↘ S).pt a = (𝔸(n; S) ↘ S).pt b)
    (hc : ∀ i, ptCoord a i = ptCoord b i) :
    a = b :=
  Scheme.pt.ext (hom_ext_raw (congrArg Scheme.pt.hom h) fun i ↦ by
    rw [← raw_ptCoord, ← raw_ptCoord, hc])

@[simp]
lemma ptCoord_pt (a : S.pt A) (v : n → A) :
    ptCoord (pt a v) = v :=
  funext fun _ ↦ Sp.raw_injective ((raw_ptCoord ..).trans (rawMap_homOfRaw ..))

@[simp]
lemma pt_ptCoord (a : 𝔸(n; S).pt A) :
    pt ((𝔸(n; S) ↘ S).pt a) (ptCoord a) = a :=
  pt_ext (pt_over ..) fun i ↦ by rw [ptCoord_pt]

lemma sp_rawMap (f : A →+* B) (a : A) :
    (Sp.map f).rawMap (Sp.raw a) = Sp.raw (f a) := by
  simpa [Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 _) f a

@[simp]
lemma ptCoord_map (a : 𝔸(n; S).pt A) (f : A →+* B) (i : n) :
    ptCoord (a.map f) i = f (ptCoord a i) := by
  apply Sp.raw_injective
  rw [raw_ptCoord, ← sp_rawMap, raw_ptCoord, Scheme.pt.hom_map,
    Scheme.Hom.comp_rawMap, RingHom.comp_apply]

@[simp]
lemma ptCoord_pt_map (a : 𝔸(n; S).pt A) (f : S ⟶ T) (i : n) :
    ptCoord ((map n f).pt a) i = ptCoord a i := by
  apply Sp.raw_injective
  simp [raw_ptCoord, Scheme.pt.hom_pt]

@[simp]
lemma ptCoord_pt_reindex {m : Type u} (a : 𝔸(n; S).pt A) (e : m → n) (i : m) :
    ptCoord ((reindex e S).pt a) i = ptCoord a (e i) := by
  apply Sp.raw_injective
  simp [raw_ptCoord, Scheme.pt.hom_pt]

variable [IsLocalRing A]

lemma eval_raw (a : 𝔸(n; S).pt A) (i : n) :
    a.eval (raw S i) = ptCoord a i := by
  conv_lhs => rw [← Scheme.pt.pt_hom_id a]
  rw [Scheme.pt.eval_pt, ← raw_ptCoord, Sp.eval_raw, Sp.toRingHom_pt, RingHom.id_apply]

@[simp]
lemma eval_pt_raw (a : S.pt A) (v : n → A) (i : n) :
    (pt a v).eval (raw S i) = v i := by
  rw [eval_raw, ptCoord_pt]

lemma exists_pt_raw (a : S.pt A) (v : n → A) :
    ∃ b : 𝔸(n; S).pt A, (𝔸(n; S) ↘ S).pt b = a ∧ ∀ i, b.eval (raw S i) = v i :=
  ⟨pt a v, pt_over .., eval_pt_raw _ _⟩

lemma pt_ext_raw {a b : 𝔸(n; S).pt A}
    (h : (𝔸(n; S) ↘ S).pt a = (𝔸(n; S) ↘ S).pt b)
    (hc : ∀ i, a.eval (raw S i) = b.eval (raw S i)) :
    a = b :=
  pt_ext h fun i ↦ by simpa only [eval_raw] using hc i

end pt

variable [Finite n]

lemma chart (x : 𝔸(n; S)) : (𝔸(n; S) ↘ S).Chart x (fun i ↦ raw S i x) := by
  refine Scheme.Hom.chart_iff.mpr ⟨.of_lift (raw S) (Scheme.Hom.fpAt ..) ?_,
    Scheme.Hom.unramCoord_of_pt_ext (raw S) ?_⟩
  · intro A B _ _ _ _ p _ _ _ r a _ hr v hv
    exact ⟨pt r v, pt_ext_raw (by rw [Scheme.pt.pt_map, pt_over, hr])
      (fun i ↦ by rw [Scheme.pt.eval_map, eval_pt_raw, hv]),
      pt_over .., eval_pt_raw _ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact pt_ext_raw

instance instSmoothOverSchemeInferInstanceOverClass_solutions : Smooth (𝔸(n; S) ↘ S) :=
  Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x ↦ (chart x).smoothAt

lemma coord_iff (a : X ⟶ 𝔸(n; S)) (x : X) :
    (a ≫ 𝔸(n; S) ↘ S).Coord x (fun i ↦ a.rawMap (raw S i) x) ↔ a.SmoothAt x :=
  ⟨fun h ↦ h.smoothAt_of_comp (chart _),
    fun h ↦ (chart _).coord.precomp h⟩

lemma coord_iff_of_eq (a : X ⟶ 𝔸(n; S)) {x : X} {f : X ⟶ S} {z : n → X.Os x}
    (he : a ≫ 𝔸(n; S) ↘ S = f) (hz : ∀ i, a.rawMap (raw S i) x = z i) :
    f.Coord x z ↔ a.SmoothAt x := by
  rw [← he, ← funext hz, coord_iff]

lemma chart_iff (a : X ⟶ 𝔸(n; S)) (x : X) :
    (a ≫ 𝔸(n; S) ↘ S).Chart x (fun i ↦ a.rawMap (raw S i) x) ↔ a.EtaleAt x :=
  ⟨fun h ↦ h.etaleAt_of_comp (chart _),
    fun h ↦ (chart _).precomp h⟩

lemma chart_iff_of_eq (a : X ⟶ 𝔸(n; S)) {x : X} {f : X ⟶ S} {z : n → X.Os x}
    (he : a ≫ 𝔸(n; S) ↘ S = f) (hz : ∀ i, a.rawMap (raw S i) x = z i) :
    f.Chart x z ↔ a.EtaleAt x := by
  rw [← he, ← funext hz, chart_iff]

end AffineSpace

namespace Sp

variable {R A : Type u} [CommRing R] [CommRing A] {ι : Type*}

lemma formallyEtale_ptOs (x : Sp R) :
    ((Sp R).ptOs x).toRingHom.FormallyEtale := by
  have he : ((Sp R).ptOs x).toRingHom =
      ((Sp R).germOs ⊤ x trivial).comp global.toRingHom :=
    RingHom.ext fun r ↦ (raw_apply r x).symm.trans (raw_eq_germ r x)
  rw [he]
  exact (RingHom.FormallyEtale.of_bijective global.bijective).comp
    ((isAffineOpen_top _).formallyEtale_germOs _)

lemma toRingHom_pt_ptOs (f : X ⟶ Sp R) (x : X) :
    (f.pt (X.ptOs x)).toRingHom =
      (f.mapOs x).comp ((Sp R).ptOs (f x)).toRingHom := by
  rw [Scheme.pt_ptOs, toRingHom_map]

lemma fp_map_iff (f : R →+* A) :
    LocallyOfFinitePresentation (map f) ↔ f.FinitePresentation :=
  HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)

lemma coord_iff {f : X ⟶ Sp R} {x : X} {z : ι → X.Os x} :
    f.Coord x z ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormalCoord z := by
  rw [toRingHom_pt_ptOs]
  have h := formallyEtale_ptOs (f x)
  exact ⟨fun c ↦ ⟨c.fpAt, c.formal.precomp h.formallySmooth⟩,
    fun ⟨p, c⟩ ↦ ⟨p, c.of_precomp h.formallyUnramified⟩⟩

lemma coord_map {f : R →+* A} {z : ι → A} (fp : f.FinitePresentation)
    (hf : f.FormalCoord z) (x : Sp A) :
    (map f).Coord x (fun i ↦ raw (z i) x) := by
  have := (fp_map_iff _).mpr fp
  refine coord_iff.mpr ⟨Scheme.Hom.fpAt .., ?_⟩
  rw [map_pt, toRingHom_pt]
  exact hf.postcomp (formallyEtale_ptOs x).formallySmooth

lemma chart_iff {f : X ⟶ Sp R} {x : X} {z : ι → X.Os x} :
    f.Chart x z ↔ f.FPAt x ∧ (f.pt (X.ptOs x)).toRingHom.FormalChart z := by
  rw [toRingHom_pt_ptOs]
  have h := formallyEtale_ptOs (f x)
  exact ⟨fun c ↦ ⟨c.fpAt, c.formal.precomp h⟩,
    fun ⟨p, c⟩ ↦ ⟨p, c.of_precomp h.formallyUnramified⟩⟩

lemma chart_map {f : R →+* A} {z : ι → A} (fp : f.FinitePresentation)
    (hf : f.FormalChart z) (x : Sp A) :
    (map f).Chart x (fun i ↦ raw (z i) x) := by
  have := (fp_map_iff _).mpr fp
  refine chart_iff.mpr ⟨Scheme.Hom.fpAt .., ?_⟩
  rw [map_pt, toRingHom_pt]
  exact hf.postcomp (formallyEtale_ptOs x)

lemma chart_mvPolynomial {T : Type (max u v)} [CommRing T] {m : Type v} [Finite m]
    (x : Sp (MvPolynomial m T)) :
    (map MvPolynomial.C).Chart x (fun i ↦ raw (MvPolynomial.X i) x) :=
  chart_map (f := algebraMap T _) (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    (RingHom.formalChart_X ..) x

end Sp

namespace Scheme.Hom

variable {f : X ⟶ S} {x : X} {ι κ : Type*}

lemma exists_open_reg {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y)
    [Finite ι] {z : ι → X.Raw} (hz : ∀ i, X.RegAt x (z i)) :
    ∃ U : X.Opens, x ∈ U ∧ (∀ y ∈ U, P y) ∧ ∀ i, X.RegOn U (z i) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, X.RegAt y (z i) :=
    eventually_all.mpr fun i ↦ (hz i).eventually
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hp.and h)
  exact ⟨⟨U, ho⟩, hx, fun _ hy ↦ (hU hy).1, fun i _ hy ↦ (hU hy).2 i⟩

lemma exists_affineSpace_on (f : X ⟶ S) (U : X.Opens) {z : n → X.Raw}
    (hz : ∀ i, X.RegOn U (z i)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) :=
  AffineSpace.exists_hom_raw _ _ fun i y _ ↦ RegAt.map _ _ (hz i _ y.property)

lemma Coord.reindex {z : ι → X.Os x} (h : f.Coord x z) (e : κ ≃ ι) :
    f.Coord x (z ∘ e) :=
  h.restrict e.injective

lemma coord_reindex_iff {z : ι → X.Os x} (e : κ ≃ ι) :
    f.Coord x (z ∘ e) ↔ f.Coord x z :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.reindex e.symm,
    fun h ↦ h.reindex e⟩

lemma coord_iff_open (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) (z : ι → X.Os (j y)) :
    f.Coord (j y) z ↔ (j ≫ f).Coord y (j.mapOs y ∘ z) :=
  ⟨fun h ↦ h.precomp (j.smoothAt y), fun h ↦ h.of_open⟩

lemma coord_iff_affineSpace [Finite n] (j : Y ⟶ X) [IsOpenImmersion j]
    (a : Y ⟶ 𝔸(n; S)) (he : a ≫ 𝔸(n; S) ↘ S = j ≫ f)
    {z : n → X.Raw} (hz : ∀ i, a.rawMap (AffineSpace.raw S i) = j.rawMap (z i))
    (y : Y) :
    f.Coord (j y) (fun i ↦ z i (j y)) ↔ a.SmoothAt y :=
  (coord_iff_open j y _).trans (AffineSpace.coord_iff_of_eq a he fun i ↦ congrFun (hz i) y)

lemma Coord.eventually_aux [Finite n] {z : n → X.Raw} (hz : ∀ i, X.RegAt x (z i))
    (h : f.Coord x (fun i ↦ z i x)) :
    ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) := by
  obtain ⟨U, hx, -, hzU⟩ := exists_open_reg (eventually_true _) hz
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hzU
  have hyp := coord_iff_affineSpace U.ι a he ha
  exact Eventually.filter_mono (U.ι.isOpenEmbedding.isOpenMap.nhds_le ⟨x, hx⟩)
    (eventually_map.mpr (((hyp ⟨x, hx⟩).mp h).eventually.mono fun y ↦ (hyp y).mpr))

lemma Coord.eventually [Finite ι] (z : ι → X.Raw)
    (h : f.Coord x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) := by
  let e := (equivShrink.{u} ι).symm
  have := Finite.of_injective _ e.injective
  exact (eventually_aux (z := z ∘ e) (fun i ↦ hz _) (h.reindex e)).mono
    fun _ hy ↦ (coord_reindex_iff e).mp hy

end Scheme.Hom

namespace Sp

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
open MvPolynomial

lemma smooth_map_iff : Smooth (map f) ↔ f.Smooth :=
  HasRingHomProperty.Spec_iff (P := @Smooth)

lemma smooth_map_eval₂ [Finite n] (z : n → A)
    (h : ∀ x, (map f).Coord x (fun i ↦ raw (z i) x)) :
    (eval₂Hom f z).Smooth := by
  rw [← smooth_map_iff, Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  refine Scheme.Hom.Coord.smoothAt_of_comp ?_ (chart_mvPolynomial _)
  rw [← map_comp, eval₂Hom_comp_C]
  convert h x using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  change (map (eval₂Hom f z)).rawMap (raw (MvPolynomial.X i)) x = _
  simp [AffineSpace.sp_rawMap]

variable {ι : Type*} [Finite ι]

lemma forall_coord_map_iff (z : ι → A) :
    (∀ x, (map f).Coord x (fun i ↦ raw (z i) x)) ↔
      f.FinitePresentation ∧ f.FormalCoord z := by
  refine ⟨fun h ↦ ⟨(fp_map_iff _).mp (Scheme.Hom.fp_iff_forall_fpAt.mpr (fun x ↦
    (h x).fpAt)), ?_⟩, fun ⟨p, c⟩ ↦ coord_map p c⟩
  let e := equivShrink.{u} ι
  have := Finite.of_injective _ e.symm.injective
  have h' : f.FormalCoord (z ∘ e.symm) :=
    (smooth_map_eval₂ f _ (fun x ↦ (h x).reindex e.symm)).formallySmooth
  simpa [Function.comp_def] using h'.restrict e.injective

end Sp

namespace Scheme.Hom

variable {ι : Type*} {V : X.Opens} {U : S.Opens}

lemma fromSpec_mapOs (hV : IsAffineOpen V)
    (x : Spec Γ(X, V)) (hx : hV.fromSpec x ∈ V) (s : Γ(X, V)) :
    hV.fromSpec.mapOs x (X.germOs V _ hx s) = Sp.raw s x := by
  rw [mapOs_germOs, Sp.raw_eq_germ, hV.fromSpec_app_self, ConcreteCategory.comp_apply]
  erw [germOs_res]
  rfl

variable (f : X ⟶ S)

lemma coord_fromSpec_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V))
    (x : Spec Γ(X, V)) (hx : hV.fromSpec x ∈ V) :
    f.Coord (hV.fromSpec x) (fun i ↦ X.germOs V _ hx (z i)) ↔
      (Sp.map (f.appLE U V e).hom).Coord x (fun i ↦ Sp.raw (z i) x) := by
  rw [coord_iff_open hV.fromSpec, ← hU.SpecMap_appLE_fromSpec f hV e]
  simp only [Function.comp_def, fromSpec_mapOs]
  exact ⟨fun h ↦ h.of_postcomp (etaleAt ..), fun h ↦ h.postcomp (smoothAt ..)⟩

lemma forall_coord_iff_affine [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → Γ(X, V)) :
    (∀ x (hx : x ∈ V), f.Coord x (fun i ↦ X.germOs V x hx (z i))) ↔
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalCoord z := by
  rw [← Sp.forall_coord_map_iff]
  constructor
  · intro h x
    have hx := hV.range_fromSpec.le (Set.mem_range_self x)
    exact (f.coord_fromSpec_iff hU hV e z x hx).mp (h _ hx)
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    exact (f.coord_fromSpec_iff hU hV e z y hx).mpr (h y)

lemma forall_coord_iff_affine_raw [Finite ι] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (z : ι → X.Raw) (hz : ∀ i, X.RegOn V (z i)) :
    (∀ x ∈ V, f.Coord x (fun i ↦ z i x)) ↔
      (f.appLE U V e).hom.FinitePresentation ∧
        (f.appLE U V e).hom.FormalCoord (fun i ↦ (hz i).sectionOf) := by
  rw [← forall_coord_iff_affine _ hU hV]
  simp only [RegOn.germOs_sectionOf]

variable {f} in
lemma Coord.exists_affine [Finite ι] {x : X} {z : ι → X.Os x} (h : f.Coord x z)
    (hU : IsAffineOpen U) (hfx : f x ∈ U) {W : X.Opens} (hx : x ∈ W) :
    ∃ (V : X.Opens) (hxV : x ∈ V) (e : V ≤ f ⁻¹ᵁ U) (t : ι → Γ(X, V)),
      V ≤ W ∧ IsAffineOpen V ∧
      (∀ i, X.germOs V x hxV (t i) = z i) ∧
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalCoord t := by
  choose s hs es using fun i ↦ X.exists_regAt (z i)
  rw [← funext es] at h
  obtain ⟨T, hxT, hT, hsT⟩ := exists_open_reg (h.eventually s hs) hs
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ T ⊓ f ⁻¹ᵁ U from ⟨⟨hx, hxT⟩, hfx⟩)
  have hsV (i) : X.RegOn V (s i) := (hsT i).mono (fun _ hy ↦ (leV hy).1.2)
  exact ⟨V, hxV, leV.trans inf_le_right, fun i ↦ (hsV i).sectionOf,
    leV.trans (inf_le_left.trans inf_le_left), hV,
    (fun i ↦ by rw [RegOn.germOs_sectionOf, es]),
    (f.forall_coord_iff_affine_raw hU hV _ s hsV).mp (fun y hy ↦ hT y (leV hy).1.2)⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Smooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothly generated ideals -/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace RingHom

open MvPolynomial

variable {R A ι : Type*} [CommRing R] [CommRing A]
  {f : R →+* A} {z : ι → A}

lemma FormalCoord.smooth_eval₂ [_root_.Finite ι] (h : f.FormalCoord z)
    (hf : f.FinitePresentation) : (eval₂Hom f z).Smooth := by
  have hp : (eval₂Hom f z).FinitePresentation :=
    .of_comp_finiteType C (by rwa [eval₂Hom_comp_C])
      (finiteType_algebraMap.mpr inferInstance)
  let := (eval₂Hom f z).toAlgebra
  exact ⟨h,hp⟩

lemma FormalCoord.mem_nonZeroDivisors (h : f.FormalCoord z)
    (hf : f.FinitePresentation) (i : ι) : z i ∈ A⁰ := by
  let t := z ∘ fun _ : Unit ↦ i
  have ht : f.FormalCoord t := h.restrict (Function.injective_of_subsingleton _)
  have hx : X () ∈ (MvPolynomial Unit R)⁰ := isRegular_X.mem_nonZeroDivisors
  have := AlgebraicGeometry.Scheme.IdealSheafData.nonZeroDivisors_flat _
    (ht.smooth_eval₂ hf).flat hx
  simpa [t] using this

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}

open IdealSheafData

lemma Coord.mem_nonZeroDivisors {ι : Type*} {z : ι → X.Os x}
    (h : f.Coord x z) (i : ι) : z i ∈ (X.Os x)⁰ := by
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V,hv,e,t,-,hV,ht,hp,hc⟩ :=
    (h.restrict (Function.injective_of_subsingleton (fun _ : Unit ↦ i))).exists_affine
      hU hx (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← show _ = z i from ht ()]
  exact nonZeroDivisors_flat _ (flat_germOs hV x hv)
    (hc.mem_nonZeroDivisors hp ())

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_AffineSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate ideals on affine space -/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X S T : Scheme.{u}}

open Scheme IdealSheafData

namespace Scheme.IdealSheafData

/-- Ideal generated by a regular function. -/
def rawIdeal (s : X.Raw) (hs : X.RegOn Set.univ s) : X.IdealSheafData :=
  ofStalk (fun x ↦ Ideal.span {s x}) fun x ↦
    (fgAt_span_singleton (hs x trivial)).qcAt

lemma stalk_rawIdeal (s : X.Raw) (hs : X.RegOn Set.univ s) (x : X) :
    (rawIdeal s hs).stalk x = Ideal.span {s x} :=
  by rw [rawIdeal, stalk_ofStalk]

lemma fg_rawIdeal (s : X.Raw) (hs : X.RegOn Set.univ s) : (rawIdeal s hs).FG :=
  fg_iff.mpr fun x ↦ (fgAt_span_singleton (hs x trivial)).congr
    (Filter.Eventually.of_forall fun _ ↦ (stalk_rawIdeal ..).symm)

end Scheme.IdealSheafData

namespace AffineSpace

variable (S) {n : Type u}

/-- The coordinate ideal. -/
def coordIdeal (i : n) : 𝔸(n; S).IdealSheafData :=
  rawIdeal (raw S i) (regOn_raw S i)

lemma stalk_coordIdeal (i : n) (x : 𝔸(n; S)) :
    (coordIdeal S i).stalk x = Ideal.span {raw S i x} :=
  stalk_rawIdeal ..

lemma fg_coordIdeal (i : n) : (coordIdeal S i).FG :=
  fg_rawIdeal _ _

lemma stalk_comap_coordIdeal (i : n) (f : X ⟶ 𝔸(n; S)) (x : X) :
    ((coordIdeal S i).comap f).stalk x = Ideal.span {f.rawMap (raw S i) x} := by
  rw [stalk_comap, stalk_coordIdeal, Ideal.map_span, Set.image_singleton, f.rawMap_apply]

lemma isCartier_coordIdeal [Finite n] (i : n) : (coordIdeal S i).IsCartier where
  fg := fg_coordIdeal _ _
  exists_stalk x := ⟨_, (chart x).coord.mem_nonZeroDivisors i, stalk_coordIdeal ..⟩

/-- Ideal of a coordinate subspace. -/
def coordSpan (C : Set n) : 𝔸(n; S).IdealSheafData :=
  ⨆ i : C, coordIdeal S i.val

variable (C : Set n)

lemma stalk_coordSpan (x : 𝔸(n; S)) :
    (coordSpan S C).stalk x = Ideal.span (Set.range fun i : C ↦ raw S i.val x) := by
  simp only [coordSpan, stalk_iSup, stalk_coordIdeal, Ideal.span_range_eq_iSup]

lemma stalk_comap_coordSpan (f : X ⟶ 𝔸(n; S)) (x : X) :
    ((coordSpan S C).comap f).stalk x =
      Ideal.span (Set.range fun i : C ↦ f.rawMap (raw S i.val) x) := by
  rw [stalk_comap, stalk_coordSpan, Ideal.map_span, ← Set.range_comp]
  rfl

lemma coordIdeal_le {i : n} (hi : i ∈ C) : coordIdeal S i ≤ coordSpan S C :=
  le_iSup (fun i : C ↦ coordIdeal S i.val) ⟨i,hi⟩

end AffineSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_AffineSpace
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowing up coordinate subspaces

We give explicit charts for blowing up a coordinate ideal in affine space.
The chart indexed by `i` in a set of coordinates `C` is again affine space,
mapping down by `AffineSpace.blow S C i`. The exceptional pulls back
to the `i`th coordinate ideal.

* `AffineSpace.blowCoords`: monomial substitution
* `IsBlowup.affineSpaceChart`: the open immersion
-/

section
noncomputable section

open CategoryTheory
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

open Scheme IdealSheafData

universe u
variable {S X : Scheme.{u}} {n : Type u}

namespace AffineSpace

section algebra

variable {ι R A : Type*} [CommRing R] [CommRing A] (C : Set ι) (i : ι)

open scoped Classical in
/-- The `i`th blowup substitution for the tuple `z`. -/
def blowCoords (z : ι → R) (j : ι) : R :=
  if j ∈ C ∧ j ≠ i then z i * z j else z j

lemma blowCoords_mem (z : ι → R) {j : ι} (hj : j ∈ C) (hne : j ≠ i) :
    blowCoords C i z j = z i * z j := OAI.ite_eq_left ⟨hj,hne⟩

@[simp]
lemma blowCoords_self (z : ι → R) : blowCoords C i z i = z i :=
  OAI.ite_eq_right (fun h ↦ h.2 rfl)

lemma map_blowCoords (φ : R →+* A) (z : ι → R) (j : ι) :
    φ (blowCoords C i z j) = blowCoords C i (φ ∘ z) j := by
  unfold blowCoords
  split
  · exact map_mul ..
  · rfl

lemma span_blowCoords {i : ι} (hi : i ∈ C) (z : ι → R) :
    Ideal.span (Set.range fun j : C ↦ blowCoords C i z j.val) = Ideal.span {z i} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    change blowCoords _ _ _ j ∈ Ideal.span _
    rw [Ideal.mem_span_singleton]
    rcases eq_or_ne j i with rfl | hne
    · rw [blowCoords_self]
    · rw [blowCoords_mem _ _ _ hj hne]
      exact dvd_mul_right ..
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨⟨i,hi⟩,blowCoords_self ..⟩)

lemma exists_blowCoords (w : ι → R) (hw : ∀ j ∈ C, w i ∣ w j) :
    ∃ z, blowCoords C i z = w := by
  classical
  choose t ht using hw
  let z j := if h : j ∈ C ∧ j ≠ i then t j h.1 else w j
  have e : z i = w i := OAI.dite_eq_right (fun h ↦ h.2 rfl)
  refine ⟨z,funext fun j ↦ ?_⟩
  unfold blowCoords
  split
  · next hj => rw [e, show z j = _ from OAI.dite_eq_left hj]; exact (ht _ _).symm
  · exact OAI.dite_eq_right ‹_›

lemma blowCoords_unique {w z z' : ι → R} (hw : w i ∈ R⁰)
    (h : blowCoords C i z = w) (h' : blowCoords C i z' = w) :
    z = z' := by
  have ei : z i = w i := by rw [← h, blowCoords_self]
  have ei' : z' i = w i := by rw [← h', blowCoords_self]
  funext j
  have e := congrFun (h.trans h'.symm) j
  unfold blowCoords at e
  split at e
  · rw [ei, ei'] at e
    exact (mul_cancel_left_mem_nonZeroDivisors hw).mp e
  · exact e

end algebra

variable (S) (C : Set n) (i : n)

/-- Standard chart projection. -/
def blow : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  homOfVector (𝔸(n; S) ↘ S) (blowCoords C i (coord S))

@[reassoc (attr := simp)]
lemma blow_over : blow S C i ≫ 𝔸(n; S) ↘ S = 𝔸(n; S) ↘ S :=
  homOfVector_over ..

@[simp]
lemma blow_appTop_coord (j : n) :
    (blow S C i).appTop (coord S j) = blowCoords C i (coord S) j :=
  homOfVector_appTop_coord ..

@[simp]
lemma blow_rawMap (j : n) :
    (blow S C i).rawMap (raw S j) = blowCoords C i (raw S) j := by
  funext x
  rw [rawMap_apply, blow_appTop_coord]
  unfold blowCoords
  split
  · rw [Pi.mul_apply, map_mul, raw_apply, raw_apply]
  · rw [raw_apply]

lemma blow_rawMap_apply (j : n) (x : 𝔸(n; S)) :
    (blow S C i).rawMap (raw S j) x = blowCoords C i (fun k ↦ raw S k x) j := by
  rw [blow_rawMap]
  unfold blowCoords
  split <;> rfl

lemma comp_blow_appTop_coord (g : X ⟶ 𝔸(n; S)) (j : n) :
    (g ≫ blow S C i).appTop (coord S j) =
      blowCoords C i (fun k ↦ g.appTop (coord S k)) j := by
  rw [Hom.comp_appTop, ConcreteCategory.comp_apply, blow_appTop_coord]
  exact map_blowCoords _ _ g.appTop.hom _ _

lemma comap_blow_coordIdeal : (coordIdeal S i).comap (blow S C i) = coordIdeal S i :=
  ext_stalk fun _ ↦ by
    rw [stalk_comap_coordIdeal, blow_rawMap, blowCoords_self, stalk_coordIdeal]

lemma comap_blow_coordSpan {i : n} (hi : i ∈ C) :
    (coordSpan S C).comap (blow S C i) = coordIdeal S i :=
  ext_stalk fun _ ↦ by
    simp only [stalk_comap_coordSpan, blow_rawMap_apply, stalk_coordIdeal]
    exact span_blowCoords C hi _

lemma blow_lift (f : X ⟶ 𝔸(n; S)) (w : n → Γ(X, ⊤))
    (e : ∀ i, f.appTop (coord S i) = w i)
    (hr : w i ∈ nonZeroDivisors _)
    (hd : ∀ j ∈ C, w i ∣ w j) : ∃! g, g ≫ blow S C i = f := by
  obtain ⟨z,hz⟩ := exists_blowCoords C i w hd
  let g := homOfVector (f ≫ 𝔸(n; S) ↘ S) z
  have og : g ≫ 𝔸(n; S) ↘ S = f ≫ 𝔸(n; S) ↘ S := homOfVector_over ..
  have cg : (fun j ↦ g.appTop (coord S j)) = z := funext (homOfVector_appTop_coord _ _)
  refine ⟨g, hom_ext (by rw [Category.assoc, blow_over, og]) (fun j ↦ by
    rw [comp_blow_appTop_coord, cg, hz, e]), ?_⟩
  intro g' he
  change g' ≫ blow S C i = f at he
  have cg' : (fun j ↦ g'.appTop (coord S j)) = z :=
    blowCoords_unique C i hr (funext fun j ↦ by rw [← comp_blow_appTop_coord, he, e]) hz
  exact hom_ext (by rw [og, ← he, Category.assoc, blow_over])
    (fun j ↦ congrFun (cg'.trans cg.symm) j)

lemma final_blow [Finite n] {i : n} (hi : i ∈ C) :
    Final (chartCondition (coordIdeal_le S C hi)) (blow S C i) where
  good := by
    change ((coordSpan S C).comap (blow S C i)).IsCartier
    rw [comap_blow_coordSpan S C hi]
    exact isCartier_coordIdeal ..
  holds x := by
    change ((coordSpan S C).comap (blow S C i)).stalk x ≤
      ((coordIdeal S i).comap (blow S C i)).stalk x
    rw [comap_blow_coordSpan S C hi, comap_blow_coordIdeal]
  lift {X} f hf hc := by
    have hle (x : X) : ((coordSpan S C).comap f).stalk x ≤
        Ideal.span {X.germOs ⊤ x trivial (f.appTop (coord S i))} := by
      rw [← rawMap_apply, ← stalk_comap_coordIdeal]
      exact hc x
    change ((coordSpan S C).comap f).IsCartier at hf
    have hr (x : X) (_ : x ∈ (⊤ : X.Opens)) :=
      (hf.principal x).of_le_span (hle x)
    refine blow_lift S C i f _ (fun _ ↦ rfl) (nonZeroDivisors_of_germOs _ hr) fun j hj ↦
      dvd_of_germOs _ _ hr fun x _ ↦ Ideal.mem_span_singleton.mp (hle x ?_)
    rw [stalk_comap_coordSpan, ← rawMap_apply]
    exact Ideal.subset_span ⟨⟨j,hj⟩,rfl⟩

end AffineSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_AChart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic affine charts

We use `AChart f` to package an affine open of a scheme together with
coordinates as a closed subscheme of affine space over the base.
We include construction and manipulation via raw coordinates.

`pt.Reads` is a helper for evaluation without assuming the test ring local.
-/

section
noncomputable section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme.pt

/-- Evaluation into a not necessarily local ring. -/
@[expose] def Reads (x : X.pt A) (s : X.Raw) (a : A) : Prop :=
  x.hom.rawMap s = Sp.raw a

variable {x : X.pt A} {s t : X.Raw} {a b : A}

lemma Reads.unique (h : x.Reads s a) (h' : x.Reads s b) : a = b :=
  Sp.raw_injective (h.symm.trans h')

lemma reads_pt_iff (x : X.pt A) (f : X ⟶ Y) (s : Y.Raw) (a : A) :
    (f.pt x).Reads s a ↔ x.Reads (f.rawMap s) a := by
  change (x.hom ≫ f).rawMap s = _ ↔ _
  rw [Hom.comp_rawMap]
  rfl

lemma reads_raw (x : (Sp R).pt A) (r : R) :
    x.Reads (Sp.raw r) (x.toRingHom r) := by
  change x.hom.spCoord r = _
  funext y
  rw [Hom.spCoord_apply, Sp.raw_apply]
  nth_rw 1 [← Sp.pt_toRingHom ((Sp A).ptOs y)]
  rw [pt_hom, Sp.toRingHom_map]
  rfl

lemma Reads.map (h : x.Reads s a) (f : A →+* B) :
    (x.map f).Reads s (f a) := by
  rw [← pt_hom, reads_pt_iff]
  rw [show x.hom.rawMap s = _ from h]
  simpa using reads_raw (Sp.pt f) a

lemma Reads.congr (h : x.Reads s a) (he : ∀ y, s (x.hom y) = t (x.hom y)) :
    x.Reads t a := by
  rw [Reads, ← h]
  funext y
  rw [Hom.rawMap_apply, Hom.rawMap_apply, he]

lemma Reads.eval [IsLocalRing A] (h : x.Reads s a) :
    x.eval s = a := by
  have e := eval_pt x.hom (Sp.pt (.id A)) s
  rw [pt_hom_id, h, Sp.eval_raw, Sp.toRingHom_pt] at e
  exact e

lemma exists_reads_of_reg (x : X.pt A)
    (h : ∀ y, X.RegAt (x.hom y) s) : ∃ a, x.Reads s a := by
  obtain ⟨a, ha⟩ := Sp.exists_raw (x.hom.rawMap s)
    fun y _ => (h y).map _ y
  exact ⟨a, ha.symm⟩

lemma reads_eval₂ {I : Type*} (f : X ⟶ Sp R) (x : X.pt A)
    (z : I → X.Raw) (v : I → A) (h : ∀ i, x.Reads (z i) (v i))
    (p : MvPolynomial I R) :
    x.Reads (eval₂ f.spCoord z p)
      (eval₂ (f.pt x).toRingHom v p) := by
  unfold Reads
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, eval₂_C]
    exact (reads_pt_iff ..).mp (reads_raw (f.pt x) a)
  | add _ _ ih jh => rw [eval₂_add, eval₂_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, map_mul, ih, h i]

end Scheme.pt

/-! ## Affine point dictionary -/

namespace IsAffineOpen

variable {U : X.Opens} (h : IsAffineOpen U)

/-- Universal point of the affine open. -/
def genericPt : X.pt Γ(X, U) :=
  ⟨h.fromSpec⟩

lemma generic_mem (y : Sp Γ(X, U)) : h.genericPt.hom y ∈ U :=
  h.range_fromSpec.le ⟨y, rfl⟩

lemma exists_map_generic (x : X.pt A) (hx : ∀ y, x.hom y ∈ U) :
    ∃ f, h.genericPt.map f = x := by
  let z : (Sp Γ(X, U)).pt A :=
    ⟨IsOpenImmersion.lift h.fromSpec x.hom (by rintro _ ⟨y, rfl⟩; exact h.range_fromSpec.ge (hx y))⟩
  refine ⟨z.toRingHom, ?_⟩
  rw [← Scheme.pt.pt_hom, Sp.pt_toRingHom]
  exact Scheme.pt.ext (IsOpenImmersion.lift_fac ..)

set_option backward.isDefEq.respectTransparency false in
lemma generic_reads (a : Γ(X, U)) :
    h.genericPt.Reads (X.rawOf U a) a := by
  -- Compare the germ computation also used in Geo.Smooth.Affine.
  change h.fromSpec.rawMap _ = _
  funext y
  have hy : h.fromSpec y ∈ U := h.generic_mem y
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply a hy, Scheme.Hom.mapOs_germOs, Sp.raw_eq_germ,
    h.fromSpec_app_self, ConcreteCategory.comp_apply, Scheme.germOs_res]
  rfl

lemma eq_of_reads {s t : X.Raw} {a}
    (hs : h.genericPt.Reads s a) (ht : h.genericPt.Reads t a)
    (x : X) (hx : x ∈ U) : s x = t x := by
  obtain ⟨f, hf⟩ := h.exists_map_generic (X.ptOs x) fun y =>
    ((X.ptOs x).specializes_support y).mem_open U.isOpen (by simpa)
  have s' := (hs.map f).eval
  have t' := (ht.map f).eval
  rw [hf, Scheme.pt.eval_ptOs] at s' t'
  exact s'.trans t'.symm

end IsAffineOpen

attribute [instance] AChart.finite AChart.dec

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

lemma reg_eval (p : MvPolynomial c.I R) : X.RegOn c.U (c.eval p) := by
  change X.RegOn c.U (eval₂ _ _ p)
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact fun _ _ => f.regAt_spCoord _ _
  | add _ _ ih jh => rw [eval₂_add]; exact ih.add jh
  | mul_X _ i ih => rw [eval₂_mul, eval₂_X]; exact ih.mul (c.reg i)

lemma eval_ev [IsLocalRing A] (x : X.pt A) (p : MvPolynomial c.I R) :
    x.eval (c.eval p) = eval₂ (f.pt x).toRingHom (c.ev x) p := by
  change x.eval (eval₂ f.spCoord c.z p) = _
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, f.eval_spCoord]
  | add _ _ ih jh => rw [eval₂_add, eval₂_add, map_add, ih, jh]
  | mul_X _ i ih => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, ih]; rfl

lemma ev_map_of_mem [IsLocalRing A] [IsLocalRing B] {x : X.pt A}
    (hx : x.support ∈ c.U) (g : A →+* B) (i : c.I) :
    c.ev (x.map g) i = g (c.ev x i) :=
  x.eval_map_of_reg g _ (c.reg i _ hx)

lemma exists_eval (s : X.Raw) (hs : X.RegOn c.U s) :
    ∃ p, ∀ x ∈ c.U, c.eval p x = s x :=
  c.gen _ hs

end AChart

/-! ## Generation and existence -/

namespace AChart

variable (f : X ⟶ Sp R) {U : X.Opens} (h : IsAffineOpen U)
variable {I : Type*} (z : I → X.Raw)

lemma gen_iff (a : I → Γ(X, U)) (ha : ∀ i, h.genericPt.Reads (z i) (a i)) :
    Gen f z U ↔ Function.Surjective
      (eval₂ (f.pt h.genericPt).toRingHom a) := by
  constructor
  · intro gen b
    obtain ⟨p, hp⟩ := gen _ (X.regOn_rawOf U b)
    exact ⟨p, (h.genericPt.reads_eval₂ f _ _ ha p).unique
      ((h.generic_reads b).congr fun y => (hp _ (h.generic_mem y)).symm)⟩
  · intro gen s hs
    obtain ⟨b, hb⟩ := h.genericPt.exists_reads_of_reg fun y => hs _ (h.generic_mem y)
    obtain ⟨p, rfl⟩ := gen b
    exact ⟨p, h.eq_of_reads (h.genericPt.reads_eval₂ f _ _ ha p) hb⟩

/-- Lands in an open and has the given base and affine coordinates. -/
structure Plot (V : X.Opens) (x : X.pt A) (r : R →+* A) (a : I → A) : Prop where
  mem (y) : x.hom y ∈ V
  base : (f.pt x).toRingHom = r
  reads (i) : x.Reads (z i) (a i)

/-- Affine lifting property for coordinate functions: if all coordinates are
in the smaller ring the point descends. -/
@[expose] def Descends (V : X.Opens) : Prop :=
  ∀ {C D : Type u} [CommRing C] [CommRing D]
    (i : C →+* D), Function.Injective i →
    ∀ (r : R →+* C) (a : I → C) (x : X.pt D),
      Plot f z V x (i.comp r) (i ∘ a) →
      ∃ y : X.pt C, (∀ t, y.hom t ∈ V) ∧ y.map i = x

variable (reg : ∀ i, X.RegOn U (z i))
include h

lemma Gen.descends (g : Gen f z U) : Descends f z U := by
  intro C D _ _ i hi r a x hp
  obtain ⟨b, rfl⟩ := h.exists_map_generic x hp.mem
  have sub (t : Γ(X, U)) : ∃ c, i c = b t := by
    obtain ⟨p, he⟩ := g _ (X.regOn_rawOf U t)
    refine ⟨eval₂ r a p, ?_⟩
    rw [MvPolynomial.eval₂_comp_left, ← hp.base]
    exact ((h.genericPt.map b).reads_eval₂ f _ _ hp.reads p).unique
      (((h.generic_reads t).map b).congr fun y => (he _ (hp.mem y)).symm)
  choose c hc using sub
  let b' : Γ(X, U) →+* C :=
    { toFun := c
      map_zero' := hi (by rw [hc, map_zero, map_zero])
      map_one' := hi (by rw [hc, map_one, map_one])
      map_add' := fun _ _ => hi (by rw [hc, map_add, map_add, hc, hc])
      map_mul' := fun _ _ => hi (by rw [hc, map_mul, map_mul, hc, hc]) }
  refine ⟨h.genericPt.map b', ?_, ?_⟩
  · exact fun t => h.generic_mem (Sp.map b' t)
  · rw [Scheme.pt.map_map, show i.comp b' = b from RingHom.ext hc]

include reg in
lemma gen_of_descends (g : Descends f z U) : Gen f z U := by
  choose a ha using fun i => h.genericPt.exists_reads_of_reg
    (fun y => reg i _ (h.generic_mem y))
  rw [gen_iff f h z a ha]
  let w := eval₂Hom (f.pt h.genericPt).toRingHom a
  let i := w.range.subtype
  let r := w.rangeRestrict.comp C
  let v := w.rangeRestrict ∘ MvPolynomial.X
  have hp : Plot f z U h.genericPt (i.comp r) (i ∘ v) := by
    refine ⟨h.generic_mem, RingHom.ext fun t => ?_, fun j => ?_⟩
    · exact (eval₂_C ..).symm
    · rw [show (i ∘ v) j = a j from eval₂_X ..]
      exact ha j
  obtain ⟨y, hy, e⟩ := g i Subtype.val_injective r v h.genericPt hp
  intro t
  obtain ⟨c, hc⟩ := y.exists_reads_of_reg
    (fun s => X.regOn_rawOf U t _ (hy s))
  have d := hc.map i
  rw [e] at d
  exact show t ∈ w.range from d.unique (h.generic_reads t) ▸ c.property

omit h

variable {f z}

lemma Plot.of_map {x : X.pt A} {r : R →+* A} {a : I → A}
    (reg : ∀ i, X.RegOn U (z i)) (g : A →+* B) (hg : Function.Injective g)
    (hx : ∀ t, x.hom t ∈ U)
    (hp : Plot f z U (x.map g) (g.comp r) (g ∘ a)) :
    Plot f z U x r a := by
  refine ⟨hx, ?_, fun i => ?_⟩
  · have he := hp.base
    rw [Scheme.pt.pt_map, Sp.toRingHom_map] at he
    exact RingHom.ext fun t => hg (RingHom.congr_fun he t)
  · obtain ⟨c, hc⟩ := x.exists_reads_of_reg (fun t => reg i _ (hx t))
    rwa [← hg ((hc.map g).unique (hp.reads i))]

/-- Lift preserving coordinates. -/
lemma lift (c : AChart f) (i : A →+* B) (hi : Function.Injective i)
    (r : R →+* A) (a : c.I → A) (x : X.pt B)
    (hp : Plot f c.z c.U x (i.comp r) (i ∘ a)) :
    ∃ y, Plot f c.z c.U y r a ∧ y.map i = x := by
  obtain ⟨y, hy, rfl⟩ := Gen.descends f c.aff c.z c.gen i hi r a x hp
  exact ⟨y, Plot.of_map c.reg i hi hy hp, rfl⟩

section Pullback

open CategoryTheory.Limits

variable {S : Type u} [CommRing S] {g : Y ⟶ Sp S}
  {i : Y ⟶ X} {b : Sp S ⟶ Sp R}

lemma pullback_aff (c : AChart f) (pb : IsPullback i g f b) :
    IsAffineOpen (i ⁻¹ᵁ c.U) := by
  have : IsAffineHom i :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) pb.flip (by infer_instance)
  exact c.aff.preimage _

lemma pullback_descends (c : AChart f) (pb : IsPullback i g f b) :
    Descends g (fun j => i.rawMap (c.z j)) (i ⁻¹ᵁ c.U) := by
  intro C D _ _ e he r a y hy
  have hey : (Sp.pt r).map e = g.pt y := by
    apply Sp.ptEquiv.injective
    change ((Sp.pt r).map e).toRingHom = (g.pt y).toRingHom
    rw [hy.base, Sp.toRingHom_map, Sp.toRingHom_pt]
  obtain ⟨x, hx, hx'⟩ := c.lift e he (b.pt (Sp.pt r)).toRingHom a (i.pt y)
    { mem := hy.mem
      base := by
        rw [← Scheme.pt.pt_comp, pb.w, Scheme.pt.pt_comp, ← hey,
          Scheme.pt.pt_map, Sp.toRingHom_map]
      reads := fun j => (y.reads_pt_iff ..).mpr (hy.reads j) }
  have hw : x.hom ≫ f = (Sp.pt r).hom ≫ b :=
    congrArg Scheme.pt.hom
      (show f.pt x = b.pt (Sp.pt r) from Sp.ptEquiv.injective hx.base)
  let y' : Y.pt C := ⟨pb.lift _ _ hw⟩
  have e₁ : i.pt y' = x := Scheme.pt.ext (pb.lift_fst ..)
  have e₂ : g.pt y' = Sp.pt r := Scheme.pt.ext (pb.lift_snd ..)
  refine ⟨y', fun t => ?_, ?_⟩
  · change (i.pt y').hom t ∈ c.U
    rw [e₁]
    exact hx.mem t
  · have d : i.pt (y'.map e) = i.pt y := by rw [Scheme.pt.pt_map, e₁]; exact hx'
    have d' : g.pt (y'.map e) = g.pt y := by rw [Scheme.pt.pt_map, e₂]; exact hey
    exact Scheme.pt.ext
      (pb.hom_ext (congrArg Scheme.pt.hom d) (congrArg Scheme.pt.hom d'))

/-- Pulling back along any base change. -/
@[expose] def pullback (c : AChart f) (pb : IsPullback i g f b) : AChart g where
  U := i ⁻¹ᵁ c.U
  aff := pullback_aff c pb
  I := c.I
  z j := i.rawMap (c.z j)
  reg j := (c.reg j).map i
  gen := gen_of_descends g (pullback_aff c pb) _ (fun j => (c.reg j).map i)
    (pullback_descends c pb)

end Pullback

end AChart

/-! ## Localization -/

namespace Scheme

open Filter

/-- Pointwise inverse, zero at nonunits. -/
@[expose] def rinv (X : Scheme.{u}) (s : X.Raw) : X.Raw :=
  fun x => Ring.inverse (s x)

end Scheme

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

variable {J : Type u}

/-! ## Local presentation -/

open Filter Topology

lemma exists_eval_unitOpen {x : X} (hx : x ∈ c.U)
    (V : X.Opens) (hy : x ∈ V) :
    ∃ p, x ∈ X.unitOpen (c.eval p) ∧
      c.U ⊓ X.unitOpen (c.eval p) ≤ V := by
  obtain ⟨s, hs, h⟩ := c.aff.exists_basicOpen_le ⟨x, hy⟩ hx
  obtain ⟨p, hp⟩ := c.exists_eval _ (X.regOn_rawOf c.U s)
  have e : c.U ⊓ X.unitOpen (c.eval p) = X.basicOpen s := by
    rw [Scheme.unitOpen_congr hp, Scheme.unitOpen_rawOf,
      inf_eq_right.mpr (X.basicOpen_le s)]
  exact ⟨p, (show x ∈ c.U ⊓ X.unitOpen (c.eval p) by rw [e]; exact h).2,
    e.le.trans hs⟩

end AChart
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_SNCDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative strict normal crossings

The divisor is encoded by a finite family of ideal sheaves. Labels may be
disconnected or empty; each individual closed subscheme must locally be
a coordinate divisor, and at any point all the labels whose supports meet
it must use distinct coordinates in a common system over the base.
-/

section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Relative strict normal crossings (including smoothness of `f`). -/
structure SNC (f : X ⟶ S) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  smooth : Smooth f
  fg (i : ι) : (D i).FG
  coord (x : X) : ∃ z : {i // x ∈ (D i).support} → X.Os x,
    f.Coord x z ∧ ∀ i : {i // x ∈ (D i).support}, (D i).stalk x = Ideal.span {z i}

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_SNCBasic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

abbrev active (x : X) (D : ι → X.IdealSheafData) :=
  {i // x ∈ (D i).support}

/-- Relative strict normal crossings at a point. -/
structure SNCAt (f : X ⟶ S) (x : X) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  fgAt (i : ι) : FGAt x (D i).stalk
  coord : ∃ z : active x D → X.Os x, f.Coord x z ∧
    ∀ i : active x D, (D i).stalk x = Ideal.span {z i}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

lemma SNC.sncAt (h : f.SNC D) (x : X) : f.SNCAt x D :=
  ⟨h.finite, fun i ↦ (h.fg i).fgAt x, h.coord x⟩

lemma SNCAt.smoothAt (h : f.SNCAt x D) : f.SmoothAt x :=
  let ⟨_, hc, _⟩ := h.coord
  hc.smoothAt

lemma snc_iff [Finite ι] : f.SNC D ↔ ∀ x, f.SNCAt x D :=
  ⟨SNC.sncAt, fun h ↦ ⟨inferInstance,
    smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt),
    fun i ↦ fg_iff.mpr (fun x ↦ (h x).fgAt i), fun x ↦ (h x).coord⟩⟩

lemma fg_inactive {I : X.IdealSheafData} (hi : x ∉ I.support) :
    FGAt x I.stalk := by
  have ht : I.stalk x = ⊤ :=
    not_ne_iff.mp ((mem_support_iff_stalk_ne_top I).not.mp hi)
  exact (fgAt_top x).congr (((I.qcAt_stalk x).eventually_top ht).mono fun _ ↦ Eq.symm)

lemma SNCAt.of_coord [Finite ι] (fg : ∀ i : active x D, FGAt x (D i).stalk)
    {z : κ → X.Os x} (hc : f.Coord x z)
    {e : active x D → κ} (he : Function.Injective e)
    (hz : ∀ i : active x D, (D i).stalk x = Ideal.span {z (e i)}) :
    f.SNCAt x D := by
  refine ⟨inferInstance, fun i ↦ ?_, _, hc.restrict he, hz⟩
  by_cases hi : x ∈ (D i).support
  · exact fg ⟨i, hi⟩
  · exact fg_inactive hi

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_A1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The affine line as affine space. Coordinate divisors.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

universe u

open Scheme

namespace AffineSpace

variable {ι : Type u}

lemma snc_coordIdeal (ι : Type u) [Finite ι] (S : Scheme.{u}) :
    (𝔸(ι; S) ↘ S).SNC (coordIdeal S) :=
  Hom.snc_iff.mpr fun x => .of_coord
    (fun _ => (fg_coordIdeal _ _).fgAt _) (chart x).coord
    Subtype.val_injective (fun _ => stalk_coordIdeal ..)

end AffineSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

section Transitivity

namespace Algebra

variable (R S A) [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

lemma subsingleton_h1Cotangent_iff_injective_mapBaseChange
    [Subsingleton (H1Cotangent R A)] :
    Subsingleton (H1Cotangent S A) ↔ Injective (mapBaseChange R S A) := by
  rw [← LinearMap.ker_eq_bot, (H1Cotangent.exact_δ_mapBaseChange R S A).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  refine ⟨fun _ => Subsingleton.elim .., fun h => subsingleton_of_forall_eq 0 fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ R S A x).mp (by rw [h]; rfl)
  rw [Subsingleton.elim y 0, map_zero]

/-- Formal smoothness of the last map iff cotangent map is split injective,
assuming the composite is formally smooth. -/
lemma formallySmooth_iff_split_mapBaseChange [FormallySmooth R A] :
    FormallySmooth S A ↔
    ∃ l : Ω[A⁄R] →ₗ[A] (A ⊗[S] Ω[S⁄R]), l ∘ₗ mapBaseChange R S A = LinearMap.id := by
  rw [formallySmooth_iff, and_comm,
    subsingleton_h1Cotangent_iff_injective_mapBaseChange R,
    Module.Projective.iff_split_of_projective _ (map_surjective R S A)]
  exact ((exact_mapBaseChange_map R S A).split_tfae'.out (1-1) (2-1)).trans
    (and_iff_right (map_surjective R S A))

lemma formallyUnramified_iff_surjective_mapBaseChange :
    FormallyUnramified S A ↔ Surjective (mapBaseChange R S A) := by
  refine ⟨fun _ x => (exact_mapBaseChange_map R S A x).mp (Subsingleton.elim ..), fun h =>
    ⟨subsingleton_of_forall_eq 0 fun y => ?_⟩⟩
  obtain ⟨x,rfl⟩ := map_surjective R S A y
  exact (exact_mapBaseChange_map R S A x).mpr (h x)

end Algebra

end Transitivity
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_AffineDimension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


/-!
# Dimension and altitude for affine domains over fields

Through `affineDomain_point_height` is a modified port (extract,
module system, namespace/import changes) of
`OAI/Computability/BorderVNP/BranchCurveAffineDimension.lean`
in OpenAI's November release; Apache License 2.0 (see LICENSE).
-/

section

namespace OAI.NumberTheory.Transcendence.AffineDimension

/-- Every closed point of affine space in dimension `n` has height `n`. -/
theorem affineSpace_point_height {K : Type*} [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := m))
    simpa using h
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let Q := m.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hm : Q.height = m.height := e.height_map m
    rw [← hm, Polynomial.height_eq_height_add_one p Q, ih p, Nat.cast_succ]

/-- An integral Noether normalization gives both the dimension and the
height of each closed point of the affine domain. -/
theorem dimension_of_normalization {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal]
    (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral) :
    (m.height : WithBot ℕ∞) = ringKrullDim A ∧ ringKrullDim A = n := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) K))
  let p := m.under R
  have : p.IsMaximal := Ideal.IsMaximal.under R m
  have hheight : (n : ℕ∞) ≤ m.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m, affineSpace_point_height n p]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro P Q hPQ
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  have hR : ringKrullDim R = n := by simp [R]
  rw [hR] at hdim
  have low : (n : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hheight
  have high : (m.height : WithBot ℕ∞) ≤ ringKrullDim A :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  exact ⟨le_antisymm high (hdim.trans low), le_antisymm hdim (low.trans high)⟩

/-- Closed points of an affine domain all have the full Krull dimension.
Noether normalization gives a finite polynomial subring; going down lifts
the full chain at the contracted closed point. -/
theorem affineDomain_point_height {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  exact (dimension_of_normalization m n g hinj hint).1

end OAI.NumberTheory.Transcendence.AffineDimension

/-- Krull dimension via transcendence degree. -/
theorem Algebra.FiniteType.ringKrullDim_eq_trdeg
    (k A : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = (Algebra.trdeg k A).toENat := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  rw [(OAI.NumberTheory.Transcendence.AffineDimension.dimension_of_normalization m n g hinj hint).2]
  let R := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have e := lift_trdeg_add_eq k R A
  rw [trdeg_eq_zero (R := R), MvPolynomial.trdeg_of_isDomain] at e
  have h := congrArg Cardinal.toENat e
  simp at h
  simp [← h]

theorem isolated_maximal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsJacobsonRing A] {J p : Ideal A}
    (h : p ∈ J.minimalPrimes) :
    ∃ m : Ideal A, m.IsMaximal ∧ p ≤ m ∧
      ∀ q : Ideal A, q.IsPrime → J ≤ q → q ≤ m → p ≤ q := by
  have hf := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).sdiff (t := {p})
  let I := hf.toFinset.prod id
  have hIp : ¬ I ≤ p.jacobson := by
    rw [IsJacobsonRing.out' _ h.1.1.isRadical]
    intro hle
    obtain ⟨q,hq,hqp⟩ := h.1.1.prod_le.mp hle
    rw [hf.mem_toFinset] at hq
    exact hq.2 (le_antisymm hqp (h.2 hq.1.1 hqp))
  rw [Ideal.jacobson, le_sInf_iff] at hIp
  push Not at hIp
  obtain ⟨m, ⟨hpm,hm⟩, hIm⟩ := hIp
  refine ⟨m, hm, hpm, fun q hq hJq hqm => ?_⟩
  obtain ⟨p',hp',hle⟩ := Ideal.exists_minimalPrimes_le hJq
  by_cases eq : p' = p
  · exact eq ▸ hle
  · exact (hIm (hm.isPrime.prod_le.mpr
      ⟨p', hf.mem_toFinset.mpr ⟨hp',eq⟩, hle.trans hqm⟩)).elim

/-- Altitude via isolated specialization to a maximal ideal. -/
theorem PrimeSpectrum.height_add_coheight_eq_of_jacobson
    {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (he : ∀ m : Ideal A, m.IsMaximal → (m.height : WithBot ℕ∞) = ringKrullDim A)
    (p : PrimeSpectrum A) :
    ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) = ringKrullDim A := by
  apply le_antisymm
  · have : Nonempty (PrimeSpectrum A) := ⟨p⟩
    rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
    exact le_iSup (fun q : PrimeSpectrum A => Order.height q + Order.coheight q) p
  obtain ⟨s,hp,hs⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing p.asIdeal
  let J := Ideal.span (s : Set A)
  obtain ⟨m,hm,hpm,iso⟩ := isolated_maximal hp
  rw [← he m hm, WithBot.coe_le_coe, add_comm]
  have hJm : J ≤ m := hp.le.trans hpm
  let q := Ideal.Quotient.mk J
  let z : PrimeSpectrum (A ⧸ J) := ⟨m.map q, Ideal.isPrime_map_quotientMk_of_isPrime hJm⟩
  have hd : m.height ≤ Order.height z + Order.height p := by
    rw [← z.height_eq_orderHeight, ← p.height_eq_orderHeight, ← hs]
    simpa using Ideal.height_le_height_add_encard_of_subset (p := m)
      (s : Set A) (Ideal.span_le.mp hJm)
  refine hd.trans (add_le_add_left ?_ _)
  rw [← WithBot.coe_le_coe, Order.height_eq_krullDim_Iic, Order.coheight_eq_krullDim_Ici]
  have hz : Ideal.comap q z.asIdeal = m := by
    rw [show z.asIdeal = _ from rfl, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    apply sup_eq_left.mpr
    exact fun x hx => hJm (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  let φ (w : Set.Iic z) : Set.Ici p :=
    ⟨comap q w, by
      refine iso _ (comap q w).isPrime ?_ ?_
      · intro x hx
        change q x ∈ w.val.asIdeal
        rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact Ideal.zero_mem _
      · exact le_trans (Ideal.comap_mono w.property) hz.le⟩
  apply Order.krullDim_le_of_strictMono φ
  intro w w' hw
  change Ideal.comap q _ < Ideal.comap q _
  simp only [lt_iff_le_not_ge, Ideal.comap_le_comap_iff_of_surjective q
    Ideal.Quotient.mk_surjective]
  exact lt_iff_le_not_ge.mp hw

theorem Algebra.FiniteType.height_add_coheight_eq
    (k : Type*) [Field k] {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    (p : PrimeSpectrum A) :
    ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) = ringKrullDim A :=
  have := Algebra.FiniteType.isNoetherianRing k A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  PrimeSpectrum.height_add_coheight_eq_of_jacobson
    (fun m _ => OAI.NumberTheory.Transcendence.AffineDimension.affineDomain_point_height (K := k) m) p

lemma Algebra.FiniteType.ringKrullDim_lt_top
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [h : Algebra.FiniteType k A] :
    ringKrullDim A < ⊤ := by
  obtain ⟨n,f,hf⟩ := iff_quotient_mvPolynomial''.mp h
  refine lt_of_le_of_lt (ringKrullDim_le_of_surjective f.toRingHom hf) ?_
  simp
  exact WithBot.coe_lt_coe.mpr (show (n : ℕ∞) < ⊤ by simp)
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RegularSmooth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smoothness, dimension and regularity over fields

For essentially finite type local rings over a field: formally smooth
implies regular; converse if residual extension formally smooth, e.g.
over a perfect field. Also `rdim = d + t`, with d the Krull dimension
and t the residual transcendence degree.
-/

section
noncomputable section

open IsLocalRing

lemma Algebra.EssFiniteType.exists_local_presentation (R A : Type*) [CommRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] [e : Algebra.EssFiniteType R A] :
    ∃ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) R)) (_ : p.IsPrime)
      (g : Localization.AtPrime p →ₐ[R] A), Function.Surjective g := by
  obtain ⟨T,M,ft,loc⟩ := (Algebra.essFiniteType_iff_exists_subalgebra _ _).mp e
  obtain ⟨n,h,sur⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ft
  let f := T.val.comp h
  let p := (maximalIdeal A).comap f
  have hf (z : p.primeCompl) : IsUnit (f z) :=
    of_not_not z.property
  let g : Localization.AtPrime p →ₐ[R] A := IsLocalization.liftAlgHom hf
  refine ⟨n,p,inferInstance,g,fun a => ?_⟩
  obtain ⟨⟨b,s⟩,e⟩ := IsLocalization.surj M a
  obtain ⟨x,rfl⟩ := sur b
  obtain ⟨y,hy⟩ := sur s
  have hu : IsUnit (f y) := by
    rw [AlgHom.comp_apply,hy]
    exact IsLocalization.map_units A s
  let z : p.primeCompl := ⟨y,not_not_intro hu⟩
  refine ⟨IsLocalization.mk' _ x z, (IsLocalization.lift_mk'_spec
    (g := f.toRingHom) hf x _ z).mpr ?_⟩
  change f x = f y * a
  rw [mul_comm, AlgHom.comp_apply (p := y), hy]
  exact e.symm
end
end
end


