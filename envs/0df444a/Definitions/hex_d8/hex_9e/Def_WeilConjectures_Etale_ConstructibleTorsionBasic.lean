-- Prove2me | Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
-- name    : WeilConjectures_Etale_ConstructibleTorsionBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:27:10.205598+00:00
-- url     : https://prove2.me/theorems/d89e9ae6-8350-4a97-9892-b37cd682d820
-- title:
--   Constructible torsion étale sheaves: constant sheaves are finite locally constant, sums, filteredness, open-closed stratification
-- statement:
--   Constructible torsion sheaves are as in `IsConstructibleTorsion`.
--   - The constant sheaf with finite value $M$ is finite locally constant, through its one-chart presentation (`constantPresentation`).
--   - A direct sum of two constructible torsion sheaves is constructible torsion; the inclusion of constructible torsion sheaves into abelian sheaves is additive and preserves finite colimits (instances `additive_constructibleι`, `preservesFiniteColimits_constructibleι`).
--   - For every abelian sheaf $F$ on $X_{\mathrm{et}}$, the category of maps $G\to F$ with $G$ constructible torsion is filtered (instance `isFiltered_constructibleOver`).
--   - For an open $V\subseteq X$: the reduced closed complement $X\setminus V$ with its closed immersion, whose image is $X\setminus V$; its fibre product with $V$ over $X$ is empty (instance `isEmpty_pullback_ι_complι`); for $X$ quasi-separated and $V$ quasi-compact, the two-strata constructible stratification $X=V\sqcup(X\setminus V)$.
-- source:
--   Auxiliary statement of this formalization (standard étale cohomology (constructible sheaves), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_42.hex_9d.Def_FiniteFields_Etale_FiniteConstantMorphism
import Definitions.hex_e2.hex_e2.Def_FiniteFields_Etale_FiniteEtaleRefinement
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructible torsion étale sheaves: constant sheaves are finite locally constant, sums, filteredness, open-closed stratification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- The one-chart (identity) finite locally constant presentation of the constant sheaf with finite value `M`. -/
def constantPresentation (X : Scheme.{u}) (M : Ab.{u + 1}) [Finite (ToType M)] :
    FiniteLocallyConstantPresentation
      ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj M) := by
  let cover := Scheme.coverOfIsIso (P := @AlgebraicGeometry.Etale) (𝟙 X)
  letI : X.Over X := ⟨𝟙 X⟩
  let ov : cover.Over X := by
    letI (j : cover.I₀) : (cover.X j).Over X := ⟨cover.f j⟩
    exact { isOver_map := fun _ => { comp_over := rfl } }
  exact ⟨cover, ov, (by let := ov; exact fun j => cover.map_prop j), fun _ => M,
    fun _ => inferInstance, fun j => (smallEtalePullbackConstantIso (cover.f j)).app M⟩

theorem isFiniteLocallyConstant_constant (X : Scheme.{u}) (M : Ab.{u + 1})
    [Finite (ToType M)] :
    IsFiniteLocallyConstant ((constantSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).obj M) :=
  ⟨constantPresentation X M⟩

variable {X : Scheme.{u}}

theorem isConstructibleTorsion_biprod {F G : SmallEtaleAbelianSheaf X}
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion (F ⊞ G) := by
  let K : ShortComplex (SmallEtaleAbelianSheaf X) :=
    ShortComplex.mk (biprod.inl : F ⟶ F ⊞ G) (biprod.snd : F ⊞ G ⟶ G) (by simp)
  have hK : K.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact
  exact isConstructibleTorsion_extension K hK hF hG

/-- The inclusion of constructible torsion sheaves into abelian sheaves on the small étale site. -/
abbrev constructibleι (X : Scheme.{u}) :
    ConstructibleTorsionSheaf X ⥤ SmallEtaleAbelianSheaf X :=
  ObjectProperty.ι _

instance additive_constructibleι (X : Scheme.{u}) : (constructibleι X).Additive := by
  dsimp [constructibleι]; infer_instance

instance preservesFiniteColimits_constructibleι (X : Scheme.{u}) : PreservesFiniteColimits (constructibleι X) := by
  have : ∀ {A B : ConstructibleTorsionSheaf X} (f : A ⟶ B),
      PreservesColimit (parallelPair f 0) (constructibleι X) :=
    fun f ↦ ObjectProperty.preservesCokernels_ι _ f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- For every abelian sheaf `F`, the category of maps `G ⟶ F` from constructible torsion sheaves is filtered. -/
instance isFiltered_constructibleOver (F : SmallEtaleAbelianSheaf X) :
    IsFiltered (CostructuredArrow (constructibleι X) F) :=
  have : RepresentablyCoflat (constructibleι X) :=
    coflat_of_preservesFiniteColimits (constructibleι X)
  RepresentablyCoflat.filtered F

variable (V : X.Opens)

/-- The closed complement of an open subset. -/
def complClosed : TopologicalSpace.Closeds X := ⟨(V : Set X)ᶜ, V.isOpen.isClosed_compl⟩

/-- The reduced closed subscheme complementary to the open `V`. -/
abbrev complScheme : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal (complClosed V)).subscheme

/-- The closed immersion of the complement of `V`. -/
abbrev complι : complScheme V ⟶ X :=
  (Scheme.IdealSheafData.vanishingIdeal (complClosed V)).subschemeι

lemma range_complι : Set.range (complι V) = (V : Set X)ᶜ := by
  rw [Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

instance isEmpty_pullback_ι_complι : IsEmpty ↑(pullback V.ι (complι V)) := by
  refine ⟨fun p ↦ ?_⟩
  have h₁ : complι V (pullback.snd V.ι (complι V) p) ∈ (V : Set X)ᶜ := by
    rw [← range_complι V]; exact ⟨_, rfl⟩
  apply h₁
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  exact (Scheme.Opens.range_ι V).subset ⟨_, rfl⟩

variable [QuasiSeparatedSpace X]

/-- The constructible stratification `X = V ⊔ Vᶜ`, for `V` quasi-compact open in a quasi-separated `X`. -/
def openComplStratification (hV : IsCompact (V : Set X)) :
    ConstructibleEtaleStratification X where
  ι := ULift.{u} Bool
  stratum b := if b.down then V.toScheme else complScheme V
  map b := match b with
    | ⟨true⟩ => V.ι
    | ⟨false⟩ => complι V
  map_isImmersion b := by
    rcases b with ⟨_ | _⟩ <;> dsimp <;> infer_instance
  range_constructible' b := by
    have hc : IsConstructible (V : Set X) :=
      (hV.isRetrocompact V.isOpen).isConstructible V.isOpen
    rcases b with ⟨_ | _⟩
    · change IsConstructible (Set.range (complι V))
      rw [range_complι]; exact hc.compl
    · change IsConstructible (Set.range V.ι)
      rw [Scheme.Opens.range_ι]; exact hc
  pairwise_disjoint' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    have hab' : a ≠ b := fun h ↦ hab (by rw [h])
    rcases a with _ | _ <;> rcases b with _ | _
    · exact absurd rfl hab'
    · change Disjoint (Set.range (complι V)) (Set.range V.ι)
      rw [range_complι, Scheme.Opens.range_ι]; exact disjoint_compl_left
    · change Disjoint (Set.range V.ι) (Set.range (complι V))
      rw [range_complι, Scheme.Opens.range_ι]; exact disjoint_compl_right
    · exact absurd rfl hab'
  iUnion_range' := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ (V : Set X)
    · refine ⟨⟨true⟩, ?_⟩
      change x ∈ Set.range V.ι
      rw [Scheme.Opens.range_ι]; exact hx
    · refine ⟨⟨false⟩, ?_⟩
      change x ∈ Set.range (complι V)
      rw [range_complι]; exact hx

end WeilConjectures.Etale


