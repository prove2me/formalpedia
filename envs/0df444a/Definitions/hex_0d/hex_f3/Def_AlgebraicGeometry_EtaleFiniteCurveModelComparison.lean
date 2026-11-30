-- Prove2me | Definitions.hex_0d.hex_f3.Def_AlgebraicGeometry_EtaleFiniteCurveModelComparison
-- name    : AlgebraicGeometry_EtaleFiniteCurveModelComparison
-- status  : Definition
-- author  : @tomasz
-- created : 2026-11-28T11:09:14.115327+00:00
-- url     : https://prove2.me/theorems/0df36bff-0f65-5ebb-9b74-d54a35a951ca
-- title:
--   Étale cohomology comparison on a finite model of an integral curve
-- statement:
--   Over an algebraically closed field, canonical constant-coefficient comparison transfers from a finite model of a proper integral curve that is an isomorphism on a nonempty open.
-- source:
--   Stacks Project, Section 59.83, https://stacks.math.columbia.edu/tag/03SB.

import Definitions.hex_bf.hex_25.Def_AlgebraicGeometry_EtaleClosedCoverComparison
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Theorems.hex_69.hex_e5.Thm_AlgebraicGeometry_Scheme_exists_finite_coproduct_strictlyHenselian_of_finite
import Theorems.hex_de.hex_fc.Thm_AlgebraicGeometry_Scheme_isIso_etale_restrictGlobalSections_of_separably_closed_field_extension

noncomputable section

section

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponEtaleClosedPushforward (pushforward isZero_stalk_pushforward_of_not_mem_range)
open PhilipponEtaleGeometricStalks
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponEtaleStalkPullback


namespace PhilipponEtaleClosedRestrictionSequence

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

private abbrev η (F : Ab X) := (pullbackAdjunction i).unit.app F

/-- The kernel of restriction to a closed subscheme and the closed direct
image of that restriction form a short exact sequence with the original sheaf. -/
def restrictionSequence (F : Ab X) : ShortComplex (Ab X) :=
  ShortComplex.mk (kernel.ι (η i F)) (η i F) (kernel.condition (η i F))

theorem restrictionSequence_shortExact (F : Ab X) : (restrictionSequence i F).ShortExact := by
  exact
    { exact := ShortComplex.exact_kernel (η i F)
      mono_f := inferInstanceAs (Mono (kernel.ι (η i F)))
      epi_g := unit_epi_of_isClosedImmersion i F }

/-- Restriction to a closed subscheme is natural in the coefficient sheaf. -/
def restrictionSequenceMap {F G : Ab X} (a : F ⟶ G) :
    restrictionSequence i F ⟶ restrictionSequence i G where
  τ₁ := kernel.map (η i F) (η i G) a _ ((pullbackAdjunction i).unit.naturality a).symm
  τ₂ := a
  τ₃ := (pullbackSheaves i ⋙ pushforward i).map a
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := (pullbackAdjunction i).unit.naturality a

private abbrev stalk {K : Type u} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ X) :=
  (Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u})

/-- The restriction kernel agrees with the original sheaf away from the closed subscheme. -/
theorem isIso_stalk_kernelInclusion {K : Type u} [Field K] [IsSepClosed K]
    (s : Spec (.of K) ⟶ X) (hs : s default ∉ Set.range i) (F : Ab X) :
    IsIso ((stalk s).map (restrictionSequence i F).f) := by
  let T := stalk s
  have hz := isZero_stalk_pushforward_of_not_mem_range i s hs ((pullbackSheaves i).obj F)
  change IsIso (T.map (kernel.ι (η i F)))
  rw [← kernelComparison_comp_ι]
  let : IsIso (kernel.ι (T.map (η i F))) := kernel.ι_of_zero (hz.eq_of_tgt _ _)
  infer_instance

/-- The restriction kernel vanishes at every geometric point on the closed subscheme. -/
theorem isZero_stalk_kernel {K : Type u} [Field K] [IsSepClosed K]
    (s : Spec (.of K) ⟶ X) (hs : s default ∈ Set.range i) (F : Ab X) :
    IsZero ((stalk s).obj (restrictionSequence i F).X₁) := by
  obtain ⟨r, hr⟩ := exists_point_lift_of_mem_range i s hs
  subst s
  let T := stalk (r ≫ i)
  let : IsIso (T.map (η i F)) := stalk_unit_isIso i r F
  exact (isZero_kernel_of_mono (T.map (η i F))).of_iso (asIso (kernelComparison (η i F) T))

/-- A map that is an isomorphism off the closed subscheme induces an
isomorphism on the two restriction kernels. -/
theorem isIso_restrictionSequenceMap_left {F G : Ab X} (a : F ⟶ G)
    (ha : ∀ x : X, x ∉ Set.range i → IsIso ((geometricPoint x).sheafFiber.map a)) :
    IsIso (restrictionSequenceMap i a).τ₁ := by
  let P := ObjectProperty.ofObj (fun x : X => geometricPoint x)
  have hP : P.IsConservativeFamilyOfPoints := Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X
  apply ((hP.jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff _).mpr
  intro Φ
  obtain ⟨x, hx⟩ := (ObjectProperty.ofObj_iff _ _).mp Φ.property
  rw [← hx]
  let T := stalk (geometricMap x)
  change IsIso (T.map (restrictionSequenceMap i a).τ₁)
  by_cases h : x ∈ Set.range i
  · have hs : geometricMap x default ∈ Set.range i := by simpa using h
    exact (isZero_stalk_kernel i (geometricMap x) hs F).isIso
      (isZero_stalk_kernel i (geometricMap x) hs G) _
  · have hs : geometricMap x default ∉ Set.range i := by simpa using h
    let : IsIso (T.map a) := ha x h
    let : IsIso (T.map (restrictionSequence i F).f) := isIso_stalk_kernelInclusion i _ hs F
    let : IsIso (T.map (restrictionSequence i G).f) := isIso_stalk_kernelInclusion i _ hs G
    let k := restrictionSequenceMap i a
    have hw : T.map (restrictionSequenceMap i a).τ₁ ≫ T.map (restrictionSequence i G).f =
        T.map (restrictionSequence i F).f ≫ T.map a := by
      change T.map k.τ₁ ≫ T.map (restrictionSequence i G).f =
        T.map (restrictionSequence i F).f ≫ T.map k.τ₂
      simpa only [T.map_comp] using congrArg T.map k.comm₁₂
    have he : T.map (restrictionSequenceMap i a).τ₁ =
        T.map (restrictionSequence i F).f ≫ T.map a ≫ inv (T.map (restrictionSequence i G).f) := by
      apply (cancel_mono (T.map (restrictionSequence i G).f)).mp
      rw [hw, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [he]
    infer_instance

/-- Agreement on the open complement suffices for agreement of the closed
restriction kernels. -/
theorem isIso_restrictionSequenceMap_left_of_open {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (hRange : Set.range j = (Set.range i)ᶜ)
    {F G : Ab X} (a : F ⟶ G) [IsIso ((pullbackSheaves j).map a)] :
    IsIso (restrictionSequenceMap i a).τ₁ := by
  apply isIso_restrictionSequenceMap_left
  intro x hx
  let s := geometricMap x
  have hs : Set.range s ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    have hz : z = default := Subsingleton.elim _ _
    change s z ∈ Set.range j
    rw [hz, hRange, show s default = x from geometricMap_apply x]
    exact hx
  let r := IsOpenImmersion.lift j s hs
  have hr : r ≫ j = s := IsOpenImmersion.lift_fac j s hs
  change IsIso ((Scheme.pointSmallEtale s).sheafFiber.map a)
  rw [← hr]
  exact (NatIso.isIso_map_iff (stalkPullbackIso j r) a).mp (by
    change IsIso ((Scheme.pointSmallEtale r).sheafFiber.map ((pullbackSheaves j).map a))
    infer_instance)

end PhilipponEtaleClosedRestrictionSequence

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite


namespace PhilipponEtaleSepClosedPoint

universe u
variable (K : Type u) [Field K] [IsSepClosed K]

private abbrev X := Spec (CommRingCat.of K)
private abbrev J := (X K).smallEtaleTopology
private abbrev T := Scheme.Etale.mk (𝟙 (X K))

private def terminalWitness : IsTerminal (T K) :=
  IsTerminal.isTerminalOfObj (Scheme.Etale.forget (X K)) _ Over.mkIdTerminal

/-- A covering family of the rational point contains an arrow with a section. -/
theorem covering_eq_top (S : Sieve (T K)) (hS : S ∈ J K (T K)) : S = ⊤ := by
  obtain ⟨U, hOver, hEtale, hle⟩ := (Scheme.mem_smallGrothendieckTopology (T K) S).mp hS
  let : U.Over (X K) := hOver
  let i := U.idx (default : X K)
  obtain ⟨z, hz⟩ := U.covers (default : X K)
  let V := (U.X i).asOverProp (X K) (hEtale i)
  let r : V ⟶ T K := (U.f i).asOverProp (X K)
  obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (U.f i) (𝟙 (X K)) z (by
    change U.f i z = (default : X K)
    exact hz)
  have hV : V.hom = r.left := by
    have hw := MorphismProperty.Over.w r
    change r.left ≫ 𝟙 (X K) = V.hom at hw
    exact hw.symm.trans (Category.comp_id r.left)
  let b : T K ⟶ V := MorphismProperty.Over.homMk l (by rw [hV]; exact hl) trivial
  have hb : b ≫ r = 𝟙 (T K) := MorphismProperty.Over.Hom.ext hl
  apply Sieve.id_mem_iff_eq_top.mp
  rw [← hb]
  exact S.downward_closed (hle _ _ ⟨i⟩) b

private theorem eq_of_equalizer_cover (P : (X K).Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (a b : P.obj (op (T K)))
    (h : Presheaf.equalizerSieve (F := P) a b ∈ J K (T K)) : a = b := by
  have hm := Sieve.id_mem_iff_eq_top.mpr (covering_eq_top K _ h)
  change P.map (𝟙 (T K)).op a = P.map (𝟙 (T K)).op b at hm
  rw [op_id, P.map_id] at hm
  exact hm

/-- All positive étale cohomology groups of a separably closed field vanish. -/
theorem subsingleton_cohomology_succ (F : Sheaf (J K) AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton (F.H (q + 1)) := by
  let e := PhilipponSheafCohomology.terminalComparison (J K) (terminalWitness K) F (q + 1)
  have h (a : F.H' (q + 1) (T K)) : a = 0 :=
    eq_of_equalizer_cover K _ a 0
      (PhilipponSheafCohomology.cohomologyClass_locally_zero (J K) q F (T K) a)
  exact ⟨fun a b => e.injective ((h (e a)).trans (h (e b)).symm)⟩


end PhilipponEtaleSepClosedPoint

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtaleGeometricStalks (geometricMap)
open PhilipponEtaleLocalRing (stalkRing)
open PhilipponEtaleStrictHenselization (toBase)


namespace PhilipponEtaleFiniteCohomology

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

/-- A finite morphism identifies the cohomology on its source with
cohomology of the direct image sheaf. -/
def cohomologyEquiv {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p] (F : Ab Y) (q : ℕ) :
    F.H q ≃+ ((pushforward p).obj F).H q := by
  let : PreservesFiniteColimits (pushforward p) := preservesFiniteColimits p
  exact AddEquiv.ofBijective (PhilipponEtaleCohomologyUnits.toDirectImage p F q)
    (PhilipponEtaleCohomologyUnits.bijective_toDirectImage p F q)

/-- A finite scheme over a separably closed field has no higher étale
cohomology, for arbitrary abelian coefficients. -/
theorem subsingleton_cohomology_succ {K : Type u} [Field K] [IsSepClosed K]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of K)) [IsFinite p] (F : Ab Y) (q : ℕ) :
    Subsingleton (F.H (q + 1)) := by
  let : Subsingleton (((pushforward p).obj F).H (q + 1)) :=
    PhilipponEtaleSepClosedPoint.subsingleton_cohomology_succ K
      ((pushforward p).obj F) q
  exact (cohomologyEquiv p F (q + 1)).injective.subsingleton

end PhilipponEtaleFiniteCohomology

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponEtaleClosedRestrictionSequence
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtalePrimeTorsionComparison (restrict)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)


namespace PhilipponEtaleFiniteBoundaryComparison

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

/-- With finite closed boundaries and degree-zero comparison, the full
comparison for a sheaf is equivalent to comparison for its restriction kernel. -/
theorem comparison_iff_on_complement_of_finiteBoundary
    {K L : Type u} [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]
    {X Z T W : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (a : T ⟶ X) (k : W ⟶ T) [IsClosedImmersion k] (b : W ⟶ Z) (h : IsPullback k b a i)
    (p : Z ⟶ Spec (.of K)) [IsFinite p] (p' : W ⟶ Spec (.of L)) [IsFinite p']
    (F : Ab X) (h₀ : ∀ G : Ab X, Function.Bijective (restrict a G 0)) :
    (∀ q, Function.Bijective (restrict a F q)) ↔
      ∀ q, Function.Bijective (restrict a (restrictionSequence i F).X₁ q) := by
  let S := restrictionSequence i F
  let M := pullbackSheaves a
  let hS := restrictionSequence_shortExact i F
  have h₃ (q : ℕ) : Function.Bijective (restrict a S.X₃ q) := by
    cases q with
    | zero => exact h₀ S.X₃
    | succ q =>
      let G := (pullbackSheaves i).obj F
      change Function.Bijective (restrict a ((pushforward i).obj G) (q + 1))
      apply (PhilipponEtaleFiniteCohomologyBaseChange.bijective_restrict_directImage_iff
        a i k b h G (q + 1)).mpr
      let : Subsingleton (G.H (q + 1)) :=
        PhilipponEtaleFiniteCohomology.subsingleton_cohomology_succ p G q
      let : Subsingleton (((pullbackSheaves b).obj G).H (q + 1)) :=
        PhilipponEtaleFiniteCohomology.subsingleton_cohomology_succ p' _ q
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  constructor
  · intro h₂ q
    unfold restrict at h₂ h₃ ⊢
    exact PhilipponExtComparison.comparison_bijective_of_shortExact_left M _ hS h₂ h₃ q
  · intro h₁ q
    unfold restrict at h₁ h₃ ⊢
    exact PhilipponExtComparison.comparison_bijective_of_shortExact M _ hS h₁ h₃ q

/-- Under algebraically closed field extension, removing a finite closed
boundary from the coefficients preserves the comparison problem. -/
theorem fieldExtension_comparison_iff_on_complement
    {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E]
    (φ : K →+* E) {X Z T W : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) [IsProper r] (j : T ⟶ Spec (.of E))
    (a : T ⟶ X) (hField : IsPullback j a (Spec.map (CommRingCat.ofHom φ)) r)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ r)]
    (k : W ⟶ T) [IsClosedImmersion k] (b : W ⟶ Z) (h : IsPullback k b a i) (F : Ab X) :
    (∀ q, Function.Bijective (restrict a F q)) ↔
      ∀ q, Function.Bijective (restrict a (restrictionSequence i F).X₁ q) := by
  have hW : IsPullback (k ≫ j) b (Spec.map (CommRingCat.ofHom φ)) (i ≫ r) :=
    (h.flip.paste_vert hField.flip).flip
  let : IsFinite (k ≫ j) := MorphismProperty.of_isPullback hW.flip inferInstance
  exact comparison_iff_on_complement_of_finiteBoundary i a k b h (i ≫ r) (k ≫ j) F
    (fun G => PhilipponEtalePrimeTorsionComparison.bijective_restrict_zero a G
      (AlgebraicGeometry.Scheme.isIso_etale_restrictGlobalSections_of_separably_closed_field_extension K E φ r j a hField G))

/-- For algebraically closed field extensions, an isomorphism of coefficients
away from a finite closed boundary transfers the comparison in every degree. -/
theorem fieldExtension_comparison_iff_of_iso_off_boundary
    {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E]
    (φ : K →+* E) {X Z T W U : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) [IsProper r] (j : T ⟶ Spec (.of E))
    (a : T ⟶ X) (hField : IsPullback j a (Spec.map (CommRingCat.ofHom φ)) r)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ r)]
    (k : W ⟶ T) [IsClosedImmersion k] (b : W ⟶ Z) (h : IsPullback k b a i)
    (o : U ⟶ X) [IsOpenImmersion o] (hRange : Set.range o = (Set.range i)ᶜ)
    {F G : Ab X} (c : F ⟶ G) [IsIso ((pullbackSheaves o).map c)] :
    (∀ q, Function.Bijective (restrict a F q)) ↔
      ∀ q, Function.Bijective (restrict a G q) := by
  let m := (restrictionSequenceMap i c).τ₁
  let : IsIso m := isIso_restrictionSequenceMap_left_of_open i o hRange c
  have transfer : (∀ q, Function.Bijective (restrict a (restrictionSequence i F).X₁ q)) ↔
      ∀ q, Function.Bijective (restrict a (restrictionSequence i G).X₁ q) := by
    constructor
    · exact fun hF q => PhilipponEtaleComparisonRetract.bijective_restrict_of_retract
        a (inv m) m (IsIso.inv_hom_id m) q (hF q)
    · exact fun hG q => PhilipponEtaleComparisonRetract.bijective_restrict_of_retract
        a m (inv m) (IsIso.hom_inv_id m) q (hG q)
  exact (fieldExtension_comparison_iff_on_complement φ r j a hField i k b h F).trans
    (transfer.trans (fieldExtension_comparison_iff_on_complement φ r j a hField i k b h G).symm)

end PhilipponEtaleFiniteBoundaryComparison

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace PhilipponEtaleCurveBoundary

universe u

/-- A proper closed subscheme of an integral scheme of dimension at most
one has dimension at most zero. -/
theorem dimension_le_zero_of_closedImmersion {X Z : Scheme.{u}} [IsIntegral X]
    (i : Z ⟶ X) [IsClosedImmersion i] (hdim : topologicalKrullDim X ≤ 1)
    (hi : Set.range i ≠ Set.univ) : topologicalKrullDim Z ≤ 0 := by
  refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun A B hAB => ?_
  by_contra hBA
  let a := IrreducibleCloseds.map i i.continuous A
  let b := IrreducibleCloseds.map i i.continuous B
  have hab : a < b := IrreducibleCloseds.map_strictMono_of_isInducing
    i.isClosedEmbedding.isInducing (lt_of_le_not_ge hAB hBA)
  let all : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hb : b < all := by
    apply lt_of_le_of_ne (show b ≤ all from Set.subset_univ _)
    intro hTop
    have hr : (b : Set X) ⊆ Set.range i :=
      closure_minimal (Set.image_subset_range i _) i.isClosedMap.isClosed_range
    rw [hTop] at hr
    change Set.univ ⊆ Set.range i at hr
    exact hi (Set.eq_univ_of_univ_subset hr)
  let start : LTSeries (IrreducibleCloseds X) := RelSeries.singleton _ a
  let series : LTSeries (IrreducibleCloseds X) := (start.snoc b hab).snoc all hb
  have h := (LTSeries.length_le_krullDim series).trans hdim
  norm_num [series, start] at h

/-- A proper scheme of dimension at most zero over a field is finite. -/
theorem isFinite_of_dimension_le_zero {K : Type u} [Field K] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) [IsProper r] (hdim : topologicalKrullDim X ≤ 0) : IsFinite r := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian r
  let : IsArtinianScheme X :=
    { toIsLocallyArtinian := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace r }
  let : LocallyQuasiFinite r :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- The closed boundary of an integral proper curve is finite over the field. -/
theorem isFinite_of_closedImmersion {K : Type u} [Field K] {X Z : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of K)) [IsProper r] (i : Z ⟶ X) [IsClosedImmersion i]
    (hdim : topologicalKrullDim X ≤ 1) (hi : Set.range i ≠ Set.univ) : IsFinite (i ≫ r) :=
  isFinite_of_dimension_le_zero (i ≫ r) (dimension_le_zero_of_closedImmersion i hdim hi)

end PhilipponEtaleCurveBoundary

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponEtaleClosedPushforward
  (pushforward fullyFaithfulPushforward isZero_stalk_pushforward_of_not_mem_range)
open PhilipponEtaleGeometricStalks (geometricMap geometricPoint)
open PhilipponEtalePullbackSquareUnits (pullbackSquareIsoOver)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponEtaleStalkPullback
  (exists_point_lift_of_mem_range stalk_unit_isIso stalkPullbackIso)


namespace PhilipponEtaleClosedImmersionBaseChange

universe u

private abbrev Ab (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

/-- A sheaf with zero stalks off a closed subscheme is recovered by
restricting to the closed subscheme and taking the direct image. -/
theorem isIso_unit_of_support {X Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (F : Ab X)
    (hF : ∀ x : X, geometricMap x default ∉ Set.range f →
      IsZero ((geometricPoint x).sheafFiber.obj F)) :
    IsIso ((pullbackAdjunction f).unit.app F) := by
  let P := ObjectProperty.ofObj fun x : X => geometricPoint x
  have hP : P.IsConservativeFamilyOfPoints :=
    Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X
  let η := (pullbackAdjunction f).unit.app F
  apply ((hP.jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff η).mpr
  intro Φ
  have h := Φ.property
  change ObjectProperty.ofObj (fun x : X => geometricPoint x) Φ.obj at h
  obtain ⟨x, hx⟩ := (ObjectProperty.ofObj_iff _ _).mp h
  rw [← hx]
  by_cases hs : geometricMap x default ∈ Set.range f
  · obtain ⟨t, ht⟩ := exists_point_lift_of_mem_range f (geometricMap x) hs
    change IsIso ((Scheme.pointSmallEtale (geometricMap x)).sheafFiber.map η)
    rw [← ht]
    exact stalk_unit_isIso f t F
  · exact (hF x hs).isIso
      (isZero_stalk_pushforward_of_not_mem_range f (geometricMap x) hs
        ((pullbackSheaves f).obj F)) _


end PhilipponEtaleClosedImmersionBaseChange

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData
open PhilipponEtaleAcyclicCohomology (pullbackConstantIso)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtalePrimeTorsionComparison (restrict bijective_restrict_zero)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponEtalePullbackSquareUnits
  (pulledImageComparisonOver pulledImageComparison_unit pullbackSquareIsoOver restrictionBaseChangeOver)

namespace PhilipponEtaleFiniteModelFieldComparison

universe u

/-- In positive degree the comparison for a proper scheme of dimension at
most zero is bijective for every abelian coefficient sheaf. -/
theorem bijective_restrict_succ_of_dimension_le_zero
    {K E : Type u} [Field K] [IsSepClosed K] [Field E] [IsAlgClosed E]
    (φ : K →+* E) {X T : Scheme.{u}} (r : X ⟶ Spec (.of K)) [IsProper r]
    (hdim : topologicalKrullDim X ≤ 0) (s : T ⟶ Spec (.of E)) (a : T ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Function.Bijective (restrict a F (q + 1)) := by
  let : IsFinite r := PhilipponEtaleCurveBoundary.isFinite_of_dimension_le_zero r hdim
  let : IsFinite s := MorphismProperty.of_isPullback h.flip (inferInstance : IsFinite r)
  let : Subsingleton (F.H (q + 1)) := PhilipponEtaleFiniteCohomology.subsingleton_cohomology_succ r F q
  let : Subsingleton (((pullbackSheaves a).obj F).H (q + 1)) :=
    PhilipponEtaleFiniteCohomology.subsingleton_cohomology_succ s _ q
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩

private theorem bijective_restrict_iff_of_iso {X Y : Scheme.{u}} (a : Y ⟶ X)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    Function.Bijective (restrict a F q) ↔ Function.Bijective (restrict a G q) :=
  ⟨PhilipponEtaleComparisonRetract.bijective_restrict_of_retract a e.inv e.hom e.inv_hom_id q,
   PhilipponEtaleComparisonRetract.bijective_restrict_of_retract a e.hom e.inv e.hom_inv_id q⟩

private theorem isIso_unit_of_surjective_closedImmersion {X Y : Scheme.{u}}
    (i : Y ⟶ X) [IsClosedImmersion i] [Surjective i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((pullbackAdjunction i).unit.app F) :=
  PhilipponEtaleClosedImmersionBaseChange.isIso_unit_of_support i F
    (fun _ h => False.elim (h (i.surjective _)))

/-- A surjective closed immersion preserves the canonical comparison
problem for constant coefficients under any base change. -/
theorem bijective_restrict_constant_iff_of_surjective_closedImmersion
    {X T Y : Scheme.{u}} (a : T ⟶ X) (i : Y ⟶ X) [IsClosedImmersion i] [Surjective i]
    (M : AddCommGrpCat.{u}) (q : ℕ) :
    Function.Bijective (restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M) q) ↔
    Function.Bijective (restrict (pullback.snd a i)
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj M) q) := by
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M
  let c := (pullbackAdjunction i).unit.app F
  let : IsIso c := isIso_unit_of_surjective_closedImmersion i F
  let e := asIso c
  let e' := (pullbackConstantIso i).app M
  exact (bijective_restrict_iff_of_iso a e q).trans
    ((PhilipponEtaleFiniteCohomologyBaseChange.bijective_restrict_directImage_iff
      a i (pullback.fst a i) (pullback.snd a i) (IsPullback.of_hasPullback a i)
      ((pullbackSheaves i).obj F) q).trans (bijective_restrict_iff_of_iso (pullback.snd a i) e' q))

/-- The unit of a finite direct image becomes invertible on an open where
the finite map is an isomorphism. -/
theorem isIso_unit_on_open {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p]
    (U : X.Opens) [IsIso (p ∣_ U)] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((pullbackSheaves U.ι).map ((pullbackAdjunction p).unit.app F)) := by
  let j := p ∣_ U
  let b := (p ⁻¹ᵁ U).ι
  let h := isPullback_morphismRestrict p U
  let c := pulledImageComparisonOver U.ι p j b (j ≫ U.ι) rfl h.w.symm F
  let D := (pullbackSheaves p).obj F
  let δ := restrictionBaseChangeOver U.ι p j b (j ≫ U.ι) rfl h.w.symm D
  let e := pullbackSquareIsoOver U.ι p j b (j ≫ U.ι) rfl h.w.symm
  let : IsIso δ := PhilipponEtaleFiniteBaseChange.isIso_comparison U.ι p j b h D
  let : IsIso c := inferInstanceAs (IsIso (δ ≫ (pushforward j).map (e.inv.app F)))
  let : IsIso j := ‹IsIso (p ∣_ U)›
  have hu := pulledImageComparison_unit U.ι p j b (j ≫ U.ι) rfl h.w.symm F
  let : IsIso ((pullbackSheaves U.ι).map ((pullbackAdjunction p).unit.app F) ≫ c) :=
    hu.symm ▸ isIso_unit_of_surjective_closedImmersion j ((pullbackSheaves U.ι).obj F)
  exact IsIso.of_isIso_comp_right ((pullbackSheaves U.ι).map ((pullbackAdjunction p).unit.app F)) c

/-- Comparison on a finite model suffices if its coefficient map is an
isomorphism off a finite boundary. -/
theorem bijective_restrict_succ_of_finite_model
    {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E]
    (φ : K →+* E) {X T Z W U Y Y' : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) [IsProper r] (j : T ⟶ Spec (.of E))
    (a : T ⟶ X) (h : IsPullback j a (Spec.map (CommRingCat.ofHom φ)) r)
    (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ r)]
    (k : W ⟶ T) [IsClosedImmersion k] (b : W ⟶ Z) (hZ : IsPullback k b a i)
    (o : U ⟶ X) [IsOpenImmersion o] (hRange : Set.range o = (Set.range i)ᶜ)
    (p : Y ⟶ X) [IsFinite p] (p' : Y' ⟶ T) (a' : Y' ⟶ Y)
    (hY : IsPullback p' a' a p)
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    (c : F ⟶ (pushforward p).obj G) [IsIso ((pullbackSheaves o).map c)]
    (hG : ∀ q : ℕ, Function.Bijective (restrict a' G (q + 1))) (q : ℕ) :
    Function.Bijective (restrict a F (q + 1)) := by
  have hPush (n : ℕ) : Function.Bijective (restrict a ((pushforward p).obj G) n) := by
    cases n with
    | zero =>
      exact bijective_restrict_zero a _ (AlgebraicGeometry.Scheme.isIso_etale_restrictGlobalSections_of_separably_closed_field_extension K E
        φ r j a h ((pushforward p).obj G))
    | succ n =>
      exact (PhilipponEtaleFiniteCohomologyBaseChange.bijective_restrict_directImage_iff
        a p p' a' hY G (n + 1)).mpr (hG n)
  exact (PhilipponEtaleFiniteBoundaryComparison.fieldExtension_comparison_iff_of_iso_off_boundary
    φ r j a h i k b hZ o hRange c).mpr hPush (q + 1)

/-- A finite morphism that is an isomorphism outside a finite closed
subscheme transfers the constant-coefficient field-extension comparison. -/
theorem bijective_restrict_constant_succ_of_finite_model
    {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E]
    (φ : K →+* E) {X T Y Z : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) [IsProper r] (j : T ⟶ Spec (.of E))
    (a : T ⟶ X) (h : IsPullback j a (Spec.map (CommRingCat.ofHom φ)) r)
    (p : Y ⟶ X) [IsFinite p] (U : X.Opens) [IsIso (p ∣_ U)]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ r)]
    (hRange : Set.range U.ι = (Set.range i)ᶜ)
    (M : AddCommGrpCat.{u})
    (hM : ∀ q : ℕ, Function.Bijective (restrict (pullback.snd a p)
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj M) (q + 1)))
    (q : ℕ) : Function.Bijective (restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M) (q + 1)) := by
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M
  let e := (pullbackConstantIso p).app M
  let c := (pullbackAdjunction p).unit.app F
  let : IsIso ((pullbackSheaves U.ι).map c) := isIso_unit_on_open p U F
  refine bijective_restrict_succ_of_finite_model φ r j a h i (pullback.fst a i) (pullback.snd a i)
    (IsPullback.of_hasPullback a i) U.ι hRange p (pullback.fst a p) (pullback.snd a p)
    (IsPullback.of_hasPullback a p) c ?_ q
  intro n
  exact (bijective_restrict_iff_of_iso (pullback.snd a p) e (n + 1)).mpr (hM n)

/-- For integral proper curves the finite-model reduction only needs
the isomorphism on a nonempty open. -/
theorem bijective_restrict_constant_succ_of_finite_curve_model
    {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [IsAlgClosed E]
    (φ : K →+* E) {X T Y : Scheme.{u}} [IsIntegral X]
    (r : X ⟶ Spec (.of K)) [IsProper r] (j : T ⟶ Spec (.of E))
    (a : T ⟶ X) (h : IsPullback j a (Spec.map (CommRingCat.ofHom φ)) r)
    (hdim : topologicalKrullDim X ≤ 1) (p : Y ⟶ X) [IsFinite p]
    (U : X.Opens) (hne : Nonempty U) [IsIso (p ∣_ U)]
    (M : AddCommGrpCat.{u})
    (hM : ∀ q : ℕ, Function.Bijective (restrict (pullback.snd a p)
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj M) (q + 1)))
    (q : ℕ) : Function.Bijective (restrict a
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M) (q + 1)) := by
  let Z : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  let i := (vanishingIdeal Z).subschemeι
  have hi : Set.range i = (U : Set X)ᶜ := by
    change Set.range (vanishingIdeal Z).subschemeι = (Z : Set X)
    rw [range_subschemeι, coe_support_vanishingIdeal]
  have hproper : Set.range i ≠ Set.univ := by
    obtain ⟨x⟩ := hne
    intro h
    exact (show x.val ∈ (U : Set X)ᶜ from hi ▸ (h.symm ▸ Set.mem_univ x.val)) x.property
  let : IsFinite (i ≫ r) := PhilipponEtaleCurveBoundary.isFinite_of_closedImmersion r i hdim hproper
  exact bijective_restrict_constant_succ_of_finite_model φ r j a h p U i
    (by rw [hi, compl_compl, Scheme.Opens.range_ι]) M hM q

end PhilipponEtaleFiniteModelFieldComparison

end

end


