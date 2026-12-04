-- Prove2me | solution 1 for GlobalTheory.Discrepancy.DivOver.exists_isAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:23:50.651488+00:00
-- url     : https://prove2.me/submissions/a698cf9f-37e4-49e6-b4d5-5411bccca354

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh
open GlobalTheory GlobalTheory.Discrepancy
variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
attribute [instance] DivOver.dvr
open GlobalTheory.Discrepancy.DivOver
variable {p : X ⟶ Sp k} {E : DivOver p} {n : ℕ} {x z : X}
variable (p)
namespace GlobalTheory.Discrepancy.DivOver
theorem _root_.solution [LocallyOfFiniteType p] (z : X)
    [IsDiscreteValuationRing (X.presheaf.stalk z)] : ∃ E : DivOver p, E.IsAt z := by
  let V : ValuationSubring X.functionField :=
    { (algebraMap (X.presheaf.stalk z) X.functionField).range with
      mem_or_inv_mem' := ValuationRing.isInteger_or_isInteger (X.presheaf.stalk z) }
  let e : X.presheaf.stalk z ≃+* V := RingEquiv.ofBijective
    (algebraMap (X.presheaf.stalk z) X.functionField).rangeRestrict
    ⟨fun _ _ e => IsFractionRing.injective _ X.functionField (congrArg Subtype.val e),
      RingHom.rangeRestrict_surjective _⟩
  obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  have hc (a : k) : algebraMap _ X.functionField (X.presheaf.germ U z hz (algX p U a)) =
      Cartier.constFn p a :=
    (algebraMap_germ hz _).trans (RingHom.congr_fun (fnOf_comp_algX p U _) a)
  refine ⟨⟨V, fun a => ⟨_, hc a⟩,
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e, ?_⟩, fun _ => Iff.rfl⟩
  have h1 : (algX p U).FiniteType :=
    (p.finiteType_appLE (isAffineOpen_top _) hU _).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)
  have h2 : (X.presheaf.germ U z hz).hom.EssFiniteType :=
    letI := X.presheaf.algebra_section_stalk (⟨z, hz⟩ : U)
    haveI := hU.isLocalization_stalk ⟨z, hz⟩
    Algebra.EssFiniteType.of_isLocalization (X.presheaf.stalk z)
      (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
  have h3 := (h1.essFiniteType.comp h2).comp
    (RingHom.FiniteType.of_surjective e.toRingHom e.surjective).essFiniteType
  convert h3 using 1
  exact RingHom.ext fun a => Subtype.ext (hc a).symm
end GlobalTheory.Discrepancy.DivOver
