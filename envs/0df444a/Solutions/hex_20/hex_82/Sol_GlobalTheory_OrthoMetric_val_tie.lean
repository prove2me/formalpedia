-- Prove2me | solution 1 for GlobalTheory.OrthoMetric.val_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:15:30.383014+00:00
-- url     : https://prove2.me/submissions/55dd1437-91d2-4852-b2ca-01da9ebceebd

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_29.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ImDiagEqTrace
import Definitions.hex_73.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniformisationOfComplexConjugateKeyDatum
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_17.hex_5b.Thm_P2M_GlobalTheory_ComplexPointsGroup_valAt__appLE_86929644a546
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.OrthoMetric
open GlobalTheory.ArchMetricCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.OrthoMetric
theorem _root_.solution {y : Sp ℂ ⟶ Xo.X} {t' : SAB H (Sp ℂ)} (m : SABMap t' Xo.univ.t y) {th : LB.Sec t'.PP.L}
    {s : LB.Sec (PPx y)} (ht : SecTie m th s) :
    ∃ w : LB.Iso t'.PP.L (Xo.univ.t.PP.L.pull m.φ), RigIso m w ∧
      ∀ (p : Sp ℂ ⟶ t'.G.left), p ≫ t'.G.hom = 𝟙 _ → ∃ pt : Sp ℂ ⟶ Gx y, pt ≫ gxFst y = p ≫ m.φ ∧
        pt ≫ gxSnd y = 𝟙 _ ∧ ∀ j i, ⊤ ≤ p ⁻¹ᵁ ((Xo.univ.t.PP.L.pull m.φ).U (fun _ => j) ⊓ t'.PP.L.U i) →
          valAt' pt ((PPx y).U fun _ => j) (s.f fun _ => j) =
            valAt' p ((Xo.univ.t.PP.L.pull m.φ).U (fun _ => j) ⊓ t'.PP.L.U i) (w.s (fun _ => j, i)).val *
              valAt' p (t'.PP.L.U i) (th.f i) := by
  obtain ⟨w, s1, hw, hm, hs⟩ := ht
  let k : t'.G.left ⟶ Gx y := pullback.lift (f := y) (g := Xo.univ.t.G.hom) t'.G.hom m.φ m.cart.1.w.symm
  have k₁ : k ≫ gxFst y = m.φ := pullback.lift_snd _ _ _
  have k₂ : k ≫ gxSnd y = t'.G.hom := pullback.lift_fst _ _ _
  refine ⟨w, hw, fun p hp => ⟨p ≫ k, by rw [Category.assoc, k₁], by rw [Category.assoc, k₂, hp], fun j i hz => ?_⟩⟩
  have le : (Xo.univ.t.PP.L.pull m.φ).U (fun _ => j) ≤ k ⁻¹ᵁ (PPx y).U (fun _ => j) := fun q hq =>
    Set.mem_iInter.2 fun _ => by
      have := mem_pull.1 hq
      rw [← k₁] at this
      exact this
  have e := congrArg (valAt' p _) (hm (fun _ => j) i)
  rw [valAt'_map _ _ _ hz, valAt'_mul, valAt'_map _ _ _ hz, hs k k₁ k₂ _ le,
    valAt'_appLE _ _ _ _ _ _ (top_le_preimage_mono _ inf_le_left hz)] at e
  exact e
end GlobalTheory.OrthoMetric
