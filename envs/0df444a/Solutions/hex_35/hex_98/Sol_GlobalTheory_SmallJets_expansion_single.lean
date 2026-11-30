-- Prove2me | solution 1 for GlobalTheory.SmallJets.expansion_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:54.569972+00:00
-- url     : https://prove2.me/submissions/eddeded6-55f2-49ff-945f-4612a43a0c8c

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Theorems.hex_09.hex_d5.Thm_GlobalTheory_secIsMul_gs
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
open Chart ChartBaseChange
namespace GlobalTheory.SmallJets
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] (U : UnifPre I D A G) (e q : ℕ) (σ : H0 U.LG.L q) (f : ∀ α, D.toPre.SecB q α)
    (hE : U.ExpandsAt e q σ f) {ϖ : R} (hϖ : ϖ ∈ I ^ (e + 1)) (χ : D.toPre.X)
    (hf : ∀ α, α ≠ χ → ∃ f' : D.toPre.SecB q α, SecIsMul D.toPre.P.A.hom ϖ (f α) f') {Z : Scheme.{0}}
    (p : Z ⟶ (thickObj R I e G).left) (z : Z) {J} (hJ : Good D.toPre.P.L z J) (jL : U.LG.L.ι)
    (hL : fGl I G e (p z) ∈ U.LG.L.U jL) :
    (wv U e p z (J (p ≫ pGl U e)) jL ^ q).val * sv U q σ (p ≫ fGl I G e) z jL =
      sval (f χ) (p ≫ pGl U e) z J * (val (tG U e χ) p z J).val := by
  obtain ⟨S, hS⟩ := expandsAt_val U e q σ f hE
  obtain ⟨h₀, h₁⟩ := hS _ p z J hJ
  have hc : pGl U e ≫ D.toPre.P.A.hom = (thickObj R I e G).hom ≫
      Geo.Tor.spMap (Ideal.Quotient.mk (I ^ (e + 1))) := Over.w (U.gt e).pG
  have h0 : cst ((p ≫ pGl U e) ≫ D.toPre.P.A.hom) z ϖ = 0 := by
    rw [Category.assoc, hc, ← Category.assoc, cst_comp, Ideal.Quotient.eq_zero_iff_mem.2 hϖ, cst, map_zero]
    exact gs_zero _ _ _ trivial
  refine (h₁ jL hL).trans (Finset.sum_eq_single χ (fun α _ hα => ?_) fun hχ => by rw [h₀ χ hχ, zero_mul])
  obtain ⟨f', hf'⟩ := hf α hα
  have : sval (f α) (p ≫ pGl U e) z J = 0 :=
    (secIsMul_gs hf' (p ≫ pGl U e) z _ (hJ.mem _ _)).trans (by rw [h0, zero_mul])
  rw [this, zero_mul]
end GlobalTheory.SmallJets
