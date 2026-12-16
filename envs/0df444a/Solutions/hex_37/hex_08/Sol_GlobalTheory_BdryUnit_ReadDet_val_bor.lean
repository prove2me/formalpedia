-- Prove2me | solution 1 for GlobalTheory.BdryUnit.ReadDet.val_bor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:58:45.627385+00:00
-- url     : https://prove2.me/submissions/cf028e43-e12c-47f4-ada1-0535c474c7f6

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_ac.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactificationOpenOfClosed
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_a5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramePointCombinationMatrix
import Definitions.hex_7a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightRuleReadsNonvanishingDetSection
import Theorems.hex_ec.hex_91.Thm_GlobalTheory_BdryUnit_ReadDet_exists_matrix
import Theorems.hex_1a.hex_e4.Thm_GlobalTheory_BdryUnit_ReadDet_prod_flat
import Theorems.hex_51.hex_93.Thm_GlobalTheory_BdryUnit_ReadDet_isFrame_fr
import Theorems.hex_94.hex_da.Thm_GlobalTheory_BdryUnit_ReadDet_val_spec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_79.hex_12.Thm_GlobalTheory_CM_LieGlue_exists_matrix
import Theorems.hex_93.hex_94.Thm_GlobalTheory_DetExtendZero_IsExtValue_change
import Theorems.hex_7c.hex_40.Thm_GlobalTheory_FlatRow_eigStable
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_19.hex_a0.Thm_GlobalTheory_FrameFibre_exists_matrix
import Theorems.hex_3c.hex_30.Thm_GlobalTheory_FramePairGram_isComb_ofFrPt
import Theorems.hex_e4.hex_f4.Thm_GlobalTheory_FramePairGram_ofFrPt_v_eq
import Theorems.hex_0f.hex_d6.Thm_GlobalTheory_FramePairGram_ptF_eq_of_x_eq
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c8.hex_9d.Thm_GlobalTheory_IsLatticeEmb_exists_matrix
import Theorems.hex_fe.hex_ca.Thm_GlobalTheory_PerfectPairing_exists_matrix
import Theorems.hex_dc.hex_a6.Thm_GlobalTheory_PrimNorm_prod_flat
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_af.hex_81.Thm_GlobalTheory_SectionCount_exists_matrix
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_20.hex_d2.Thm_GlobalTheory_SplitGenus_exists_matrix
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_7b.hex_0d.Thm_GlobalTheory_ZH_GradedCharts_exists_matrix
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_cf.hex_df.Thm_GlobalTheory_ZH_TestMap_exists_matrix
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatRow GlobalTheory.DetExtendZero GlobalTheory.ShFam GlobalTheory.LieMet GlobalTheory.FramePairGram GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.BdryUnit GlobalTheory.BdryUnit.ReadDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)}
variable {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
variable {V : (Xo.XF c).Opens} {τ : Psi H}
variable {sig : FramedFlatCoordinates.Rule Y V τ.1} (hU : IsOpen (FramedFlatCoordinates.compactification Y V))
  (hs : sig ∈ FramedFlatCoordinates.sections Y V τ.1)
include hU hs
namespace GlobalTheory.BdryUnit.ReadDet
theorem _root_.solution {t : Ix Dw → Sˣ} {y y' : FrPt Xo c S} (h : FrBor t y y') :
    val sig y' = ((∏ i, t i ^ exOf Dw (flatWt Dw τ) 0 i : Sˣ) : S) * val sig y := by
  have key : ∀ (x : Sp S ⟶ Y.X) (F : EigFrame Y (algebraMap c.F S) x) (r : S), x = pt Y y →
      RamifiedPlacesSplitEigen.IsFrame Y τ.1 (algebraMap c.F S) x (vecs F τ.1 (mult_big τ)) (vecs F (conjEmb τ.1) (mult_small τ)) →
      IsExtValue sig (algebraMap c.F S) x (vecs F τ.1 (mult_big τ)) (vecs F (conjEmb τ.1) (mult_small τ)) r →
      (∀ ρ i, ∃ cf : Fin (Dw.mult ρ) → S, cf i = t (some ⟨ρ, i⟩) ∧ (∀ k, i < k → cf k = 0) ∧
        IsCombAtG Y.t (pt Y y) ((fr Y y).v ρ) cf (F.v ρ i)) →
      val sig y * ∏ i, (t (some ⟨conjEmb τ.1, i⟩) : S) = r * ∏ i, (t (some ⟨τ.1, i⟩) : S) := by
    rintro _ F r rfl hF hr hc
    obtain ⟨M, hM, eM⟩ := exists_matrix (fr Y y) F τ.1 (mult_big τ) _ (hc _)
    obtain ⟨N, hN, eN⟩ := exists_matrix (fr Y y) F (conjEmb τ.1) (mult_small τ) _ (hc _)
    rw [← eM, ← eN]
    exact IsExtValue.change (eigStable _ _) hU hs (isFrame_fr τ y) hF hM hN (val_spec hU hs y) hr
  have e := key _ (fr Y y') _ (by rw [pt, ptF_eq_of_x_eq h.1]) (isFrame_fr τ y') (val_spec hU hs y') fun ρ i => by
    obtain ⟨cf, h1, h2, h3⟩ := h.2.1 ρ i
    have hv : IsTanAtG Xo.univ.t y.x (y'.u ρ i) := h.1 ▸ y'.tan ρ i
    refine ⟨cf, h1, h2, ?_⟩
    rw [show (fr Y y').v ρ i = _ from ofFrPt_v_eq h.1 rfl rfl ρ i hv]
    exact isComb_ofFrPt y rfl ρ cf hv h3
  rw [prod_flat, Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, Units.coe_prod, Units.coe_prod, mul_comm,
    ← e, mul_comm]
end GlobalTheory.BdryUnit.ReadDet
