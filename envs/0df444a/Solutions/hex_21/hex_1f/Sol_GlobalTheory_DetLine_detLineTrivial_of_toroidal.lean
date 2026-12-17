-- Prove2me | solution 1 for GlobalTheory.DetLine.detLineTrivial_of_toroidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:36.211523+00:00
-- url     : https://prove2.me/submissions/f3e128d3-f619-4fad-b8e7-c77799d2635e

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedChartSnc
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncToroidalGenericBoundaryOfSncBoundary
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralGeometricallyConnectedOpenModuliStatement
import Definitions.hex_97.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliSchemeAffineFrameCoverTwoEigenPartsStatement
import Definitions.hex_61.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieDeterminantLineRatioFunctionStatement
import Definitions.hex_44.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantComponentFunctionComplexValuesStatement
import Definitions.hex_b3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedFibreOfFramedComplexPointStatement
import Definitions.hex_21.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzeroStatement
import Definitions.hex_8a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreComponentClosureOpenIsIntegralStatement
import Definitions.hex_cc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantFunctionNormalCompactificationStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalGenericFibreAffineFrameCoverStatement
import Definitions.hex_23.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasMarkingPreservingTransportOfRankZeroStatement
import Definitions.hex_25.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVarietyCompactifyingConnectedComponentStatement
import Definitions.hex_fc.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonvanishingDetLineSectionOfHorizontalStatement
import Definitions.hex_a0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeterminantLineSectionRestrictionStatement
import Definitions.hex_04.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulHorizontalDetLieCoordinateStatement
import Definitions.hex_b1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlatOfConstMulPeriodDeterminantStatement
import Definitions.hex_8a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonvanishingExtensionNormalCompactificatioStatement
import Definitions.hex_c9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasMarkingTransportOfCmTypeEmbeddingStatement
import Definitions.hex_ea.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasMarkingPreservingTransportOfConjEmbeddingStatement
import Definitions.hex_27.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHorizontalLieDeterminantSectionOfConjStatement
import Definitions.hex_25.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetLineTrivialOfToroidal
import Theorems.hex_5a.hex_2f.Thm_GlobalTheory_DetLine_flat_unique
import Theorems.hex_ce.hex_2f.Thm_GlobalTheory_DetLine_cpt_unique
import Theorems.hex_b9.hex_b9.Thm_GlobalTheory_DetLine_exists_of_rank_zero
import Theorems.hex_99.hex_6e.Thm_GlobalTheory_DetLine_exists_of_snc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_ca.hex_6f.Thm_GlobalTheory_VarFlag_snc_genBdIdeal_of_snc_boundary
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam
  GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open GlobalTheory GlobalTheory.DetLine
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.DetLine
theorem _root_.solution (hT : GlobalTheory.Published.ToroidalCompactification) : DetLineTrivial := by
  intro E _ _ _ H D l Xo c U hU hG τ hτ
  have hex : HasFlatSection Xo c U τ := by
    rcases Nat.eq_zero_or_pos (D.p + D.q) with h | h
    · exact exists_of_rank_zero U τ h
    · obtain ⟨Z, hsm, hsnc, -⟩ := hT E H D h l Xo c
      exact exists_of_snc Z
        ((smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback _ _) hsm)
        (GlobalTheory.VarFlag.snc_genBdIdeal_of_snc_boundary hsnc) hU hG hτ h
  obtain ⟨htr, σ, hs, hz, hf, hY⟩ := hex
  refine ⟨htr, σ, hs, hz, hf, fun σ' hs' hf' => ?_, fun O _ β Y hN => ?_⟩
  · exact flat_unique hG hτ c.F.val.toRingHom (htr _) hs hz (hf _) hs' (hf' _)
  · obtain ⟨σb, h1, h2, h3⟩ := hY O β Y hN
    exact ⟨σb, h1, h2, h3, fun σ' h' => cpt_unique Y hN hU hG hτ h1 h2 h'⟩
end GlobalTheory.DetLine
