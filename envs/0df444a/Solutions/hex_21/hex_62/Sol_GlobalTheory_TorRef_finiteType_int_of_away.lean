-- Prove2me | solution 1 for GlobalTheory.TorRef.finiteType_int_of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:41:29.564502+00:00
-- url     : https://prove2.me/submissions/7123b5b3-893d-4e16-a44b-e7ccfe4ccec4

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOpenImmersionStatement
import Definitions.hex_bf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorPullback
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_9f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalizationAwayModelStatement
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTwistedCover
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (a : A)
    (hA : Algebra.FiniteType ℤ A) (h : @IsLocalization.Away A _ a S _ f.toAlgebra) : Algebra.FiniteType ℤ S := by
  letI := f.toAlgebra
  haveI : Algebra.FiniteType A S := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers a) S
  exact Algebra.FiniteType.trans hA ‹_›
end GlobalTheory.TorRef
