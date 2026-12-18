-- Prove2me | solution 1 for GlobalTheory.TwV.kernelSite_seriesData_below_lastStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:55:04.075019+00:00
-- url     : https://prove2.me/submissions/8d283cfb-b21a-4f9f-9a8b-baeb5f7e8a73

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_2e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LamPosGOfLamPos
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitDetFrameMatrixOfCharts
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasesCarryWittLatticesStatement
import Definitions.hex_9a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFiniteDataLevelPosBadPrimeFactorsStatement
import Definitions.hex_e5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteResidueCharNotMemBadPrimesStatement
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteBaseDatumIntegralOffBadPrimesStatement
import Definitions.hex_bc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesDataBelowLastStep
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_05.hex_8d.Thm_GlobalTheory_T_intOff_xi0_of_joint
import Theorems.hex_fe.hex_35.Thm_GlobalTheory_T_orthonormal_local_bases_carry_witt_lattices
import Theorems.hex_9a.hex_d3.Thm_GlobalTheory_T_site_finite_data_level_pos_bad_prime_factors
import Theorems.hex_9b.hex_5f.Thm_GlobalTheory_T_site_residue_char_not_mem_bad_primes
import Theorems.hex_14.hex_66.Thm_GlobalTheory_TwU_lamPosG_of_lamPos
import Theorems.hex_07.hex_97.Thm_GlobalTheory_TwV_halfDiffInv_integral_at_split
import Theorems.hex_05.hex_65.Thm_GlobalTheory_isUnit_det_frameMatrix_ofCharts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV
namespace GlobalTheory.TwV
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    J.Dict std → S.Pair → S.Pos → S.Scal → S.K1) := by
  intro D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X _ std t J S _hD hP hPos hSc
  refine ⟨?_, ?_, ?_, hSc, J.rho std, ?_, ?_, ?_⟩
  · intro j hj L0 hL0 La' hLa'
    exact (hP j hj L0 La' (repOf_lat _ _ j L0 hL0) hLa').1
  · obtain ⟨hpos, hS⟩ := GlobalTheory.T.site_finite_data_level_pos_bad_prime_factors t std J
    exact ⟨hpos, fun hd => GlobalTheory.T.site_residue_char_not_mem_bad_primes t std J (hS _ Fact.out hd)⟩
  · exact ⟨(t.O u μ).S, GlobalTheory.T.site_residue_char_not_mem_bad_primes t std J, fun j _ L0 _ La' _ y => GlobalTheory.T.intOff_xi0_of_joint t std J S j L0 La' y⟩
  · exact GlobalTheory.TwU.lamPosG_of_lamPos _ S.E D _ _ _ hPos
  · exact fun j La v => GlobalTheory.isUnit_det_frameMatrix_ofCharts _ _ _ j La v
  · refine GlobalTheory.T.orthonormal_local_bases_carry_witt_lattices _ S.hfin D (J.fd std) (J.rho std) (halfDiffInv_integral_at_split D _ _ hg) ?_
    intro j hj La La' h1 h2
    have q := hP j hj La La' h1 h2
    exact ⟨q.1, fun v => ⟨(q.2.2.2.2.2.2.2 v).2.2.1, (q.2.2.2.2.2.2.2 v).2.2.2⟩⟩
end GlobalTheory.TwV
