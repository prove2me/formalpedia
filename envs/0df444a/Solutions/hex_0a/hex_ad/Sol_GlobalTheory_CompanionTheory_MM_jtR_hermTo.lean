-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MM.jtR_hermTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:22:01.228084+00:00
-- url     : https://prove2.me/submissions/5bc7f799-597a-481c-8299-fe2c35686e7c

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_5b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulRight
import Definitions.hex_b4.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameIntegralEqThetaPartNondegenerate
import Definitions.hex_5a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightKInvariance
import Definitions.hex_dc.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSchwartzAOfIsMonoFock
import Definitions.hex_32.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPull
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_77.hex_2f.Thm_Formalism_IndefR_Eqv_ae_facts
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_CompanionTheory_SiegelND_borel_tup
import Theorems.hex_05.hex_37.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupInv
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_CompanionTheory_SiegelND_continuous_tupOf
import Theorems.hex_12.hex_d4.Thm_GlobalTheory_CompanionTheory_SiegelND_hR_tup
import Theorems.hex_d2.hex_1b.Thm_GlobalTheory_CompanionTheory_SiegelND_integral_map_of
import Theorems.hex_a0.hex_b3.Thm_GlobalTheory_CompanionTheory_SiegelND_tupInv_add
import Theorems.hex_ea.hex_2f.Thm_GlobalTheory_CompanionTheory_SiegelND_tupInv_tupOf
import Theorems.hex_5b.hex_05.Thm_GlobalTheory_CompanionTheory_SiegelND_tupOf_tupInv
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_TowerRestrict_lattice_Mx
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.MM
theorem _root_.solution (V : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (μ : Measure (Mx D V.rank n)) (φ : Mx D V.rank n → ℂ)
    (b : hermA D n) :
    PositivityTheory.PfSWUS.Loc.jtR (HeckeCharacterZeroLocus.SiegelWeilU.AF D.host.F) D.sp.cm.sig (HSpace.gram V) ψ (μ.map tupInv)
      (fun X => φ (tupOf X)) (hermTo b) = Jt ψ V μ φ b := by
  obtain ⟨k1, -, -, -, -, -⟩ := lattice_Mx D V.rank n
  haveI : IsTopologicalAddGroup (Mx D V.rank n) := k1
  haveI : BorelSpace (Mx D V.rank n) := ⟨rfl⟩
  haveI : BorelSpace (Fin n → Fin V.rank → AE D) := borel_tup
  obtain ⟨j1, -⟩ := Formalism.IndefR.Eqv.ae_facts D
  unfold PositivityTheory.PfSWUS.Loc.jtR Jt
  rw [integral_map_of tupInv tupOf tupOf_tupInv tupInv_tupOf tupInv_add continuous_tupInv continuous_tupOf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hg : gramR (AF D.host.F) D.sp.cm.sig V.gram (tupInv y) = GlobalTheory.StdUnn.inner V y y := by
    ext a c
    exact hR_tup V y y a c
  change φ y * ψ (PositivityTheory.PfSWUS.Loc.trPair _ b.1 (gramR (AF D.host.F) D.sp.cm.sig V.gram (tupInv y))) = _
  rw [hg]
  rfl
end GlobalTheory.CompanionTheory.MM
