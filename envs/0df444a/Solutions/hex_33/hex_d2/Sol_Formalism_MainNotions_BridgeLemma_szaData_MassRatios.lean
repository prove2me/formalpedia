-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szaData_MassRatios
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:53:36.444726+00:00
-- url     : https://prove2.me/submissions/210da781-4753-4d03-9282-c3f6dac23852

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_47.hex_66.Thm_Formalism_MainNotions_BridgeLemma_sza_fDeg_host
import Theorems.hex_37.hex_80.Thm_Formalism_MainNotions_BridgeLemma_sza_vInv_host
import Theorems.hex_6a.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_sza_v_pos
import Theorems.hex_3f.hex_87.Thm_Formalism_MainNotions_BridgeLemma_szaMass_pos
import Theorems.hex_af.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_szaData_f
import Theorems.hex_e1.hex_92.Thm_Formalism_HermitianLatticesTheory_massTelescope_ortho
import Theorems.hex_81.hex_f2.Thm_Formalism_HermitianLatticesTheory_massTelescope_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (u : D.what₂.Word) (hM : LocalBesselAndTopKernel.FamilySchurFormalDegree D) : (szaData D u).MassRatios := by
  intro M hk _
  have hk' : D.R.k < M := hk
  have h3 := D.R.m_add_three_le_k
  have h := hM M (by omega) (Fin M → D.host.E) (Fin (M - 1) → D.host.E)
    (Formalism.HermitianLatticesTheory.massTelescope_form D.host.E M) (Formalism.HermitianLatticesTheory.massTelescope_form D.host.E (M - 1))
    (Formalism.HermitianLatticesTheory.massTelescope_lat D.host.E M) (Formalism.HermitianLatticesTheory.massTelescope_lat D.host.E (M - 1))
    (Formalism.HermitianLatticesTheory.massTelescope_symm D.host.E M) (Formalism.HermitianLatticesTheory.massTelescope_symm D.host.E (M - 1))
    (Formalism.HermitianLatticesTheory.massTelescope_ortho D.host.E M) (Formalism.HermitianLatticesTheory.massTelescope_ortho D.host.E (M - 1))
  have h' : szaMass D M / szaMass D (M - 1) = Formalism.HermitianLatticesTheory.massRatioRightSide D.host.E M := h
  rw [div_eq_iff (szaMass_pos D (M - 1)).ne'] at h'
  show szaMass D M = _
  rw [h']
  unfold Formalism.HermitianLatticesTheory.massRatioRightSide
  rw [sza_vInv_host, sza_fDeg_host, szaData_f]
  show _ = (((M - 1).factorial : ℝ) * (D.host.v / Real.pi) ^ M) ^ D.R.f *
      ((2 * D.host.v) ^ D.R.f) ^ (-(1 / 2 : ℝ)) * Formalism.HermitianLatticesTheory.lValEta D.host.E M * szaMass D (M - 1)
  have hp : (0 : ℝ) ≤ (2 * D.host.v) ^ D.R.f := by have := sza_v_pos D; positivity
  rw [Real.rpow_neg hp, ← Real.sqrt_eq_rpow]
  ring
end Formalism.MainNotions.BridgeLemma
