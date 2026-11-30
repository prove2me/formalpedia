-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szaData_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:05:44.787987+00:00
-- url     : https://prove2.me/submissions/9d570e83-7ab0-4dae-89bd-24c1c2712d24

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
import Theorems.hex_6a.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_sza_v_pos
import Theorems.hex_3f.hex_87.Thm_Formalism_MainNotions_BridgeLemma_szaMass_pos
import Theorems.hex_af.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_szaData_f
import Theorems.hex_7f.hex_5e.Thm_Formalism_MainNotions_BridgeLemma_sza_vand_pos
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (D : D7) (u : D.what₂.Word) : (szaData D u).Ok where
  hk := by have := D.R.m_add_three_le_k; show 1 ≤ D.R.k; omega
  hv := sza_v_pos D
  hdF := by show (2 * D.host.v) ^ D.R.f = (2 * D.host.v) ^ (szaData D u).f; rw [szaData_f]
  hg1 := (D.host.g_prime 0).two_le
  hg2 := (D.host.g_prime 1).two_le
  hT := (D.mem u).A.T_prime.two_le
  hvol := szaMass_pos D _
  hVu := sza_vand_pos D u
end Formalism.MainNotions.BridgeLemma
