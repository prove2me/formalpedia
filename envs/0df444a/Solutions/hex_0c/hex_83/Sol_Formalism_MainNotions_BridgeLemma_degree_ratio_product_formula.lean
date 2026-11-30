-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.degree_ratio_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:23.659102+00:00
-- url     : https://prove2.me/submissions/3ba14f12-9f77-415f-a7b2-a10d6e5c1a91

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
import Theorems.hex_af.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_szaData_f
import Theorems.hex_37.hex_84.Thm_Formalism_MainNotions_BridgeLemma_szaData_ok
import Theorems.hex_75.hex_73.Thm_Formalism_MainNotions_BridgeLemma_szaData_LBound
import Theorems.hex_33.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_szaData_MassRatios
import Theorems.hex_e4.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_szaData_ColumnCount
import Theorems.hex_d1.hex_c5.Thm_Formalism_MainNotions_BridgeLemma_szaData_Dstar
import Theorems.hex_72.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_sza_tcritPow
import Theorems.hex_e1.hex_24.Thm_Formalism_FourierDecayAlt_P_exponent_sizes
import Theorems.hex_35.hex_b9.Thm_Formalism_FourierDecayAlt_P_massRatioFormula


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
theorem _root_.solution (D : D7) (hM : LocalBesselAndTopKernel.FamilySchurFormalDegree D) (hR : LocalBesselAndTopKernel.FamilyMidVolume D) (hs : SzaSpl D)
    (hg : ∀ i, 4 ≤ D.host.g i) : LocalBesselAndTopKernel.projection_sandwich_lattice D := by
  intro u
  have hk5 := D.R.m_add_three_le_k
  have hm2 := D.R.two_le_m
  have hA := Formalism.FourierDecayAlt.P.massRatioFormula D.what₂.Tau (szaData D u) (szaData_ok D u) (szaData_MassRatios D u hM)
    (szaData_ColumnCount D u hR hs)
  have hE := Formalism.FourierDecayAlt.P.exponent_sizes D.what₂.Tau (szaData D u) (szaData_ok D u) (szaData_LBound D u)
    (show 2 ≤ D.R.k by omega) (hg 0) (hg 1)
  rw [szaData_Dstar D u hR hs] at hA
  have hP : ∏ w, ((szaData D u).TcritPow w / (((szaData D u).T : ℕ) : ℝ) ^ (szaData D u).k) =
      ∏ τ, (Tcrit D u τ / Tr D u) ^ D.R.k := by
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [div_pow, sza_tcritPow]
    rfl
  rw [hP] at hA
  have hA' : D.what₂.Dstar / (D.duS u : ℝ) = (szaData D u).Ea * ∏ τ, (Tcrit D u τ / Tr D u) ^ D.R.k := hA
  rw [hA']
  have h2 : (2 : ℝ) ^ ((3 : ℝ) - D.R.k) = 8 / 2 ^ D.R.k := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]
    norm_num
  rw [h2]
  have hP0 : 0 ≤ ∏ τ, (Tcrit D u τ / Tr D u) ^ D.R.k :=
    Finset.prod_nonneg fun τ _ => D.R.k_even.pow_nonneg _
  obtain ⟨hpos, hlog⟩ := hE
  rw [szaData_f] at hlog
  have hlog' : |Real.log (szaData D u).Ea| ≤ (D.R.f : ℝ) * (8 / 2 ^ D.R.k) := hlog
  rw [abs_le] at hlog'
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hP0
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 hlog'.1
  · refine mul_le_mul_of_nonneg_right ?_ hP0
    conv_lhs => rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 hlog'.2
end Formalism.MainNotions.BridgeLemma
