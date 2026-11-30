-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.degree_ratio_unit_bound_of_formal_degree_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:30:58.756675+00:00
-- url     : https://prove2.me/submissions/d3429421-5085-443c-957b-6fec5e8b192c

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_44.hex_f1.Thm_Formalism_MainNotions_epsI_singleton
import Theorems.hex_05.hex_2b.Thm_Formalism_MainNotions_l1dist_sub_single
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal
namespace Formalism.MainNotions
namespace AuxiliaryNormPrimes
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 C : ℝ)
    (hStep : DegStep D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1) (hProd : ProdBound D large₂ C' Cl Cg cb Cu cT CT C0 Cn C) (h90 : OnePlaceEstimates.FormalDegreeRatioAlt D) :
    AuxiliaryNormPrimes.DegreeRatioUnitStepBound D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C := by
  intro hH τ w w' hTT θ hθ W hW lam' hl A hA i s hs A' hA'
  have key : ∀ (μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (B B' : LocS W),
      l1dist μ (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 + 1 → GoodS D μ B → GoodS D (μ + Pi.single i 1) B' →
      (D.R.r : ℝ) ^ (-C) ≤ B'.deg / B.deg ∧ B'.deg / B.deg ≤ (D.R.r : ℝ) ^ C := by
    intro μ B B' hμ hB hB'
    obtain ⟨P, X, v, vs, hDS, hL2, hi, hv, hvs, hdeg⟩ := hStep hH τ w w' hTT θ hθ W hW μ hμ B B' i hB hB'
    rw [hdeg, h90 _ (epsSH D.R) μ B.H _ X hB.1 hDS hL2 i hi v vs hv hvs]
    exact hProd hH τ μ hμ i
  rcases hs with rfl | rfl
  · refine key lam' A A' (by linarith) hA ?_
    rw [← epsI_singleton, ← one_smul ℝ (epsI {i})]
    exact hA'
  · have hμ : l1dist (lam' - Pi.single i 1) (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 + 1 :=
      le_trans (l1dist_sub_single _ _ _) (by linarith)
    have e1 : lam' + (-1 : ℝ) • epsI {i} = lam' - Pi.single i 1 := by
      rw [epsI_singleton, neg_one_smul, sub_eq_add_neg]
    have e2 : lam' - Pi.single i 1 + Pi.single i 1 = lam' := sub_add_cancel _ _
    rw [e1] at hA'
    obtain ⟨h1, h2⟩ := key (lam' - Pi.single i 1) A' A hμ hA' (by rw [e2]; exact hA)
    have hr : 0 < (D.R.r : ℝ) := by
      have h3 := D.R.two_le_m
      have h4 : 0 < D.R.r := by unfold Ranks.r; omega
      exact_mod_cast h4
    have hnC : 0 < (D.R.r : ℝ) ^ C := Real.rpow_pos_of_pos hr _
    rw [Real.rpow_neg hr.le] at h1 ⊢
    have hx : 0 < A.deg / A'.deg := lt_of_lt_of_le (inv_pos.2 hnC) h1
    rw [← inv_div A.deg A'.deg]
    refine ⟨inv_anti₀ hx h2, ?_⟩
    have h5 := inv_anti₀ (inv_pos.2 hnC) h1
    rwa [inv_inv] at h5
end AuxiliaryNormPrimes
end Formalism.MainNotions
