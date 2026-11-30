-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_theorem_S_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:24:38.080912+00:00
-- url     : https://prove2.me/submissions/f8f2d82b-7681-4a82-ada7-0fab54187f46

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_71.hex_48.Thm_Formalism_MainNotions_BridgeLemma_theorem_S_of_estimates
import Theorems.hex_33.hex_80.Thm_Formalism_MainNotions_BridgeLemma_smooth_big_cell_sections_exist
import Theorems.hex_7f.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_gap_of_hyp
import Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_BridgeLemma_ev_m
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) {C0 Cg cb Cu cT CT CA CA' Ce₀ Ce : ℝ} (hCA : 0 ≤ CA)
    (hCl : 8 ≤ sCl Fm)
    (H : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
      hyp (Fm.D x i) (Fm.L x i) C0 (sC' Fm) (sCl Fm) Cg cb Cu cT CT →
      ∃ (X : TermTie (Fm.D x i)) (Cw : ℝ) (Y : ∀ u u', LoopTie (Fm.D x i) (Fm.L x i) X u u' Cw)
        (Z : TermLocs (Fm.D x i) X) (cN : (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ)
        (Vm : ValMap (Fm.D x i).R.k (Fm.D x i).R.rS),
        SpectralWeightsCM (Fm.D x i) (Fm.L x i) X Cw Y Vm ∧ admA (Fm.D x i) CA CA' 5 Vm ∧ GlobalLatticeMajorantHypothesis (Fm.D x i) Z cN ∧
        ColumnSpaceRanks (Fm.D x i) Z cN ∧ ArithmeticGlobalModelCondition (Fm.D x i) cN ∧ AmplitudeIsBesselCoefficient (Fm.D x i) (Fm.L x i) X Cw Y ∧
        DensityBound (Fm.D x i) X Z Ce₀ ∧ ColumnDominationBound (Fm.D x i) (Fm.L x i) X Cw Y Z cN Vm ∧
        ConstantBoundAlt (Fm.D x i) (Fm.L x i) X Cw Y Z cN ∧ (1 + eSum (Fm.D x i) Ce₀) * Real.exp (8 * qS (Fm.D x i)) ≤ 1 + eSum (Fm.D x i) Ce) :
    ConclusionF1 Fm C0 Cg cb Cu cT CT CA CA' Ce := by
  obtain ⟨x0, H⟩ := H
  obtain ⟨x2, _, hm⟩ := ev_m Fm (max 8 (128 * |CA|))
  unfold ConclusionF1 UnderF
  refine ownEv_intro Fm (max x0 x2) fun x hx hx1 i => ?_
  intro hH
  obtain ⟨X, Cw, Y, Z, cN, Vm, a1, a2, a3, a4, a5, s1, s3, s4, s5, hAl⟩ := H x (le_trans (le_max_left _ _) hx) hx1 i hH
  have hmx := hm x (le_trans (le_max_right _ _) hx) i
  exact theorem_S_of_estimates hCA a1 a2 a3 a4 a5 hH
    (gap_of_hyp hH hCl (le_trans (le_max_left _ _) hmx) (le_trans (le_max_right _ _) hmx)) s1 (smooth_big_cell_sections_exist _ _ X Cw Y) s3 s4 s5 hAl
end Formalism.MainNotions.BridgeLemma
