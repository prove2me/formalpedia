-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.kernel_square_bound_under_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:08:28.018137+00:00
-- url     : https://prove2.me/submissions/ac0b8ee3-635d-4b0b-b3e3-151a83bc5566

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_e9.hex_2d.Thm_Formalism_MainNotions_BridgeLemma_eventually_hypotheses_K2_of_scale
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Cnt
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h : NonGenericAndKTwoTheorems.FamilyNonIdentityTermSummability Fm) (Cg cb Cu cT CT C0 : ℝ) :
    OwnEv Fm fun C' Cl x i => Hyp0 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 →
      (∀ u : (Fm.D x i).what₂.Word,
        Summable (fun t : NonGenericAndKTwoTheorems.TermsPP (Fm.D x i) u u => (Fm.D x i).s.aTerm u u t.1) ∧
        hsNormSq (NonGenericAndKTwoTheorems.Kpp (Fm.D x i) u u) ≤ ((Fm.D x i).duS u : ℝ) *
          Real.exp (-(((Fm.D x i).R.k : ℝ) * (Fm.D x i).R.f * Real.log (Fm.D x i).R.k))) ∧
      ∀ u u' : (Fm.D x i).what₂.Word, u ≠ u' →
        ∀ t : (Fm.D x i).s.Term u u', (Fm.D x i).s.Gterm t = 0 → (Fm.D x i).s.aTerm u u' t = 0 :=
  OwnEv.mono (fun _ _ _ _ hh hH => ⟨hh.1.1 (hh.2 hH), hh.1.2 (hh.2 hH)⟩)
    (((h.1 Cg cb Cu cT CT C0).and (h.2 Cg cb Cu cT CT C0)).and (eventually_hypotheses_K2_of_scale Fm Cg cb Cu cT CT C0))
end Formalism.MainNotions.BridgeLemma
