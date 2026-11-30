-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_K2_family_of_pair_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:38.448551+00:00
-- url     : https://prove2.me/submissions/b4ce3ade-c1ce-496c-ad12-50ea5665ba54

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
import Theorems.hex_36.hex_59.Thm_Formalism_MainNotions_BridgeLemma_kernel_second_part_of_pair_bound
import Theorems.hex_ba.hex_54.Thm_Formalism_MainNotions_BridgeLemma_kernel_third_part_of_relevant_case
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
theorem _root_.solution (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
    (Gv : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, GaugeVol (Fm.D x i))
    (hB : NonGenericAndKTwoTheorems.AdmF Fm At Gv → ∀ Cg cb Cu cT CT C0 : ℝ, OwnEv Fm fun C' Cl x i =>
      NonGenericAndKTwoTheorems.KTwoHypotheses (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 →
        (∀ u, TheoremK2PairBound (Fm.D x i) u) ∧ RelevantZeroTermsVanish (Fm.D x i)) :
    NonGenericAndKTwoTheorems.FamilyNonIdentityTermSummabilityOfAdmissible Fm At Gv := fun hA =>
  ⟨fun Cg cb Cu cT CT C0 => OwnEv.mono
      (fun _ _ _ _ hh => kernel_second_part_of_pair_bound _ _ _ _ _ _ _ _ _ _ hh.1.1 hh.1.2 (fun hH => (hh.2 hH).1))
      (((hA.1 Cg cb Cu cT CT C0).and (hA.2.1 Cg cb Cu cT CT C0)).and (hB hA Cg cb Cu cT CT C0)),
    fun Cg cb Cu cT CT C0 => OwnEv.mono
      (fun _ _ _ _ hh => kernel_third_part_of_relevant_case _ _ _ _ _ _ _ _ _ _ hh.1 (fun hH => (hh.2 hH).2))
      ((hA.2.2.2.1 Cg cb Cu cT CT C0).and (hB hA Cg cb Cu cT CT C0))⟩
end Formalism.MainNotions.BridgeLemma
