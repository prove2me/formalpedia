-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SzHypOf.sizesRowS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:09.540635+00:00
-- url     : https://prove2.me/submissions/1ce0c4e8-70b9-4d23-a166-6d6aea363f2b

import Mathlib
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Theorems.hex_5a.hex_3b.Thm_Formalism_L2_SG_Pf_SzHypOf_sizesAt_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_35.hex_d9.Thm_Formalism_L2_SG_ThmSOwn_closed_with
import Theorems.hex_29.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_ev_k
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SzHypOf
variable (D : D7) (e : InfinitePlace D.host.E ≃ D.what₂.Tau)
variable {D e}
open Formalism.L2.SG.ThmSOwn
variable (C0 : ℝ)
namespace Formalism.L2.SG.Pf.SzHypOf
theorem _root_.solution {𝒞 : FamClass} (sel : SSel 𝒞)
    (hRw : Closed 𝒞 fun Fm _ => OwnEv Fm fun C' Cl x i =>
      AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu → SzRowsAt (Fm.D x i))
    (hThr : ∀ CA : ℝ, 1 ≤ CA → Closed 𝒞 fun Fm _ => OwnEv Fm fun C' Cl x i =>
      AdmissibleBoundsFromSource.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu →
        ∀ u u' : (Fm.D x i).what₂.Word, u ≠ u' → ThresholdAtPlaces CA (Fm.D x i) u u') :
    SizesRowS C0 𝒞 sel := by
  intro CA hCA k0 cn
  refine closed_with (hRw.and (hThr CA hCA)) (fun _ => 0) (fun l => max 256 (8 * cn l)) fun Fm CH _ hQ _ h1 h2 hc => ?_
  obtain ⟨⟨xa, Ha⟩, ⟨xb, Hb⟩⟩ := hQ
  obtain ⟨xk, -, Hk⟩ := Formalism.MainNotions.BridgeLemma.ev_k Fm (k0 (Fm.cOut ++ Fm.cMid CH) : ℝ)
  refine ⟨max (max xa xb) xk, fun x hx i hH hx1 h0 u u' huu => ?_⟩
  have hxa : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxk : xk ≤ x := le_trans (le_max_right _ _) hx
  have h1' : max 256 (8 * cn (Fm.cOut ++ Fm.cMid CH)) ≤ sC' Fm := h1
  have h2' : max 256 (8 * cn (Fm.cOut ++ Fm.cMid CH)) ≤ sCl Fm := h2
  have h256 : 256 ≤ sCl Fm := le_trans (le_max_left _ _) h2'
  have h70 : 70 ≤ sC' Fm := le_trans (by norm_num) (le_trans (le_max_left _ _) h1')
  have hCn : 8 * cn (Fm.cOut ++ Fm.cMid CH) ≤ sC' Fm := le_trans (le_max_right _ _) h1'
  have hk0 : k0 (Fm.cOut ++ Fm.cMid CH) ≤ (Fm.D x i).R.k := by exact_mod_cast Hk x hxk i
  have h := sizesAt_of hH.1 hH.2.1 h256 h70 hCn hk0 (Ha x hxa i hH) ((sel Fm hc).2 x hx1 h0 i) huu
    (Hb x hxb i hH u u' huu)
  rwa [Fm.CGam_eq x i] at h
end Formalism.L2.SG.Pf.SzHypOf
