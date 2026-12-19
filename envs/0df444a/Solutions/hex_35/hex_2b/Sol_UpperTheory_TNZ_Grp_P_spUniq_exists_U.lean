-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.exists_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:24:13.706595+00:00
-- url     : https://prove2.me/submissions/daffae62-595a-4f5a-aa8f-b303251fb5b7

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_82.hex_1e.Thm_UpperTheory_TNZ_Grp_P_spUniq_isOpen_etaKer
import Theorems.hex_86.hex_4a.Thm_UpperTheory_TNZ_Grp_P_spUniq_eta_eq_one
import Theorems.hex_8e.hex_19.Thm_UpperTheory_TNZ_Grp_P_spUniq_isCompact_KG
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_e1.hex_49.Thm_Formalism_L2_SG_Pf_RedBasicsPf_inter
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a1.hex_b6.Thm_GlobalTheory_Mem_Top_EvG_inter
import Theorems.hex_20.hex_be.Thm_GlobalTheory_Mem_Top_LgOn_inter
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_5c.Thm_P2M_GlobalTheory_Mem_Top_large__inter_5dff088e728b
import Theorems.hex_eb.hex_d1.Thm_PIW_HCFdeg_isCompact_KG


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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution (ρ : Representation ℂ (LG G) W) (hρ : IsSmooth ρ) (w₁ w₂ : W) :
    ∃ U : Subgroup (KG G), Finite (KG G ⧸ U) ∧
      ∀ u ∈ U, G.eta (u : LG G) = 1 ∧ ρ (u : LG G) w₁ = w₁ ∧ ρ (u : LG G) w₂ = w₂ := by
  let H : Subgroup (LG G) := etaKer G ⊓ stab G ρ w₁ ⊓ stab G ρ w₂
  have hH : IsOpen (H : Set (LG G)) := ((isOpen_etaKer G).inter (hρ w₁)).inter (hρ w₂)
  have : CompactSpace (KG G) := isCompact_iff_compactSpace.mp (isCompact_KG G)
  refine ⟨H.subgroupOf (KG G), Subgroup.quotient_finite_of_isOpen _ ?_, fun u hu => ?_⟩
  · exact hH.preimage continuous_subtype_val
  · have hu' : (u : LG G) ∈ H := Subgroup.mem_subgroupOf.1 hu
    exact ⟨eta_eq_one G hu'.1.1, hu'.1.2, hu'.2⟩
end UpperTheory.TNZ.Grp.P_spUniq
