-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelInstances.clsBij_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:40.628875+00:00
-- url     : https://prove2.me/submissions/8870c1f4-4e06-4271-8bef-74c1b744b600

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Definitions.hex_ea.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelInstances
import Theorems.hex_22.hex_a8.Thm_Formalism_L2_KerInert_SecondKernelInstances_smul_one_tup
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelInstances
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc0 : G.Consts} {Dx : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc0 Dx cX}
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Y : Pend X} {u : D.what₂.Word} {μ : D.what₂.Tup}
namespace Formalism.L2.KerInert.SecondKernelInstances
theorem _root_.solution (cls : ∀ j, X.Lv.comp j → (X.Pj j).Tup → (D.chTw u μ).cls j) (j : ℕ) (hjm : j ≤ X.mm)
    (hiff : ∀ (a a' : X.Lv.comp j) (L0 L1 : (X.Pj j).Tup), (X.Pj j).IsLatTup L0 → (X.Pj j).IsLatTup L1 →
      (cls j a L0 = cls j a' L1 ↔ a = a' ∧ ∃ γ : (X.Lv.lev j a).Γ, L1 = (X.Lv.lev j a).smul γ L0))
    (hsurj : ∀ x : (D.chTw u μ).cls j, ∃ a L0, (X.Pj j).IsLatTup L0 ∧ cls j a L0 = x) :
    ClsBij (Y := Y) u μ cls j := by
  constructor
  · rintro ⟨⟨a1, L1⟩, m1⟩ ⟨⟨a2, L2⟩, m2⟩ heq
    have hl1 := Y.Rep_lat j _ m1
    have hl2 := Y.Rep_lat j _ m2
    obtain ⟨rfl, γ, hγ⟩ := (hiff a1 a2 L1 L2 hl1 hl2).1 heq
    obtain ⟨L0, _, hu⟩ := Y.Rep_ex j hjm a1 L2 hl2
    have e1 : L1 = L0 := hu L1 ⟨m1, γ, hγ⟩
    have e2 : L2 = L0 := hu L2 ⟨m2, 1, (smul_one_tup j a1 L2).symm⟩
    subst e1
    subst e2
    rfl
  · intro x
    obtain ⟨a, L0, hL, hx⟩ := hsurj x
    obtain ⟨L1, ⟨hmem, γ, hγ⟩, _⟩ := Y.Rep_ex j hjm a L0 hL
    refine ⟨⟨(a, L1), hmem⟩, ?_⟩
    show cls j a L1 = x
    rw [← hx]
    exact (hiff a a L1 L0 (Y.Rep_lat j _ hmem) hL).2 ⟨rfl, γ, hγ⟩
end Formalism.L2.KerInert.SecondKernelInstances
