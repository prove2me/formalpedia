-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWin.ampWin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:36.798159+00:00
-- url     : https://prove2.me/submissions/d469539a-3096-49d6-8d3e-b4c2827c4df5

import Mathlib
import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocNorm
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_8b.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWin
import Theorems.hex_bc.hex_87.Thm_Formalism_L2_SG_Pf_AmpWin_cOf_pos
import Theorems.hex_16.hex_9a.Thm_Formalism_L2_SG_Pf_AmpWin_kap_eq
import Theorems.hex_14.hex_42.Thm_Formalism_L2_SG_Pf_AmpWin_poincareConstant_of_mass
import Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_63.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx4_kap_eq
import Theorems.hex_80.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_eq
import Theorems.hex_58.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_eq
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AmpWin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word) {θ : ℝ} (C : Choice X θ)
  (hB : WuBessel C)
namespace Formalism.L2.SG.Pf.AmpWin
theorem _root_.solution (hM : MassU Y u C hB) (hM' : MassU Y u' C hB)
    (hl : ∀ τ, l2SG (C.nuS u τ) (phiOf hB u τ) ≠ 0 ∧ l2SG (C.nuS u τ) (phiOf hB u τ) < ⊤)
    (hl' : ∀ τ, l2SG (C.nuS u' τ) (phiOf hB u' τ) ≠ 0 ∧ l2SG (C.nuS u' τ) (phiOf hB u' τ) < ⊤) :
    AmpWinP Y u u' C hB := by
  unfold AmpWinP
  have hc : ∀ τ, 0 < cOf hB u τ := fun τ => cOf_pos hB (hl τ).1 (hl τ).2
  have hc' : ∀ τ, 0 < cOf hB u' τ := fun τ => cOf_pos hB (hl' τ).1 (hl' τ).2
  have hk : ∀ τ, kap u u' C hB τ = 1 / (cOf hB u τ * cOf hB u' τ) := fun τ => kap_eq hB (hc τ) (hc' τ)
  have hP : (∏ τ, kap u u' C hB τ) * (∏ τ, cOf hB u τ) * (∏ τ, cOf hB u' τ) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro τ _
    have h1 := (hc τ).ne'
    have h2 := (hc' τ).ne'
    rw [hk τ]
    field_simp
  rw [poincareConstant_of_mass _ _ _ _ hM, poincareConstant_of_mass _ _ _ _ hM']
  linear_combination (X.volK2 ^ 2 * (Formalism.L2.SG.LoopTerm.covN (Y := Y) C u * Formalism.L2.SG.LoopTerm.covN (Y := Y) C u')) * hP
end Formalism.L2.SG.Pf.AmpWin
