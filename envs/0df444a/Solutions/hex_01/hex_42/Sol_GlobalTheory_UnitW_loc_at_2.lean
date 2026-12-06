-- Prove2me | solution 2 for GlobalTheory.UnitW.loc_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:41.219638+00:00
-- url     : https://prove2.me/submissions/cc392845-dcdf-455f-95eb-a91925d97d11

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Definitions.hex_72.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_WeilQuotientGlobalAssumptions
import Definitions.hex_01.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinGlob
import Definitions.hex_8a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLocalQuotientMassEqMeasureRatio
import Theorems.hex_ae.hex_93.Thm_Formalism_L2_SG_Pf_AmpWinLoc_bruhat_mulMap
import Theorems.hex_99.hex_d8.Thm_Formalism_L2_SG_Pf_AmpWinLoc_invOn_mulMap
import Theorems.hex_23.hex_7c.Thm_Formalism_L2_SG_Pf_AmpWinLoc_loc_id
import Theorems.hex_02.hex_82.Thm_Formalism_L2_SG_Pf_AmpWinLoc_sf_muHl
import Theorems.hex_86.hex_b2.Thm_Formalism_L2_SG_Pf_AmpWinLoc_sf_muNl
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitW
open Formalism.L2.SG.Pf.AmpWinLoc Formalism.L2.SG.Pf.Choice
namespace GlobalTheory.UnitW
theorem _root_.solution {D : D7} {X : HidaSetting D} (C : Choice X 1) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (v : InfinitePlace X.B.I.F) (hv : vOf X τ = v) :
    SigmaFinite (muNl C τ v) ∧ SigmaFinite (muHl C u τ v) ∧
    QPK.mulMap (muNl C τ v) (muHl C u τ v)
      (QPK.prodSet (Formalism.L2.SG.Pf.WuDec.Nloc X u v) (Formalism.L2.SG.Pf.WuDec.Hfix X u v))ᶜ = 0 ∧
    ∃ β : Formalism.REAL.UJ (X.B.I.ε v) → ℝ≥0∞, Measurable β ∧
      (∀ x, ∫⁻ s, β (s * x) ∂(QPK.mulMap (muNl C τ v) (muHl C u τ v)) = 1) ∧
      ∫⁻ y, β y * ‖X.Wloc u v y‖ₑ ^ 2 ∂(Formalism.REAL.muG (X.B.I.ε v)) = l2SG (C.nuS u τ) (wT C u τ) := by
  subst hv
  obtain ⟨β, hβm, hβ1⟩ := bruhat_mulMap C u τ
  exact ⟨sf_muNl C τ one_pos, sf_muHl C u τ, (invOn_mulMap C u τ).2.2.1, β, hβm, hβ1, loc_id C u τ hβm hβ1⟩
end GlobalTheory.UnitW
