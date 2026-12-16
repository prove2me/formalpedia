-- Prove2me | solution 1 for GlobalTheory.QLawPf.handIsLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:44:26.740426+00:00
-- url     : https://prove2.me/submissions/6ec19919-2e4f-47a0-ae4b-eb0ae5554e90

import Mathlib
import Definitions.hex_cd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIteratedQuotientIntegralFinsetSum
import Definitions.hex_5e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralIndicatorGivesLocalVacuumSplitPlaceStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_be.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepAdelicIntegralFiniteTwistPlacesStatement
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawAtTwistOfFactorisation
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_07.hex_82.Thm_GlobalTheory_SeeSmallPf_mid
import Theorems.hex_28.hex_07.Thm_GlobalTheory_Unf_Contr_contrLaw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Vac Moves InK Lat Pl latV idAt idOff intAt grpAt grpOff MxAt hand0 SplitPt extS extT)
noncomputable section
open GlobalTheory GlobalTheory.QLawPf
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
variable {t : Tup c} {j σ : ℕ} {h : j + 2 * (σ + 1) + 2 = D.R.m} {χz : (AE D)ˣ →* Circle}
namespace GlobalTheory.QLawPf
theorem _root_.solution (H : Chars t χ j σ h χz) (hW : WeilOK (t := t) v) : HandIsLift (dblOf H) := by
  intro φ Ξ₁ Ξ₂ hφ h₁ h₂
  obtain ⟨χA, χA', χz, omz, omz', e1, e2, w1, w2, w3, w4⟩ := hW.mid j σ h
  funext g
  exact (GlobalTheory.Unf.Contr.contrLaw D c.ψ σ _ _ _ (t.sBF j (σ + 1) h) (t.sFB j σ h) (c.lnk j σ h) (c.vL j σ h) χA χA' χz (t.kom j) omz
    (t.kom (j + 1)) omz' e1 e2 w1 w2 w3 w4 φ Ξ₁ Ξ₂ hφ h₁ h₂).2.2 g
end GlobalTheory.QLawPf
