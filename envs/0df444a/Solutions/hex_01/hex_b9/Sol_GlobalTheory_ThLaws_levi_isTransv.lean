-- Prove2me | solution 1 for GlobalTheory.ThLaws.levi_isTransv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:39:08.669824+00:00
-- url     : https://prove2.me/submissions/cc4d511c-69a6-4512-8136-a68421dbd9f3

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLawsStatement
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointIsUnfoldingBasePointSpecStatement
import Definitions.hex_4d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionHomMulEmbeddedAnisotropic
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_ca.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaIntegrandIsUnfoldingTheta
import Theorems.hex_64.hex_ef.Thm_GlobalTheory_ThLaws_form_mulVec
import Theorems.hex_da.hex_fe.Thm_GlobalTheory_ThLaws_tvN_mulVec
import Theorems.hex_32.hex_bc.Thm_GlobalTheory_ThLaws_mt_levi_tv
import Theorems.hex_6c.hex_4b.Thm_GlobalTheory_ThLaws_transv_null
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.ThLaws
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.ThLaws
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (A B : Fin ρ → AE D)
    (h : (fun k => cA D (B k)) ⬝ᵥ A = 0) :
    GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.IsTransv S (d.jX *ᵥ A) (d.jY *ᵥ B) (d.levi (tvGL A B h)) := by
  intro y
  have hv : ∀ z, GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S z (d.jY *ᵥ B) = (fun k => cA D (B k)) ⬝ᵥ (d.pX *ᵥ z) := fun z => by
    rw [form_mulVec, ← d.pX_eq]
  have hvv : GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S (d.jY *ᵥ B) (d.jY *ᵥ B) = 0 := by
    rw [hv, Matrix.mulVec_mulVec, d.pX_jY, Matrix.zero_mulVec, dotProduct_zero]
  have e1 : (d.jX ⬝ tvN A B ⬝ d.pX) *ᵥ y = GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S y (d.jY *ᵥ B) • (d.jX *ᵥ A) := by
    rw [hv y, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tvN_mulVec, Matrix.mulVec_smul]
  have e2 : (d.jY ⬝ tvN B A ⬝ d.pY) *ᵥ y = GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.form S y (d.jX *ᵥ A) • (d.jY *ᵥ B) := by
    rw [form_mulVec, ← d.pY_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tvN_mulVec, Matrix.mulVec_smul]
  rw [transv_null hvv]
  unfold GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction.act
  rw [mt_levi_tv, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, e1, e2]
end GlobalTheory.ThLaws
