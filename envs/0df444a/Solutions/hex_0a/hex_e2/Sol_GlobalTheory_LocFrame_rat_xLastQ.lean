-- Prove2me | solution 1 for GlobalTheory.LocFrame.rat_xLastQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:03:36.172077+00:00
-- url     : https://prove2.me/submissions/af3361d1-9d7f-423e-8d78-96eb11e4253a

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_ec.hex_2f.Thm_GlobalTheory_LocFrame_colN_fin
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
variable {V V₀ W W₀ : HSp D} {ρ : ℕ}
namespace GlobalTheory.LocFrame
theorem _root_.solution (dV : HypDec V V₀ (ρ + 1)) (dW : HypDec W W₀ ρ) (z' : Fin W₀.rank → D.host.E) :
    rat (xLastQ dV dW z') = dV.extX W (xLast dW z') := by
  rw [xLastQ, rat_mul, HypDec.extX_apply]
  refine congrArg₂ _ (funext fun y => funext fun i => ?_) rfl
  change incA D (besselAuxiliaryVectors dW z' i y) = Fin.snoc (α := fun _ => AE D) (dW.jX y) ((dW.j0 *ᵥ ratV z') y) i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last, besselAuxiliaryVectors, Fin.val_last, if_neg (lt_irrefl _), if_pos rfl]
    exact congrFun (ratV_mulVec _ _) y
  · rw [Fin.snoc_castSucc, besselAuxiliaryVectors, Fin.val_castSucc, if_pos i.2, colN_fin]; rfl
end GlobalTheory.LocFrame
