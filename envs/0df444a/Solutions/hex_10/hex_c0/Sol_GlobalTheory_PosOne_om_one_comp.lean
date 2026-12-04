-- Prove2me | solution 1 for GlobalTheory.PosOne.om_one_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:43:06.090568+00:00
-- url     : https://prove2.me/submissions/c9dd0559-830e-460b-8846-707796abf61c

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenbergStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegralStatement
import Definitions.hex_e5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearPositionMiddleVertexStatement
import Definitions.hex_50.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselStepPositionOneFiniteStatement
import Definitions.hex_fc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeToPositionOneIsPositionOneStatement
import Definitions.hex_aa.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilSourceActionAndSmoothStatement
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralParabolicUnfolding
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeSupportAndFourierRelation
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_a8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PositionOneOfSymmetricDoubleIntegralFinite
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_PosOneIntegral_omRight_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.PosOneIntegral.omRight_apply



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)
noncomputable section
open GlobalTheory GlobalTheory.PosOne
namespace GlobalTheory.PosOne
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (μ : kˣ →* ℂˣ) (g : GL a k)
    (h : GL b k) (Φ : Matrix b a k → ℂ) : om μ 1 h (om μ g 1 Φ) = om μ g h Φ := by
  funext x
  simp only [om, map_one, inv_one, Units.val_one, mul_one, one_mul, Matrix.mul_one, Matrix.one_mul]
  have : nabs k (1 : kˣ) = 1 := by simp [nabs]
  simp only [this, Real.one_rpow, Complex.ofReal_one, mul_one, one_mul, Matrix.mul_assoc]
  ring
end GlobalTheory.PosOne
