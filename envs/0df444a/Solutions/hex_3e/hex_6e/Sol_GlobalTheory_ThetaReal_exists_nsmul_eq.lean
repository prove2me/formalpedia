-- Prove2me | solution 1 for GlobalTheory.ThetaReal.exists_nsmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:54:54.61816+00:00
-- url     : https://prove2.me/submissions/858bba5b-5768-45fc-afca-6ef07f164d06

import Mathlib
import Definitions.hex_9e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFgSubalgebraSpecFactorThroughOpenStatement
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChangeStatement
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymplecticLevelBaseChangePolarisedAbelianStatement
import Definitions.hex_2e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointsOfSquareLevelStatement
import Definitions.hex_51.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobalStatement
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLiftStatement
import Definitions.hex_16.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOriginStatement
import Definitions.hex_dd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanTranslatesMultiplicationPullbackThetaStatement
import Definitions.hex_80.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateGeometricPointStatement
import Definitions.hex_c9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureZmodPowEqTopOfMeetsTorsionCosetsStatement
import Definitions.hex_92.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMonomialMatricesProjectiveRepStatement
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal
noncomputable section
open GlobalTheory GlobalTheory.ThetaReal
namespace GlobalTheory.ThetaReal
theorem _root_.solution {κ : Type} {r N : ℕ} (h : 1 ≤ r * N) (a : κ → ZMod (r * N)) (ha : N • a = 0) :
    ∃ c : κ → ZMod (r * N), a = r • c := by
  haveI : NeZero (r * N) := ⟨by omega⟩
  have hN : 0 < N := Nat.pos_of_mul_pos_left h
  have key : ∀ i, r ∣ (a i).val := fun i => by
    have e : ((N * (a i).val : ℕ) : ZMod (r * N)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact congrFun ha i
    rw [ZMod.natCast_eq_zero_iff, mul_comm N] at e
    exact Nat.dvd_of_mul_dvd_mul_right hN e
  choose c hc using key
  refine ⟨fun i => (c i : ZMod (r * N)), funext fun i => ?_⟩
  rw [Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
end GlobalTheory.ThetaReal
