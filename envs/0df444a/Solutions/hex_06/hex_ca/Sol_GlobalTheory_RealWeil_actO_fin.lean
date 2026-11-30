-- Prove2me | solution 1 for GlobalTheory.RealWeil.actO_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:11:03.029131+00:00
-- url     : https://prove2.me/submissions/dab95285-0c05-40bc-ab02-adb838c575cc

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFourierGau
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2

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
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.RealWeil
theorem _root_.solution (hc : Chart θ σ) {g : GA D S} {h : GA D T} (hg : g ∈ GinfC S) (hh : h ∈ GinfC T) {u : WO S T}
    (hu : u.map (infPart D) = 0) : actO S T g h u = u := by
  have h1 : (Formalism.L2.Theta.mt T h).map (finPart D) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hh)
  have h2 : (Formalism.L2.Theta.mt S g⁻¹).map (finPart D) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 (inv_mem hg))
  have h3 : (actO S T g h u).map (finPart D) = u.map (finPart D) := by
    unfold actO
    rw [Matrix.map_mul, Matrix.map_mul, h1, h2, Matrix.one_mul, Matrix.mul_one]
  have h4 : (actO S T g h u).map (infPart D) = u.map (infPart D) := by
    unfold actO
    rw [Matrix.map_mul, Matrix.map_mul, hu, Matrix.mul_zero, Matrix.zero_mul]
  ext i j
  rw [← sub_eq_zero]
  refine hc.ext _ ?_ fun τ => ?_
  · have : finPart D (actO S T g h u i j) = finPart D (u i j) := congrFun (congrFun h3 i) j
    rw [RingHom.map_sub, this, sub_self]
  · have : infPart D (actO S T g h u i j) = infPart D (u i j) := congrFun (congrFun h4 i) j
    rw [RingHom.map_sub, this, sub_self, RingHom.map_zero]
end GlobalTheory.RealWeil
