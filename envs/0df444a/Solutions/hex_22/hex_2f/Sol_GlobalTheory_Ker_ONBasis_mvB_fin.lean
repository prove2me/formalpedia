-- Prove2me | solution 1 for GlobalTheory.Ker.ONBasis.mvB_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:31:11.861659+00:00
-- url     : https://prove2.me/submissions/4c66bcd1-839e-4f41-89c1-5259813c9671

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate ComplexOrder Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ONBasis
variable {D : D7} {S T : HSp D} (C : Ctx S T)
namespace GlobalTheory.Ker.ONBasis
theorem _root_.solution (B : C.Bas) {g : GA D T} (hg : g ∈ GfC T) : C.mvB g B = B := by
  funext τ
  show compAt C.θ τ (Formalism.L2.Theta.mt T g) * B τ = B τ
  have h1 : Formalism.L2.Theta.infHom T g = 1 := (MonoidHom.mem_ker).mp hg
  have h2 : (Formalism.L2.Theta.mt T g).map (infPart D) = 1 := by
    exact congrArg Units.val h1
  have h4 : compAt C.θ τ (Formalism.L2.Theta.mt T g) = ((Formalism.L2.Theta.mt T g).map (infPart D)).map (C.θ τ) := rfl
  rw [h4, h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
end GlobalTheory.Ker.ONBasis
