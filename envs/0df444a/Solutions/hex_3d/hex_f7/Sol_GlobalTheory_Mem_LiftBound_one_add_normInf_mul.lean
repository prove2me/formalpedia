-- Prove2me | solution 1 for GlobalTheory.Mem.LiftBound.one_add_normInf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:04.631184+00:00
-- url     : https://prove2.me/submissions/93d1bf0f-dbc8-4186-a4cb-340a433e94f1

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBoundStatement
import Definitions.hex_03.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeakWeilRepEqUnitSmulOscillatorRealPointsStatement
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPoints
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_54.hex_37.Thm_GlobalTheory_SmoothForms_normInf_nonneg
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_T_normInf_submultiplicative_le_adelicHeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftBound
variable {D : D7}
namespace GlobalTheory.Mem.LiftBound
theorem _root_.solution (θ : InfF D) (V : HSp D) (g h : GA D V) :
    1 + normInf θ V (g * h) ≤ (1 + normInf θ V g) * (1 + normInf θ V h) := by
  have h1 := (GlobalTheory.T.normInf_submultiplicative_le_adelicHeight D θ V).1 g h
  have ha := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) g
  have hb := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) h
  nlinarith
end GlobalTheory.Mem.LiftBound
