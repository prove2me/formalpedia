-- Prove2me | solution 1 for GlobalTheory.DownLift.SplitRel.sum_map_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:19:39.350126+00:00
-- url     : https://prove2.me/submissions/2d157fba-447d-4f1f-b9c1-91addbb9f3c5

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctionsStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_10.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaShapeRelationDropSplitPlace
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitRel
open GlobalTheory.SplitScalar
variable {D : D7}
namespace GlobalTheory.DownLift.SplitRel
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} (c : WO S T →₀ ℂ) (k : WO S T → ℂ)
    (τ : WO S T → WO S T) (g : WO S T → ℂ) :
    ((c.sum fun u z => Finsupp.single (τ u) (z * k u)).sum fun u z => z • heisO ψ S T u g) =
      c.sum fun u z => (z * k u) • heisO ψ S T (τ u) g := by
  rw [Finsupp.sum_sum_index (h := fun u z => z • heisO ψ S T u g) (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finsupp.sum_congr fun u _ => Finsupp.sum_single_index (zero_smul ℂ _)
end GlobalTheory.DownLift.SplitRel
