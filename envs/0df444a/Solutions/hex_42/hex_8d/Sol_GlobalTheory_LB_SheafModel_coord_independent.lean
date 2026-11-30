-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.coord_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:08.769272+00:00
-- url     : https://prove2.me/submissions/f0e8fd1e-1abe-4e3f-b967-bdba1ae1d98b

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_82.hex_23.Thm_GlobalTheory_ProjSpace_formOn_chart_inj
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_ProjSpace_formOn_zero
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.LB GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
open GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] [IsDomain R]
namespace GlobalTheory.LB.SheafModel
theorem _root_.solution (a b : R)
    (h : algebraMap R Γ(PSpace R 1, ⊤) a • ofSec (ProjSpace.coord R 1 0) ⊤ +
      algebraMap R Γ(PSpace R 1, ⊤) b • ofSec (ProjSpace.coord R 1 1) ⊤ = 0) : a = 0 ∧ b = 0 := by
  have e := congrArg (fun s => (globalEquiv (O1 R 1) s).f (0 : Fin 2)) h
  simp only [map_add, map_smul, map_zero, ← globalEquiv_symm_apply, LinearEquiv.apply_symm_apply,
    add_f, smul_f, zero_f] at e
  have e' : algebraMap R Γ(PSpace R 1, chart R 1 0) a * ratio R 1 0 0 +
      algebraMap R Γ(PSpace R 1, chart R 1 0) b * ratio R 1 0 1 = 0 := by
    rw [← resG_algebraMap (le_top : chart R 1 0 ≤ ⊤), ← resG_algebraMap (le_top : chart R 1 0 ≤ ⊤)]
    exact e
  have hf : (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    ((isHomogeneous_X R 0).C_mul a).add ((isHomogeneous_X R 1).C_mul b)
  have hz : (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = 0 := by
    rw [← formOn_chart_inj R 1 0 hf (isHomogeneous_zero _ R 1), formOn_zero, formOn_eq_aeval]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    exact e'
  exact ⟨by simpa using congrArg (eval ![1, 0]) hz, by simpa using congrArg (eval ![0, 1]) hz⟩
end GlobalTheory.LB.SheafModel
