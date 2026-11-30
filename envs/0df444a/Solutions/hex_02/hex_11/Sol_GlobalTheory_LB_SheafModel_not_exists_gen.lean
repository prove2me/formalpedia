-- Prove2me | solution 1 for GlobalTheory.LB.SheafModel.not_exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:35.814172+00:00
-- url     : https://prove2.me/submissions/4ab8f094-1990-48a9-890b-2f89198e9fdd

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_d1.hex_37.Thm_GlobalTheory_LB_SheafModel_genericPt_mem
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_LB_SheafModel_exists_const
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d1.hex_19.Thm_GlobalTheory_ProjSpace_basicOpen_formOn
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
theorem _root_.solution : ¬ ∃ t : LB.Gen (O1 R 1), t.IsGen := by
  rintro ⟨t, ht⟩
  obtain ⟨c₀, h₀, e₀⟩ := exists_const R 0 (t.s (0 : Fin 2))
  obtain ⟨c₁, h₁, e₁⟩ := exists_const R 1 (t.s (1 : Fin 2))
  let W : (PSpace R 1).Opens := chart R 1 0 ⊓ chart R 1 1
  have hW : W ≤ chart R 1 0 := inf_le_left
  have e : resG _ hW (t.s (0 : Fin 2)).val = ratioOn W 0 hW 1 *
      resG _ (inf_le_right : W ≤ chart R 1 1) (t.s (1 : Fin 2)).val :=
    congrArg Units.val (ht (0 : Fin 2) (1 : Fin 2))
  rw [e₀, e₁, resG_algebraMap, resG_algebraMap] at e
  have hf : (C c₀ * MvPolynomial.X 0 - C c₁ * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    ((isHomogeneous_X R 0).C_mul c₀).sub ((isHomogeneous_X R 1).C_mul c₁)
  have hz : formOn W 0 hW 1 _ hf = 0 := by
    rw [formOn_eq_aeval]
    simp only [map_sub, map_mul, aeval_C, aeval_X, ratioOn_self, mul_one]
    rw [e, mul_comm, sub_self]
  have hb := basicOpen_formOn (U := W) (hi := hW) hf
  rw [hz, Scheme.basicOpen_zero] at hb
  have hne : (C c₀ * MvPolynomial.X 0 - C c₁ * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ≠ 0 := by
    intro h
    have := congrArg (eval ![1, 0]) h
    simp at this
    exact h₀ this
  exact hb.ge (⟨⟨genericPt_mem R (X_ne_zero 0), genericPt_mem R (X_ne_zero 1)⟩,
    genericPt_mem R hne⟩ : genericPt R ∈ W ⊓ _)
end GlobalTheory.LB.SheafModel
