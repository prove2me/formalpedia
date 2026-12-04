-- Prove2me | Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:21:42.575935+00:00
-- url     : https://prove2.me/theorems/2f281534-efe5-5187-af22-2f74cd971d4e
-- title:
--   Nontrivial Of Artin QE
-- statement:
--   Definitions and structural lemmas for Nontrivial Of Artin QE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean

import Mathlib
import Definitions.hex_27.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CircleAsphGNontrivial
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_KS_opT_zero_comb
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.KS.opT_zero_comb
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KS
namespace Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.EtC GlobalTheory.UPel.HT
open scoped TensorProduct
variable {S : Scheme.{0}} {O : Type} [Ring O]
variable (l : ℕ) [Fact l.Prime] {E : Type} [CommRing E] [Algebra ℚ_[l] E]
section Gal
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
end Gal
def intAct (A : Over S) [GrpObj A] [IsCommMonObj A] : OActN ℤ A where
  act n := 𝟙 A ^ n
  hom n := by
    have hn : ∀ j : ℕ, IsMonHom (𝟙 A ^ j) := fun j => by
      induction j with
      | zero => rw [pow_zero]; exact inferInstanceAs (IsMonHom (toUnit A ≫ η[A]))
      | succ j ih => rw [pow_succ]; exact inferInstanceAs (IsMonHom (lift (𝟙 A ^ j) (𝟙 A) ≫ μ[A]))
    obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast]; exact hn j
    · rw [zpow_neg, zpow_natCast]
      have := hn j
      exact inferInstanceAs (IsMonHom ((𝟙 A ^ j) ≫ ι[A]))
  one := zpow_one _
  mul b c := by
    let φ : (A ⟶ A) →* (A ⟶ A) :=
      { toFun := fun g => (𝟙 A ^ c) ≫ g, map_one' := comp_one _, map_mul' := fun _ _ => comp_mul _ _ _ }
    change _ = φ _
    rw [map_zpow, mul_comm b c, zpow_mul]
    simp [φ]
  add b c := zpow_add _ _ _
end Model
end GlobalTheory.KS


