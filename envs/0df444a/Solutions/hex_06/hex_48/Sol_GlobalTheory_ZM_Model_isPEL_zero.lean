-- Prove2me | solution 1 for GlobalTheory.ZM.Model.isPEL_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:01:52.408337+00:00
-- url     : https://prove2.me/submissions/cf982936-528a-41fa-98cb-a4e4f296ecf9

import Mathlib
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsIsE8IsSharpBasis
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi Out.Inh
open scoped CategoryTheory.Obj
variable {o : Type} [CommRing o] {S : Scheme.{0}} {k : ℕ} {J : Type}
namespace GlobalTheory.ZM.Model
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (a : J → 𝓞 E) (bas) (ρ : ℂ) (hk : k ≠ 0)
    (s : S ⟶ Sp ℂ) : IsPEL (Test.zeroDatum H) a bas ρ (zeroObj J (baseC k hk) s) (Models.Inhab.zeroTriple H S) := by
  refine ⟨Iso.refl _, inferInstanceAs (IsMonHom (𝟙 (𝟙_ (Over S)))), lbIso_of_g _ _ (fun _ _ => rfl) (linComb_triv_g _ _),
    fun _ => toUnit_unique _ _, fun K _ _ _ x β _ => ⟨fun τ => ?_, ?_⟩⟩
  · have : LieMult (Models.Inhab.zeroTriple H S).act x τ 0 :=
      ⟨fun i => i.elim0, fun i => i.elim0, fun w _ => ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, toUnit_unique _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩⟩
    exact ⟨fun _ => this, fun _ => this⟩
  · refine ⟨⟨fun n => Units.mk0 (β (Complex.exp (2 * Real.pi * Complex.I / n))) (by simp), fun n hn => ?_, fun n m hn hm => ?_,
      fun _ _ => toUnit _, fun _ _ _ => toUnit_unique _ _, fun _ _ _ => toUnit_unique _ _,
      fun _ _ _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => toUnit_unique _ _⟩,
      fun _ _ _ => ⟨fun _ => ⟨PUnit.unit, toUnit_unique _ _⟩, fun _ => toUnit_unique _ _⟩,
      fun _ _ _ _ _ => toUnit_unique _ _, fun n _ u v => ?_⟩, rfl, fun i => i.elim0⟩
    · rw [← IsPrimitiveRoot.coe_units_iff]
      exact (Complex.isPrimitiveRoot_exp n hn.ne').map_of_injective β.injective
    · ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← Complex.exp_nat_mul]
      congr 2
      have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      push_cast
      field_simp
    · have : ∀ z : Kˣ, unitOn (z ^ (Test.zeroDatum H).EF u v) = 1 := fun z => by
        show unitOn (z ^ (0 : ℤ)) = 1
        simp [unitOn]
      rw [this]
      exact ZH.RealModel.weil_zero S _ _ _
end GlobalTheory.ZM.Model
