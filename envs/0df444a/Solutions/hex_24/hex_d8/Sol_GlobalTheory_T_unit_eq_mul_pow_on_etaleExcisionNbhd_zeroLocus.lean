-- Prove2me | solution 1 for GlobalTheory.T.unit_eq_mul_pow_on_etaleExcisionNbhd_zeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:16.634081+00:00
-- url     : https://prove2.me/submissions/b6a9b112-b50f-411e-9c3d-d42bcab56327

import Mathlib
import Definitions.hex_3f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqMulPowOnEtaleExcisionNbhdZeroLocus
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExcisionNbhdAdjoinRootStatement
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdTransStatement
import Definitions.hex_2e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayStatement
import Definitions.hex_bb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosedStatement
import Definitions.hex_33.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqMulPowOnEtaleExcisionNbhdZeroLocusStatement
import Theorems.hex_bb.hex_7f.Thm_GlobalTheory_EtC_unit_eq_mul_qth_power_near_zeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ f : B, f ≠ 0 → ∀ (A₂ : Type) [CommRing A₂] [Algebra B A₂], IsExcisionNbhd B A₂ f → ∀ c : (Localization.Away (algebraMap B A₂ f))ˣ, ∀ (b₁ : B) (m : ℕ) (e : A₂), e - 1 ∈ Ideal.span {algebraMap B A₂ f} → algebraMap A₂ (Localization.Away (algebraMap B A₂ f)) (algebraMap B A₂ b₁) = (c : Localization.Away (algebraMap B A₂ f)) * algebraMap A₂ (Localization.Away (algebraMap B A₂ f)) (e * algebraMap B A₂ f ^ m) → ∀ g : B, IsCoprime f g → ∀ (u : (Localization.Away (f * g))ˣ) (n d : B), IsCoprime f n → IsCoprime f d → algebraMap B (Localization.Away (f * g)) (b₁ * d) = (u : Localization.Away (f * g)) * algebraMap B (Localization.Away (f * g)) (n * f ^ m) → ∃ (A₃ : Type) (_ : CommRing A₃) (_ : Algebra B A₃) (_ : Algebra A₂ A₃) (_ : IsScalarTower B A₂ A₃), IsExcisionNbhd B A₃ f ∧ IsUnit (algebraMap B A₃ g) ∧ ∃ v : (Localization.Away (algebraMap B A₃ f))ˣ, ∀ (φ : Localization.Away (algebraMap B A₂ f) →+* Localization.Away (algebraMap B A₃ f)) (ψ : Localization.Away (f * g) →+* Localization.Away (algebraMap B A₃ f)), φ.comp (algebraMap A₂ _) = (algebraMap A₃ _).comp (algebraMap A₂ A₃) → ψ.comp (algebraMap B _) = (algebraMap A₃ _).comp (algebraMap B A₃) → φ (c : Localization.Away (algebraMap B A₂ f)) = ψ (u : Localization.Away (f * g)) * (v : Localization.Away (algebraMap B A₃ f)) ^ q := by
  first | (exact @GlobalTheory.EtC.unit_eq_mul_qth_power_near_zeroLocus) | (exact GlobalTheory.EtC.unit_eq_mul_qth_power_near_zeroLocus) | (intros; apply GlobalTheory.EtC.unit_eq_mul_qth_power_near_zeroLocus <;> assumption)
end _root_.GlobalTheory.T
