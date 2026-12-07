-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertAsm.char_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:02:53.017884+00:00
-- url     : https://prove2.me/submissions/79c7be06-6131-478c-9cd0-d8f53a2c364f

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_ord_eq_zero_of_modulus_eq_one
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_e0.hex_86.Thm_GroundTheory_LocalField_isUnramifiedChar_iff
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertAsm
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.CompanionTheory.SphTheta.InertAsm
theorem _root_.solution (c : Kˣ →* ℂˣ) (hc : IsUnramifiedChar c) {u v : Kˣ}
    (h : modulus (u : K) = modulus (v : K)) : c u = c v := by
  have hm : modulus ((u * v⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, modulus_mul, modulus_inv, h]
    exact mul_inv_cancel₀ (modulus_ne_zero v.ne_zero)
  have h0 := isUnramifiedChar_iff.1 hc _ (ord_eq_zero_of_modulus_eq_one (Units.ne_zero _) hm)
  rw [map_mul, map_inv] at h0
  exact mul_inv_eq_one.1 h0
end GlobalTheory.CompanionTheory.SphTheta.InertAsm
