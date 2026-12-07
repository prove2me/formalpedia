-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.localEpsilon_half_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:48.764715+00:00
-- url     : https://prove2.me/submissions/f571d513-4192-4354-ac5f-f94867fed6f6

import Mathlib
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Theorems.hex_3c.hex_09.Thm_GroundTheory_Global_HeckeCharacter_inv_apply_eq
import Theorems.hex_64.hex_72.Thm_GroundTheory_Global_HeckeCharacter_ord_finiteComponent_of_toFractionalIdeal_eq
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_f3.hex_38.Thm_GroundTheory_Automorphic_GodementSection_finiteComponent_awayPart
import Theorems.hex_5f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteAdele_local_awayIntegral
import Theorems.hex_19.hex_b6.Thm_GroundTheory_Automorphic_GodementSection_mem_awayIntegral
import Theorems.hex_ad.hex_ac.Thm_GroundTheory_Automorphic_GodementSection_partAt_mul_awayPart
import Theorems.hex_8a.hex_d4.Thm_GroundTheory_Automorphic_GodementSection_toIdele_ofFinite_partAt
import Theorems.hex_7d.hex_82.Thm_GroundTheory_Global_HeckeCharacter_condExp_eq_zero
import Theorems.hex_bc.hex_26.Thm_GroundTheory_Global_HeckeCharacter_localEpsilon_half_of_dvd
import Theorems.hex_67.hex_dd.Thm_GroundTheory_Global_HeckeCharacter_localEpsilon_half_of_not_dvd
import Theorems.hex_83.hex_32.Thm_GroundTheory_Global_HeckeCharacter_mem_conductorPrimes
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar adeleAtS awayIntegral mem_awayIntegral
  integral_finiteAdele_local_awayIntegral haarS partAt awayPart partAt_mul_awayPart
  toIdele_ofFinite_partAt finiteComponent_awayPart)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ}
variable (χ)
open Classical
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {δ : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hδ : toFractionalIdeal (ofFinite δ) = idealUnit χ.conductor χ.conductor_ne_bot * differentUnit)
    (v : HeightOneSpectrum (𝓞 K)) :
    localEpsilon (localChar χ v) (localAdelicChar K v) (1 / 2) =
      (χ.localComponent v (finiteComponent v δ) : ℂ) *
        (if v ∈ χ.conductorPrimes then
          (Real.sqrt ((Ideal.absNorm v.asIdeal ^ multiplicity v.asIdeal χ.conductor : ℕ) : ℝ) : ℂ) *
            ∫ y, χ.finiteTest v y *
              (localAdelicChar K v (((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v * y) : ℂ)
              ∂haarIntegers (v.adicCompletion K)
        else 1) := by
  split_ifs with hv
  · rw [χ.localEpsilon_half_of_dvd v (χ.mem_conductorPrimes.1 hv) _
      (χ.ord_finiteComponent_of_toFractionalIdeal_eq hδ v), inv_apply_eq]
    ring
  · have hv' : ¬ v.asIdeal ∣ χ.conductor := fun h ↦ hv (χ.mem_conductorPrimes.2 h)
    rw [χ.localEpsilon_half_of_not_dvd v hv' _
      (by rw [χ.ord_finiteComponent_of_toFractionalIdeal_eq hδ v, χ.condExp_eq_zero hv', zero_add]),
      mul_one]
end GroundTheory.Global.HeckeCharacter
