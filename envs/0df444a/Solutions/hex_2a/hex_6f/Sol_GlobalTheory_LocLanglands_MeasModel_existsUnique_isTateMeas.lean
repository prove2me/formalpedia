-- Prove2me | solution 1 for GlobalTheory.LocLanglands.MeasModel.existsUnique_isTateMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:59:26.583495+00:00
-- url     : https://prove2.me/submissions/7a0e0327-f775-4882-9cbe-f51d3bf470e8

import Mathlib
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EpsMeasFamily
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Theorems.hex_66.hex_ea.Thm_P2M_GlobalTheory_LocLanglands_MeasModel_nabs_pos__bf70b1701fe8
import Theorems.hex_c8.hex_96.Thm_GlobalTheory_LocLanglands_MeasModel_isTateMeas_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_72.hex_e1.Thm_GlobalTheory_LocLanglands_IsTateEps_unique
import Theorems.hex_18.hex_4e.Thm_GlobalTheory_LocLanglands_exists_hasExponent
import Theorems.hex_da.hex_08.Thm_GlobalTheory_LocLanglands_exists_isShellReps
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_SplitWeil_exists_hasConductor_of_continuous
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ}
namespace GlobalTheory.LocLanglands.MeasModel
theorem _root_.solution (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hχ : IsSmoothChar χ) {t : ℝ} (ht : 0 < t) :
    (∃! e : ℂ, IsTateMeas ψ t χ e) ∧ ∀ e, IsTateMeas ψ t χ e → e ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_hasConductor_of_continuous ψ hψ h1
  have hs : ((t * Real.sqrt (nabs k c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos ht (Real.sqrt_pos.2 (nabs_pos' c))).ne'
  have key : ∀ e, IsTateMeas ψ t χ e →
      IsTateEps ψ (χ * absPow k ((-(1 / 2) : ℝ) : ℂ)) (((t * Real.sqrt (nabs k c) : ℝ) : ℂ)⁻¹ * e) := fun e he =>
    (isTateMeas_iff hc ht).1 (by rwa [mul_inv_cancel_left₀ hs])
  obtain ⟨a, ha⟩ := exists_hasExponent hχ
  obtain ⟨R, hR⟩ := exists_isShellReps c a
  refine ⟨existsUnique_of_exists_of_unique ⟨_, c, a, R, hc, ha, hR, rfl⟩ fun e e' he he' => ?_, fun e he h0 => ?_⟩
  · exact mul_left_cancel₀ (inv_ne_zero hs) ((key e he).unique (key e' he'))
  · exact (key e he).ne_zero (by rw [h0, mul_zero])
end GlobalTheory.LocLanglands.MeasModel
