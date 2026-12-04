-- Prove2me | Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroup
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:01:10.956646+00:00
-- url     : https://prove2.me/theorems/cbc0d095-adf2-53c7-8075-5ae84a25df65
-- title:
--   Existence Of Subgroup
-- statement:
--   Definitions and structural lemmas for Existence Of Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroup.lean

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_4d.hex_ca.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_mul
import Theorems.hex_f9.hex_a7.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_one
import Theorems.hex_77.hex_62.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_val_div
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
namespace GlobalTheory.CompanionTheory.ExSubLeaf
def wildSub {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (A : ValuationSubring Ω) : Subgroup (G E Ω) where
  carrier := {σ | ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1}
  one_mem' := Formalism.MainNotions.N.KillingConditions.WildPf.IsWild.one
  mul_mem' := fun ha hb => Formalism.MainNotions.N.KillingConditions.WildPf.IsWild.mul ha hb
  inv_mem' := by
    intro σ hσ y hy
    have hz : (σ⁻¹ : G E Ω) y ≠ 0 := (_root_.map_ne_zero _).mpr hy
    have hy' : σ ((σ⁻¹ : G E Ω) y) = y := mul_inv_apply y
    have h1 := hσ _ hz
    have h2 : A.valuation (y / (σ⁻¹ : G E Ω) y) = 1 := by
      have := Formalism.MainNotions.N.KillingConditions.WildPf.IsWild.val_div (A := A) (σ := σ) hσ hz
      rwa [hy'] at this
    rw [hy'] at h1
    have e : (σ⁻¹ : G E Ω) y / y - 1 = -((y / (σ⁻¹ : G E Ω) y - 1) * ((y / (σ⁻¹ : G E Ω) y)⁻¹)) := by
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul, map_inv₀, h2, inv_one, mul_one]
    exact h1
end GlobalTheory.CompanionTheory.ExSubLeaf


