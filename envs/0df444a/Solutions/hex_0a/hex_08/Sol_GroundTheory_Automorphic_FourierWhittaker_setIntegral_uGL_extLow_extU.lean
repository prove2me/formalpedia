-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.setIntegral_uGL_extLow_extU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:19:24.707954+00:00
-- url     : https://prove2.me/submissions/d7b9affd-75e1-4179-a34b-f93196b1c4cc

import Mathlib
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Definitions.hex_de.hex_b6.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainShearSymm
import Theorems.hex_6d.hex_4c.Thm_GroundTheory_Automorphic_FourierWhittaker_unipMatrix_mul_uMat_extLow
import Theorems.hex_51.hex_98.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_shear
import Theorems.hex_b9.hex_24.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_shear_symm
import Theorems.hex_c1.hex_3a.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_shear_symm
import Theorems.hex_44.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsLeftInvariant_unipGL_vadd
import Theorems.hex_23.hex_c0.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_comp_addEquiv
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {k : ℕ} (B : LowPos n k → 𝔸[K])
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : IsLeftInvariant ϕ)
    (g : AdelicGLn.AdelicGL K n) :
    ∫ A in vecDomain K (UPos n k), ϕ (uGL (extLow B + extU A) * g) ∂vecMeasure K (UPos n k) =
      constantTerm k ϕ (uGL (extLow B) * g) := by
  have hrepr : ∀ A, uGL (extLow B + extU A) = unipGL ((shear B).symm A) * uGL (extLow B) := by
    intro A
    refine Units.ext ?_
    rw [Units.val_mul, coe_unipGL, coe_uGL, coe_uGL, unipMatrix_mul_uMat_extLow,
      AddEquiv.apply_symm_apply]
  simp_rw [hrepr, mul_assoc]
  rw [setIntegral_comp_addEquiv (shear B).symm (continuous_shear_symm B) (continuous_shear B)
    (isAddFundamentalDomain_shear_symm B) (f := fun A => ϕ (unipGL A * (uGL (extLow B) * g)))
    fun ξ hξ x => hϕ.unipGL_vadd _ ⟨ξ, hξ⟩ x]
  rfl
end GroundTheory.Automorphic.FourierWhittaker
