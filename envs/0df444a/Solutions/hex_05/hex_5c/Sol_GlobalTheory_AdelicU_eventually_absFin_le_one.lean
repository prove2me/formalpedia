-- Prove2me | solution 1 for GlobalTheory.AdelicU.eventually_absFin_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:47:23.340243+00:00
-- url     : https://prove2.me/submissions/028f354a-111b-4bf4-8231-247fdc9ee277

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_AdelicU_absFin_add_le
import Theorems.hex_64.hex_89.Thm_GlobalTheory_AdelicU_absFin_tmul_le
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicU
theorem _root_.solution (z : AF F ⊗[F] E) :
    ∀ᶠ v in Filter.cofinite, absFin F v (compFin F E v z) ≤ 1 := by
  induction z using TensorProduct.induction_on with
  | zero => exact Filter.Eventually.of_forall fun v => by rw [map_zero, absFin_zero]; exact zero_le
  | add x y hx hy =>
    exact (hx.and hy).mono fun v h => by
      rw [map_add]
      exact (absFin_add_le F v _ _).trans (max_le h.1 h.2)
  | tmul a x =>
    have hxa : IsAlgebraic ℤ x := by
      first
        | exact Algebra.IsAlgebraic.isAlgebraic x
        | exact (IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨m, hm, hint⟩ := hxa.exists_integral_multiple
    have hmF : (m : F) ≠ 0 := Int.cast_ne_zero.2 hm
    have hxe : (m : F)⁻¹ • (m • x) = x := by
      rw [← Int.cast_smul_eq_zsmul F m x, smul_smul, inv_mul_cancel₀ hmF, one_smul]
    refine (sndA F ((m : F)⁻¹ • a)).2.mono fun v hv => ?_
    have e1 : compFin F E v (a ⊗ₜ[F] x) = evFin F v ((m : F)⁻¹ • a) ⊗ₜ[F] (m • x) := by
      have e0 : compFin F E v (a ⊗ₜ[F] x) = evFin F v a ⊗ₜ[F] x := rfl
      rw [e0, map_smul, TensorProduct.smul_tmul, hxe]
    rw [e1]
    refine (absFin_tmul_le F v _ (⟨m • x, hint⟩ : 𝓞 E)).trans ?_
    have hv' : Valued.v (evFin F v ((m : F)⁻¹ • a)) ≤ 1 := hv
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact Valued.toNormedField.norm_le_one_iff.2 hv'
end GlobalTheory.AdelicU
