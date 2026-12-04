-- Prove2me | solution 1 for Formalism.L2.SG.Pf.nt_int_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:40:14.206157+00:00
-- url     : https://prove2.me/submissions/138c1c22-30a8-4d39-8fc2-bf731229e1b4

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_d5.hex_91.Thm_Formalism_L2_SG_Pf_nt_absEmb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (a : 𝓞 I.E) (h : ∀ v, ‖I.φ v (a : I.E)‖ < 1) : a = 0 := by
  classical
  have hσ : ∀ σ : I.E →ₐ[ℚ] ℂ, ‖σ (a : I.E)‖ < 1 := fun σ => by
    obtain ⟨v, hv⟩ := nt_absEmb I σ.toRingHom
    exact (hv a).trans_lt (h v)
  have hn := Algebra.norm_eq_prod_embeddings ℚ ℂ (a : I.E)
  let σ0 : I.E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hlt : ‖∏ σ : I.E →ₐ[ℚ] ℂ, σ (a : I.E)‖ < 1 := by
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ0)]
    have hle : ∏ σ ∈ Finset.univ.erase σ0, ‖σ (a : I.E)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun σ _ => (hσ σ).le)
    calc ‖σ0 (a : I.E)‖ * ∏ σ ∈ Finset.univ.erase σ0, ‖σ (a : I.E)‖ ≤ ‖σ0 (a : I.E)‖ * 1 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hσ σ0
  rw [← hn, ← Algebra.coe_norm_int] at hlt
  have hz : Algebra.norm ℤ a = 0 := by
    have : |(Algebra.norm ℤ a : ℝ)| < 1 := by
      have e : ‖(algebraMap ℚ ℂ ((Algebra.norm ℤ a : ℤ) : ℚ))‖ = |(Algebra.norm ℤ a : ℝ)| := by
        rw [map_intCast, Complex.norm_intCast]
      rw [← e]; exact hlt
    have : |Algebra.norm ℤ a| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  exact (Algebra.norm_eq_zero_iff).1 hz
end Formalism.L2.SG.Pf
