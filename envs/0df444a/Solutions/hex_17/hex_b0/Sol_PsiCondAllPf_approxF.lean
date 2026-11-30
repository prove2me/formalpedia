-- Prove2me | solution 1 for PsiCondAllPf.approxF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:51:08.849205+00:00
-- url     : https://prove2.me/submissions/97963a33-f699-4673-9ce8-2178cf65209a

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f3.hex_1a.Thm_PIW_AdelClassFin_DictRing_af_approx
import Theorems.hex_24.hex_cd.Thm_PIW_AdelClassFin_DictRing_af_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable {F : Type} [Field F] [NumberField F]
namespace PsiCondAllPf
theorem _root_.solution (a0 : Af F) : ∃ y : F, a0 - algebraMap F (Af F) y ∈ Formalism.UG.intAd F := by
  obtain ⟨m, hm, hma⟩ := PIW.AdelClassFin.DictRing.af_denom a0
  obtain ⟨β, y', hy', he⟩ := PIW.AdelClassFin.DictRing.af_approx _ hma m hm
  refine ⟨(m : F)⁻¹ * algebraMap (𝓞 F) F β, ?_⟩
  have hmi : algebraMap F (Af F) ((m : F)⁻¹) * (m : Af F) = 1 := by
    rw [← map_natCast (algebraMap F (Af F)) m, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), map_one]
  have hβ : algebraMap (𝓞 F) (Af F) β = algebraMap F (Af F) (algebraMap (𝓞 F) F β) := rfl
  have e : a0 - algebraMap F (Af F) ((m : F)⁻¹ * algebraMap (𝓞 F) F β) = y' := by
    rw [map_mul, ← hβ]
    linear_combination (algebraMap F (Af F) ((m : F)⁻¹)) * he - (a0 - y') * hmi
  rw [e]; exact hy'
end PsiCondAllPf
