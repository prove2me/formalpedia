-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.intAd_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:21:00.380149+00:00
-- url     : https://prove2.me/submissions/1f9340d0-afbf-4c55-b3f3-80f1f0aa7b71

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fb.hex_67.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_approx
import Theorems.hex_ce.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_val_R
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution (N : ℕ) (hN : 1 ≤ N) (y : Af F) (hy : y ∈ Formalism.UG.intAd F) :
    ∃ a : 𝓞 F, ∃ z ∈ Formalism.UG.intAd F, y = algebraMap F (Af F) (algebraMap (𝓞 F) F a) + (N : Af F) * z := by
  have hN0 : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨a, ha⟩ := Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory.AdeleIntA.exists_approx (R := 𝓞 F) (K := F) y (fun v => hy v)
    (N : 𝓞 F) hN0
  refine ⟨a, algebraMap F (Af F) ((N : F)⁻¹) * (y - algebraMap F (Af F) (algebraMap (𝓞 F) F a)), fun v => ?_, ?_⟩
  · show algebraMap F (v.adicCompletion F) ((N : F)⁻¹) *
      (y v - algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) ∈ v.adicCompletionIntegers F
    have e1 : ((N : F))⁻¹ = (algebraMap (𝓞 F) F (N : 𝓞 F))⁻¹ := by rw [map_natCast]
    rw [e1, HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, map_inv₀, map_inv₀,
      Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory.AdeleIntA.val_R]
    have hv0 : v.intValuation (N : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hN0
    calc (v.intValuation (N : 𝓞 F))⁻¹ * Valued.v (y v - algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a))
        ≤ (v.intValuation (N : 𝓞 F))⁻¹ * v.intValuation (N : 𝓞 F) := mul_le_mul' le_rfl (ha v)
      _ = 1 := inv_mul_cancel₀ hv0
  · have h1 : (N : Af F) * algebraMap F (Af F) ((N : F)⁻¹) = 1 := by
      rw [← map_natCast (algebraMap F (Af F)), ← map_mul, mul_inv_cancel₀ hNF, map_one]
    rw [← mul_assoc, h1, one_mul]
    ring
end PI.IwaMeasEx.Nrm
