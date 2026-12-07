-- Prove2me | solution 1 for GlobalTheory.LatAlmostStd.IntSupp.inv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:11:46.387704+00:00
-- url     : https://prove2.me/submissions/206fc2f6-49e0-4d2a-bf66-1f1299f8edf0

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntSmulMemOfFg
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatAlmostStd
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.LatAlmostStd
namespace IntSupp
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {α : Af F} (hα : IntSupp v α) {N : ℤ}
    (hN : (N : 𝓞 F) ∉ v.asIdeal) : IntSupp v ((N : F)⁻¹ • α) := by
  have h : ∀ w, ¬ w = v → evalV F w ((N : F)⁻¹ • α) = 0 := fun w hw => by
    rw [map_smul, hα.2 w hw, smul_zero]
  refine ⟨fun w => ?_, h⟩
  by_cases hw : w = v
  · subst hw
    rw [map_smul, Algebra.smul_def]
    refine mul_mem ?_ (hα.1 w)
    have h2 : Valued.v (algebraMap F (Fv F w) (N : F)⁻¹) = w.valuation F (N : F)⁻¹ :=
      w.valuedAdicCompletion_eq_valuation' _
    have h3 : w.valuation F (N : F) = 1 := by
      have h4 : w.valuation F (algebraMap (𝓞 F) F N) ≤ 1 := w.valuation_le_one _
      have h5 : ¬ w.valuation F (algebraMap (𝓞 F) F N) < 1 := mt (w.valuation_lt_one_iff_mem _).1 hN
      rw [map_intCast] at h4 h5
      exact le_antisymm h4 (not_lt.1 h5)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, h2, map_inv₀, h3, inv_one]
  · rw [h w hw]; exact zero_mem _
end IntSupp
end GlobalTheory.LatAlmostStd
