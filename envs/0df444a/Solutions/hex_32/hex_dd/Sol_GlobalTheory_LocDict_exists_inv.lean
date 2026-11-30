-- Prove2me | solution 1 for GlobalTheory.LocDict.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:14:14.098198+00:00
-- url     : https://prove2.me/submissions/27aebd66-9af4-4d84-b013-150f2069a4cb

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Theorems.hex_06.hex_35.Thm_P2M_GlobalTheory_LocDict_algebraMap_apply__57035636112c
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_bb.Thm_Formalism_UG_P_afsplitI_eval
import Theorems.hex_45.hex_27.Thm_Formalism_UG_P_afsplitI_mem_intAd
import Theorems.hex_60.hex_c2.Thm_Formalism_UG_P_afsplitI_mul
import Theorems.hex_52.hex_e1.Thm_Formalism_UG_P_csApprox_val_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LocDict
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace GlobalTheory.LocDict
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (ha : a ∉ v.asIdeal) :
    ∃ u ∈ intAd F, u * algebraMap (𝓞 F) 𝔸 a = afsplitI v 1 := by
  have hval : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) = 1 := by
    rw [csApprox_val_int]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 ha
  have hne : algebraMap (𝓞 F) (v.adicCompletion F) a ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact zero_ne_one hval
  have heval := afsplitI_eval v (algebraMap (𝓞 F) 𝔸 a)
  rw [GlobalTheory.LocDict.algebraMap_apply'] at heval
  refine ⟨afsplitI v (algebraMap (𝓞 F) (v.adicCompletion F) a)⁻¹, afsplitI_mem_intAd v _ ?_, ?_⟩
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hval, inv_one]
  · calc afsplitI v (algebraMap (𝓞 F) (v.adicCompletion F) a)⁻¹ * algebraMap (𝓞 F) 𝔸 a
        = afsplitI v (algebraMap (𝓞 F) (v.adicCompletion F) a)⁻¹ *
            (afsplitI v 1 * algebraMap (𝓞 F) 𝔸 a) := by
          rw [← mul_assoc, ← afsplitI_mul, mul_one]
      _ = afsplitI v 1 := by rw [← heval, ← afsplitI_mul, inv_mul_cancel₀ hne]
end GlobalTheory.LocDict
