-- Prove2me | solution 1 for GlobalTheory.PairDual.mem_inv_diffE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:16:28.928472+00:00
-- url     : https://prove2.me/submissions/0735e2fd-4680-4509-b0d5-f8805d8ae4a8

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_89.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFormMemInverseDifferent
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_93.hex_84.Thm_GlobalTheory_TauLat_mem_one_iff
import Theorems.hex_97.hex_d6.Thm_GlobalTheory_WittLow_mem_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.PairDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PairDual
theorem _root_.solution {t : E} (h : ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * t))) :
    t ∈ (GlobalTheory.UnrEuler.diffE E)⁻¹ := by
  rw [GlobalTheory.UnrEuler.diffE, coeIdeal_differentIdeal ℤ ℚ E, inv_inv,
    FractionalIdeal.mem_dual (@one_ne_zero (FractionalIdeal (𝓞 E)⁰ E) _ _ _)]
  intro a ha
  obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  rw [Algebra.traceForm_apply, mul_comm]
  exact IsIntegrallyClosed.isIntegral_iff.1 (h o)
end GlobalTheory.PairDual
