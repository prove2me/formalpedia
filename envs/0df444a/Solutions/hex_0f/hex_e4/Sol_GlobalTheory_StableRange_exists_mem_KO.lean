-- Prove2me | solution 1 for GlobalTheory.StableRange.exists_mem_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:30.98924+00:00
-- url     : https://prove2.me/submissions/dc04d737-4435-43f0-83d1-63212aa80820

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletion
import Theorems.hex_58.hex_44.Thm_GlobalTheory_StableRange_local_exists_isUnit_det
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory.StableRange
namespace GlobalTheory.StableRange
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (A S C D : Matrix (Fin n) (Fin n) k), A ∈ intM k (Fin n) (Fin n) → S ∈ intM k (Fin n) (Fin n) →
    C ∈ intM k (Fin n) (Fin n) → D ∈ intM k (Fin n) (Fin n) → C * A + D * S = 1 →
    ∃ T ∈ intM k (Fin n) (Fin n), ∃ u ∈ KO k (Fin n), u.val = A + T * S := by
  intro k _ _ _ _ n A S C D hA hS hC hD h
  let ι := algebraMap 𝒪[k] k
  have lift : ∀ X ∈ intM k (Fin n) (Fin n), ∃ X' : Matrix (Fin n) (Fin n) 𝒪[k], ι.mapMatrix X' = X :=
    fun X hX => ⟨fun i j => ⟨X i j, hX i j⟩, rfl⟩
  obtain ⟨A', rfl⟩ := lift A hA
  obtain ⟨S', rfl⟩ := lift S hS
  obtain ⟨C', rfl⟩ := lift C hC
  obtain ⟨D', rfl⟩ := lift D hD
  have hinj : Function.Injective (ι.mapMatrix : Matrix (Fin n) (Fin n) 𝒪[k] → _) := fun X Y hXY => by
    ext i j; exact congrFun (congrFun hXY i) j
  have h' : C' * A' + D' * S' = 1 := hinj (by rw [map_add, map_mul, map_mul, map_one]; exact h)
  obtain ⟨T', hT'⟩ := local_exists_isUnit_det A' S' C' D' h'
  refine ⟨ι.mapMatrix T', fun i j => (T' i j).2,
    Matrix.GeneralLinearGroup.map ι ((Matrix.isUnit_iff_isUnit_det _).2 hT').unit, ⟨_, rfl⟩, ?_⟩
  rw [← map_mul, ← map_add]
  rfl
end GlobalTheory.StableRange
