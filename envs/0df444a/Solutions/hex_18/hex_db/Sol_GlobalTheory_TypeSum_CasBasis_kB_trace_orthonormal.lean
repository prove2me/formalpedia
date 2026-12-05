-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.kB_trace_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:17.335587+00:00
-- url     : https://prove2.me/submissions/725fd0dc-1cf4-4964-be4b-608202991a33

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal
import Theorems.hex_0a.hex_4c.Thm_GlobalTheory_TypeSum_CasBasis_KOrth_kList_pairwise
import Theorems.hex_18.hex_ef.Thm_GlobalTheory_TypeSum_CasBasis_KOrth_kList_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (i j : Fin (kList ε).length),
    (trace (kB ε i * kB ε j)).re = if i = j then -1 else 0 := by
  intro n ε i j
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, kB, KOrth.kList_self ε _ (List.get_mem _ _)]; simp
  · rw [if_neg hij]
    have hP := List.pairwise_iff_get.mp (KOrth.kList_pairwise ε)
    rcases lt_or_gt_of_ne hij with h | h
    · rw [kB, hP i j h]; simp
    · rw [kB, Matrix.trace_mul_comm, hP j i h]; simp
