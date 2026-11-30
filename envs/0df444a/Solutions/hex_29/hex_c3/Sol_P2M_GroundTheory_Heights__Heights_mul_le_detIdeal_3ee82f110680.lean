-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_mul_le_detIdeal_3ee82f110680
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:07.557743+00:00
-- url     : https://prove2.me/submissions/a316201d-2789-4562-b253-efe69d0c7ddc

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
import Theorems.hex_dd.hex_18.Thm_P2M_GroundTheory_Heights__Heights_consZero_zero_4593d90907d0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {r : ℕ} (E : Submodule (𝓞 K) (Fin (r + 1) → 𝓞 K)) :
    E.map (LinearMap.proj 0) * detIdeal (E.comap (consZero r)) ≤ detIdeal E := by
  rw [Ideal.mul_le]
  intro a ha d hd
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp ha
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨v', hv', rfl⟩ := hd
    let v : Fin (r + 1) → Fin (r + 1) → 𝓞 K := Fin.cons w (fun k ↦ consZero r (v' k))
    have hv : ∀ i, v i ∈ E := by
      intro i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · exact hw
      · exact hv' k
    have hdet : (Matrix.of v).det = w 0 * (Matrix.of v').det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simp only [v, of_apply, Fin.cons_zero, Fin.cons_succ, consZero_zero, Fin.succAbove_zero,
        Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      congr 2
    rw [LinearMap.proj_apply, ← hdet]
    exact det_mem_detIdeal E v hv
  | zero => rw [mul_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ c hx
end GroundTheory.Heights₂.Heights
