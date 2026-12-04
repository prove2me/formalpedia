-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.isWt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:42.810571+00:00
-- url     : https://prove2.me/submissions/4c62f650-2218-4fd4-aa57-40a6616135f6

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_f2.hex_be.Thm_GlobalTheory_LeviCut_GridScalarProof_isWt_shift
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} (he : GlRel N e) {c d : ℕ} (hc : c < N) (hd : d < N)
    {μ : ℕ → ℤ} {x : V} (hx : IsWt N e μ x) (k : ℕ) :
    IsWt N e (fun m => μ m + (k : ℤ) * ((if m = c then 1 else 0) - (if m = d then 1 else 0))) ((e c d ^ k) x) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := isWt_shift he hc hd ih
    have hf : (fun m => μ m + ((k + 1 : ℕ) : ℤ) * ((if m = c then 1 else 0) - (if m = d then 1 else 0))) =
        (fun m => (μ m + (k : ℤ) * ((if m = c then 1 else 0) - (if m = d then 1 else 0))) +
          ((if m = c then 1 else 0) - (if m = d then 1 else 0))) := by
      funext m; push_cast; ring
    rw [hf]; exact h
end GlobalTheory.LeviCut.GridScalarProof
