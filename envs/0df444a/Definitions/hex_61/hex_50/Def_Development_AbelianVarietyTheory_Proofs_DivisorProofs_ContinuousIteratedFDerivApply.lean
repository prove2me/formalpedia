-- Prove2me | Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:47:02.924646+00:00
-- url     : https://prove2.me/theorems/61505ff4-0c04-569e-87a7-3f27f036464a
-- title:
--   Continuous Iterated FDeriv Apply
-- statement:
--   Definitions and structural lemmas for Continuous Iterated FDeriv Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedFDerivApply.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory.SchwInt
noncomputable def iterEvalCLM {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (x : V) :
    SchwartzMap V ℂ →L[ℂ] ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (fun f => iteratedFDeriv ℝ n f x)
    (fun f g => by
      show iteratedFDeriv ℝ n (⇑f + ⇑g) x = _
      exact iteratedFDeriv_add_apply (f.smooth n).contDiffAt (g.smooth n).contDiffAt)
    (fun a f => by
      show iteratedFDeriv ℝ n (a • ⇑f) x = _
      exact iteratedFDeriv_const_smul_apply (f.smooth n).contDiffAt)
    ⟨{(0, n)}, 1, zero_le_one, fun f => by
      simpa [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply] using f.le_seminorm ℂ 0 n x⟩
end GlobalTheory.SchwInt


