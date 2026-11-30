-- Prove2me | solution 1 for GlobalTheory.NilCov.ipL_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:13:33.898368+00:00
-- url     : https://prove2.me/submissions/5ace4a0d-f6aa-4db9-9f16-c76e38727c06

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Theorems.hex_a4.hex_5f.Thm_GlobalTheory_NilCov_inG_sub_inv
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_NilCov_ipL_sub_inv
import Theorems.hex_8d.hex_1a.Thm_GlobalTheory_NilCov_ipL_eq_zero_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCov
variable {n : ℕ} {ε : Fin n → Bool}
variable {d : ℕ} {E : Fin d → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.NilCov
theorem _root_.solution
    (hE : ∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) (hG : ∀ i, inG ε (E i))
    {B : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hB : ∀ X ∈ B, Jm ε * Xᴴ * Jm ε ∈ B) {s : Set (Fin d)}
    (hs : ∀ X, X ∈ B ∧ inG ε X → X ∈ Submodule.span ℝ (E '' s)) {i : Fin d} (hi : i ∉ s)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ B) : ipL (E i) X = 0 := by
  have hZ : X - Jm ε * Xᴴ * Jm ε ∈ Submodule.span ℝ (E '' s) :=
    hs _ ⟨B.sub_mem hX (hB X hX), inG_sub_inv X⟩
  have h0 := ipL_eq_zero_of_mem_span hE hi hZ
  rw [ipL_sub_inv (hG i)] at h0
  linarith
end GlobalTheory.NilCov
