-- Prove2me | solution 1 for GlobalTheory.LeviIso.Range.proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:10:37.152522+00:00
-- url     : https://prove2.me/submissions/0450ebe6-3633-4cdb-ac75-04212f13512b

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIsotropicFlagSelfAdjointLeviIffBlock
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ inUJ Jm_mul_self Jm_conjTranspose)
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.Range
variable {n n₀ a : ℕ} {j : Fin a → ℕ} {ε : Fin n → Bool} {ε₀ : Fin n₀ → Bool}
  {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ} {B₀ : Matrix (Fin n) (Fin n₀) ℂ}
  {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.LeviIso.Range
theorem _root_.solution (h : IsFrame ε ε₀ B B₀) (u : ∀ i, Fin (j i) → ℂ) (k : Fin a) :
    (B k)ᴴ *ᵥ ∑ l, B l *ᵥ u l = u k := by
  rw [Matrix.mulVec_sum, Finset.sum_eq_single k]
  · rw [Matrix.mulVec_mulVec, h.1 k, Matrix.one_mulVec]
  · intro l _ hl
    rw [Matrix.mulVec_mulVec, h.2.1 k l (Ne.symm hl), Matrix.zero_mulVec]
  · intro hk
    exact absurd (Finset.mem_univ k) hk
end GlobalTheory.LeviIso.Range
