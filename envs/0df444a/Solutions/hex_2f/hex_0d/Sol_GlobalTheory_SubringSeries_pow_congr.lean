-- Prove2me | solution 1 for GlobalTheory.SubringSeries.pow_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:16:14.620451+00:00
-- url     : https://prove2.me/submissions/cd5df47c-b994-4e8f-b732-9bd5f2eee8bb

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution {R : Type} [CommRing R] (S : Subring R) (p : ℕ) {P Q y : R} (hQ : Q ∈ S) (hy : y ∈ S)
    (h : P = Q + p * y) {k n : ℕ} (hn : p ^ k ∣ n) : ∃ z ∈ S, P ^ n - Q ^ n = (p : R) ^ (k + 1) * z := by
  obtain ⟨m, rfl⟩ := hn
  have hP : P ∈ S := h ▸ S.add_mem hQ (S.mul_mem (natCast_mem S p) hy)
  have h1 : ((p : ℕ) : S) ∣ (⟨P, hP⟩ : S) - ⟨Q, hQ⟩ := ⟨⟨y, hy⟩, Subtype.ext (by simp [h])⟩
  have h2 := (dvd_sub_pow_of_dvd_sub h1 k).trans (sub_dvd_pow_sub_pow _ _ m)
  obtain ⟨z, hz⟩ := h2
  refine ⟨z, z.2, ?_⟩
  have := congrArg Subtype.val hz
  simpa [pow_mul] using this
end GlobalTheory.SubringSeries
