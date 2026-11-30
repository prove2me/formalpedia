-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:14:39.242714+00:00
-- url     : https://prove2.me/submissions/843067f9-fc9d-41a9-a418-750b8bf7c865

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_f6.hex_f2.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_span_all
import Theorems.hex_68.hex_08.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_span_I
import Theorems.hex_9b.hex_a4.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_mem_of_spans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution (S : Finset (Fin d)) {a : ℕ} (g₀ : R0 K n d S) (g : Fin a → R0 K n d S)
    (hg : g₀ ∈ I0 n K S ∨ ∃ k, g k ∈ I0 n K S) :
    omMap (incl le_top) a (form K g₀ g) ∈ goodSpan K n d S a := by
  rcases hg with h | ⟨k, hk⟩
  · exact mem_of_spans S True (fun _ => False) (Or.inl trivial) g₀ (span_I S _ h) g
      fun i => span_all S (by simp) _
  · refine mem_of_spans S False (fun i => i = k) (Or.inr ⟨k, rfl⟩) g₀ (span_all S (by simp) _) g fun i => ?_
    by_cases e : i = k
    · subst e
      exact span_I S _ hk
    · exact span_all S e _
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
