-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_coprimeRat__pow_pow_128430f34803
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:16:23.025507+00:00
-- url     : https://prove2.me/submissions/709ebf0c-0a4e-4f67-bf75-ee8ff0ea8f0a

import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Mathlib
import Mathlib.Tactic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]
theorem _root_.solution (ϖ : O) (P Q : PowerSeries O) (h : CoprimeRat ϖ P Q) (m n : ℕ) :
    CoprimeRat ϖ (P ^ m) (Q ^ n)  := by
  have mul : ∀ A B C : PowerSeries O, CoprimeRat ϖ A B → CoprimeRat ϖ A C → CoprimeRat ϖ A (B * C) := by
    rintro A B C' ⟨N, a, b, h1⟩ ⟨M, c, d, h2⟩
    refine ⟨N + M, a * c * A + a * d * C' + b * B * c, b * d, ?_⟩
    rw [pow_add, map_mul, ← h1, ← h2]; ring
  have symm : ∀ A B : PowerSeries O, CoprimeRat ϖ A B → CoprimeRat ϖ B A := by
    rintro A B ⟨N, a, b, h1⟩
    exact ⟨N, b, a, by rw [add_comm]; exact h1⟩
  have pw : ∀ A B : PowerSeries O, CoprimeRat ϖ A B → ∀ n, CoprimeRat ϖ A (B ^ n) := by
    intro A B h n
    induction n with
    | zero => exact ⟨0, 0, 1, by simp⟩
    | succ n ih => rw [pow_succ]; exact mul _ _ _ ih h
  exact pw _ _ (symm _ _ (pw _ _ (symm _ _ h) m)) n



