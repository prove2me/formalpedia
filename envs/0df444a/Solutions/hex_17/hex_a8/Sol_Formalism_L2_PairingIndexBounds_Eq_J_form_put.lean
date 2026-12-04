-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.form_put
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:44:15.448202+00:00
-- url     : https://prove2.me/submissions/141e9e8e-bd96-44f6-b560-6457acdb29dc

import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Definitions.hex_8e.hex_b2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_OneEntryMem
import Theorems.hex_8d.hex_4a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_ent_putL
import Theorems.hex_86.hex_12.Thm_Formalism_L2_Ker_formV_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
variable {n : Type} [Fintype n] [DecidableEq n] {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (L : PeriodPair) (y : n → Fin N' → Fin N → ℂ) (k : Fin N' × Fin N) (x : n → ℂ) :
    formV (Formalism.L2.Th1.F.area L) n N N' y (putL n N N' k x) = matH (hOne L n) (ent k y) x := by
  rw [formV_sum, ← Fintype.sum_prod_type' (f := fun i j => matH (hOne L n) (fun τ => y τ i j)
    (fun τ => putL n N N' k x τ i j))]
  rw [Finset.sum_eq_single k]
  · have : (fun τ => putL n N N' k x τ k.1 k.2) = x := by
      have := ent_putL k k x
      rw [if_pos rfl] at this
      exact this
    rw [this]
    rfl
  · intro p _ hp
    have : (fun τ => putL n N N' k x τ p.1 p.2) = 0 := by
      have := ent_putL k p x
      rw [if_neg hp] at this
      exact this
    rw [this, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.L2.PairingIndexBounds.Eq.J
