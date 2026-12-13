-- Prove2me | solution 3 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.mem_Xi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:48:11.979261+00:00
-- url     : https://prove2.me/submissions/5cc78de1-fa66-403e-986c-b7fe0c938e74

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
theorem solution {X : ℤ → Submodule LL D} {f : Amb LL Ks D} :
    f ∈ Xi Ks X ↔ ∀ i, cf f i ∈ (X i).baseChange Ks := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold baseChange; first | tauto | simp_all | grind | aesop)
