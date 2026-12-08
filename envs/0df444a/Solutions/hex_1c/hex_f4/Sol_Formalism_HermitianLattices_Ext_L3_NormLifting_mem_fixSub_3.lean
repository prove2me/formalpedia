-- Prove2me | solution 3 for Formalism.HermitianLattices.Ext.L3.NormLifting.mem_fixSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:37.100553+00:00
-- url     : https://prove2.me/submissions/e2556108-6f2a-4fbf-9a95-29a2367e7a24

import Mathlib
import Definitions.hex_79.hex_db.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFiberMulCardRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.NormLifting
variable {A : Type*} [CommRing A] (σ : A →+* A) (I : Ideal A)
theorem solution {w : A} : w ∈ fixSub σ I ↔ w ∈ I ∧ σ w = w := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fixSub; first | tauto | simp_all | grind | aesop)
