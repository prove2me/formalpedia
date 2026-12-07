-- Prove2me | solution 2 for Formalism.HermitianLattices.Ext.L3.NormLifting.mem_fixSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:27.088223+00:00
-- url     : https://prove2.me/submissions/848ff394-ee1e-4226-bb63-e5dc2ab87f1a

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
  exact Iff.rfl
