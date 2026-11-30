-- Prove2me | solution 1 for GlobalTheory.OntoLinAlg.eq_zero_of_mem_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:20.988524+00:00
-- url     : https://prove2.me/submissions/2c874baa-8e13-4df6-b35d-b2eb17425bd5

import Mathlib
import Definitions.hex_41.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_DecompOfNormalStatement
import Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfMemBoth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.OntoLinAlg
open Formalism.IndefR.U2
variable {I A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
namespace GlobalTheory.OntoLinAlg
theorem _root_.solution {K : Submodule ℂ A} {z : A} (h1 : z ∈ K) (h2 : z ∈ Kᗮ) : z = 0 := by
  have := (Submodule.mem_orthogonal _ _).mp h2 z h1
  exact inner_self_eq_zero.mp this
end GlobalTheory.OntoLinAlg
