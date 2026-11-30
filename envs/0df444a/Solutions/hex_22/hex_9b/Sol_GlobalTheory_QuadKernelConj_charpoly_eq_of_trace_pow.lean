-- Prove2me | solution 1 for GlobalTheory.QuadKernelConj.charpoly_eq_of_trace_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:50:12.946429+00:00
-- url     : https://prove2.me/submissions/3188931d-e2ae-4de3-87a2-3432e4fcfa10

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a8.hex_ea.Def_GroundTheory_GlobalFields_Artin_LogCharpoly
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEq
import Theorems.hex_53.hex_94.Thm_GroundTheory_Global_reverse_charpoly_eq_of_trace_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.QuadKernelConj
namespace GlobalTheory.QuadKernelConj
theorem _root_.solution {k : Type} [Field k] [CharZero k] {n : ℕ} (A B : Matrix (Fin n) (Fin n) k)
    (h : ∀ m : ℕ, (A ^ m).trace = (B ^ m).trace) : A.charpoly = B.charpoly := by
  have h1 := GroundTheory.Global.reverse_charpoly_eq_of_trace_pow_eq (Matrix.toLin' A) (Matrix.toLin' B)
    (fun m _ => by
      rw [← Matrix.toLin'_pow, ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, h m])
  rw [Matrix.charpoly_toLin', Matrix.charpoly_toLin', Polynomial.reverse, Polynomial.reverse,
    Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at h1
  have h2 := congrArg (Polynomial.reflect (Fintype.card (Fin n))) h1
  rwa [Polynomial.reflect_reflect, Polynomial.reflect_reflect] at h2
end GlobalTheory.QuadKernelConj
