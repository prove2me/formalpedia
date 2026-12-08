-- Prove2me | solution 3 for Formalism.MainNotions.flipOneThree.Pf.qc_midOf_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:18.202913+00:00
-- url     : https://prove2.me/submissions/499703cc-5b11-4a15-93f8-e7a234a3fca4

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
theorem solution (r : ℕ) : midOf (0 : Fin (r + 1 + 1)) = none := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold none; first | rfl | simp_all | ring | omega | grind | aesop)
