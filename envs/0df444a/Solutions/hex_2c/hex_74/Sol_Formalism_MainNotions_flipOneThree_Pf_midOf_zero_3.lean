-- Prove2me | solution 3 for Formalism.MainNotions.flipOneThree.Pf.midOf_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:21.396628+00:00
-- url     : https://prove2.me/submissions/596a1cd0-7ae4-489f-90b8-b605f8d9bae5

import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Definitions.hex_ac.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfWtPQCast
import Definitions.hex_6c.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYDPsiMonomial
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
