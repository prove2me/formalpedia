-- Prove2me | solution 3 for Formalism.MainNotions.G.GLWeightTheory.singleConjugation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:52.499844+00:00
-- url     : https://prove2.me/submissions/56f1a2e4-f45f-4d09-b5d7-efef0582f4af

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem solution (E : GLOps n K V) (c i : Fin n) (X : Module.End K V) :
    singleConjugation E c i X = E c i * (X * E i c) := by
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
  | (try unfold singleConjugation; first | rfl | simp_all | ring | omega | grind | aesop)
