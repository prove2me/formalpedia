-- Prove2me | solution 3 for GlobalTheory.Cube.restrictDeg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:34.085105+00:00
-- url     : https://prove2.me/submissions/f0103478-4371-4f5c-8aa3-8a84c32252d8

import Mathlib
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RangeRestrictCompSubtypeOfOrthogonalOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits HomologicalComplex TensorProduct
universe v u
open GlobalTheory
open GlobalTheory.Cube
variable {ι : Type} {R : Type u} [Ring R]
theorem solution (A : Cube.{v} ι R) (p : ℕ) (x : ∀ s, A.obj s)
    (s : {s : Finset ι // s.card = p}) : restrictDeg A p x s = x s.1 := by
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
  | (try unfold restrictDeg; first | rfl | simp_all | ring | omega | grind | aesop)
