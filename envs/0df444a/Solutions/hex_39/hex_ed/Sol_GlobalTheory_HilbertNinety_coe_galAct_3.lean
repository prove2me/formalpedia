-- Prove2me | solution 3 for GlobalTheory.HilbertNinety.coe_galAct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:58.778946+00:00
-- url     : https://prove2.me/submissions/519eb2e8-09dd-4595-bbf7-00215402b2a4

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
theorem solution (s : F' ≃ₐ[F] F') {n : ℕ} (x : GL (Fin n) F') :
    ((galAct F F' n s x : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') = (x : Matrix (Fin n) (Fin n) F').map s := by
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
  | (try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
