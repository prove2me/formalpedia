-- Prove2me | solution 3 for GlobalTheory.HilbertNinety.mapS_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:16:10.109087+00:00
-- url     : https://prove2.me/submissions/ffb8f204-c503-4af4-a170-e92d43d6307f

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
theorem solution (s : F' ≃ₐ[F] F') {n : ℕ} (j : ℕ) (x : Matrix (Fin n) (Fin n) F') :
    x.map ⇑(s ^ (j + 1)) = (x.map s).map ⇑(s ^ j) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold x.map; try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
