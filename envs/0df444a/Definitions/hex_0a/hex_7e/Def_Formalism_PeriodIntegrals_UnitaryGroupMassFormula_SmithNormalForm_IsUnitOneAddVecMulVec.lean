-- Prove2me | Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:05:18.197228+00:00
-- url     : https://prove2.me/theorems/0a7eb2d5-3446-4776-9b8f-d1e830f7ad6d
-- title:
--   Is Unit One Add Vec Mul Vec
-- statement:
--   Definitions and structural lemmas for Is Unit One Add Vec Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SmithNormalForm/IsUnitOneAddVecMulVec.lean

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R]
section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def Eqv (A B : Matrix ι ι R) : Prop :=
  ∃ U V : Matrix ι ι R, IsUnit U ∧ IsUnit V ∧ U * A * V = B
def two (i j : ι) (p q r s : R) : Matrix ι ι R := fun a =>
  if a = i then p • Pi.single i 1 + q • Pi.single j 1
  else if a = j then r • Pi.single i 1 + s • Pi.single j 1
  else Pi.single a 1
end General
section Block
variable {n : ℕ}
def blk (b : R) (D : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun a c => Fin.cases (Fin.cases b (fun _ => 0) c) (fun i => Fin.cases 0 (fun k => D i k) c) a
end Block
end PI.SmithWork


