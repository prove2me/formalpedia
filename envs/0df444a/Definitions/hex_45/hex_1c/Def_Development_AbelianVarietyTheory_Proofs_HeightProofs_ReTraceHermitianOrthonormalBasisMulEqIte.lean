-- Prove2me | Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:20.810024+00:00
-- url     : https://prove2.me/theorems/451cecd0-beed-5b7c-b888-38b7a5ac101e
-- title:
--   Re Trace Hermitian Orthonormal Basis Mul Eq Ite
-- statement:
--   Definitions and structural lemmas for Re Trace Hermitian Orthonormal Basis Mul Eq Ite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
namespace GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}
def B (X Y : Mx n) : ℝ := (trace (X * Y)).re
def f (p : Fin n × Fin n) : List (Mx n) :=
  [invSqrtTwo • (unitE p.1 p.2 + unitE p.2 p.1), (invSqrtTwo * Complex.I) • (unitE p.1 p.2 - unitE p.2 p.1)]
end GlobalTheory.TypeSum.CasBasis.PB
namespace GlobalTheory.TypeSum.CasBasis
end GlobalTheory.TypeSum.CasBasis
end


