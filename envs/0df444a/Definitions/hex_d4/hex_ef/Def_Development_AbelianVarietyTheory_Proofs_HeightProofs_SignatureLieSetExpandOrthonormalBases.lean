-- Prove2me | Definitions.hex_d4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBases
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBases
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:51:44.373879+00:00
-- url     : https://prove2.me/theorems/d4ef7374-1ae0-5ad0-a6af-6fd0c0b3501c
-- title:
--   Signature Lie Set Expand Orthonormal Bases
-- statement:
--   Definitions and structural lemmas for Signature Lie Set Expand Orthonormal Bases, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignatureLieSetExpandOrthonormalBases.lean

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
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
namespace GlobalTheory.TypeSum.CasBasis.Expand
variable {n : ℕ}
variable {ε : Fin n → Bool}
abbrev tm (U X : Mx n) : Mx n := (trace (U * X)).re • X
abbrev pairTerm (U : Mx n) (p : Fin n × Fin n) : Mx n := U p.1 p.2 • unitE p.1 p.2 + U p.2 p.1 • unitE p.2 p.1
end GlobalTheory.TypeSum.CasBasis.Expand
namespace GlobalTheory.TypeSum.CasBasis
end GlobalTheory.TypeSum.CasBasis


