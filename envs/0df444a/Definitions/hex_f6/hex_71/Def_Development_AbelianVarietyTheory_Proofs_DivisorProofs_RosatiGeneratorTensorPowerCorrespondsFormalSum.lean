-- Prove2me | Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorTensorPowerCorrespondsFormalSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiGeneratorTensorPowerCorrespondsFormalSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:13:39.185346+00:00
-- url     : https://prove2.me/theorems/f671f152-e2cb-5499-8d63-c243625db1db
-- title:
--   Rosati Generator Tensor Power Corresponds Formal Sum
-- statement:
--   Definitions and structural lemmas for Rosati Generator Tensor Power Corresponds Formal Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiGeneratorTensorPowerCorrespondsFormalSum.lean

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_7c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.TensRos
open GlobalTheory.TensBal GlobalTheory.TensAct
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
def lamV (u v : Vec r) : Fin 4 → Vec r := ![u + v, u, v, 0]
end GlobalTheory.TensRos


