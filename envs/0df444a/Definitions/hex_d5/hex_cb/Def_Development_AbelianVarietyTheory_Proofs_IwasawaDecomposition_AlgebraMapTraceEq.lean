-- Prove2me | Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapTraceEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapTraceEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:18.385739+00:00
-- url     : https://prove2.me/theorems/d5cb4fb5-d658-5182-8929-294304a45f00
-- title:
--   Algebra Map Trace Eq
-- statement:
--   Definitions and structural lemmas for Algebra Map Trace Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraMapTraceEq.lean

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair GlobalTheory.IntTerm Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG LieU perpS)
namespace GlobalTheory.RelFlag
section Space
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
def endMat (S : HSpace E) (Y : S.V →ₗ[E] S.V) : Matrix (Fin S.rank) (Fin S.rank) E :=
  LinearMap.toMatrix S.frame S.frame Y
variable (F : FlagG S r T)
variable {F}
end Space
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.RelFlag


