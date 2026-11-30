-- Prove2me | Definitions.hex_db.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapTorusSurjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapTorusSurjective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:12.953277+00:00
-- url     : https://prove2.me/theorems/db2026ea-9f07-415e-a1c8-d24ba0f9bd37
-- title:
--   Norm Map Torus Surjective
-- statement:
--   Definitions and structural lemmas for Norm Map Torus Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapTorusSurjective.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc GroundTheory.LocalField Topology
open Matrix
namespace GlobalTheory.CompanionTheory.LocTop
section Field
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (n : ℕ)
def intMat : Set (Matrix (Fin n) (Fin n) F) := {X | ∀ i j, X i j ∈ intO F}
variable [T2Space F]
end Field
section Twisted
variable {k E : Type} [Field k] [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [Algebra k E]
end Twisted
end GlobalTheory.CompanionTheory.LocTop


