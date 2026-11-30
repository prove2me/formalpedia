-- Prove2me | Definitions.hex_72.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionNormOneConjugate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:58:31.785052+00:00
-- url     : https://prove2.me/theorems/724f0f56-8428-55c7-a690-d11a98aa3b38
-- title:
--   Quaternion Norm One Conjugate
-- statement:
--   Definitions and structural lemmas for Quaternion Norm One Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionNormOneConjugate.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
namespace GlobalTheory.CompanionTheory.PlaneSA.ConjQ
section Coord
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d β : F}
def pureAdd (x b : Q d β K) : Q d β K := ⟨0, x.imI + b.imI, x.imJ + b.imJ, x.imK + b.imK⟩
def pureSub (x b : Q d β K) : Q d β K := ⟨0, x.imI - b.imI, x.imJ - b.imJ, x.imK - b.imK⟩
end Coord
end GlobalTheory.CompanionTheory.PlaneSA.ConjQ


