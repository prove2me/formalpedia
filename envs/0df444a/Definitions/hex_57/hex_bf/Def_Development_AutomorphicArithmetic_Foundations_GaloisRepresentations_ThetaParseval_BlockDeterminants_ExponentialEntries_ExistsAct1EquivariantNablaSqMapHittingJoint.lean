-- Prove2me | Definitions.hex_57.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExistsAct1EquivariantNablaSqMapHittingJoint
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExistsAct1EquivariantNablaSqMapHittingJoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:21:43.215724+00:00
-- url     : https://prove2.me/theorems/57bfeacb-9c00-5a84-b076-c170f7134af8
-- title:
--   Exists Act1 Equivariant Nabla Sq Map Hitting Joint
-- statement:
--   Definitions and structural lemmas for Exists Act1 Equivariant Nabla Sq Map Hitting Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExistsAct1EquivariantNablaSqMapHittingJoint.lean

import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions UpperTheory.TP.RP
namespace UpperTheory.TP.RP
noncomputable def sAlg {n d : ℕ} (h : n ≤ d) : MvPolynomial (Fin n × Fin n) ℂ →ₐ[ℂ] PP n d :=
  aeval fun v => xv v.1 (Fin.castLE h v.2)
end UpperTheory.TP.RP


