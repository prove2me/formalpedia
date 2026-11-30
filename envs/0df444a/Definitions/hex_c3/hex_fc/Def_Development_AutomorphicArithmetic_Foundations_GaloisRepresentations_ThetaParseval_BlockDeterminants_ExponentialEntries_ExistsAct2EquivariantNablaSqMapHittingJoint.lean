-- Prove2me | Definitions.hex_c3.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExistsAct2EquivariantNablaSqMapHittingJoint
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExistsAct2EquivariantNablaSqMapHittingJoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:21:50.455134+00:00
-- url     : https://prove2.me/theorems/c3fcd244-143a-55d9-b449-9c0fc6c830d5
-- title:
--   Exists Act2 Equivariant Nabla Sq Map Hitting Joint
-- statement:
--   Definitions and structural lemmas for Exists Act2 Equivariant Nabla Sq Map Hitting Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExistsAct2EquivariantNablaSqMapHittingJoint.lean

import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions UpperTheory.TP.RP MvPolynomial
namespace UpperTheory.TP.RP
noncomputable def sSub (n d : ℕ) : MvPolynomial (Fin d × Fin d) ℂ →ₐ[ℂ] PP n d :=
  aeval fun v => if hv : (v.2 : ℕ) < n then xv ⟨v.2, hv⟩ v.1 else 0
noncomputable def dTop {n d : ℕ} (h : n ≤ d) : PP n d :=
  ofTall (Formalism.GradedWeylDivisibility.lpMinor ℂ n h le_rfl)
end UpperTheory.TP.RP


