-- Prove2me | Definitions.hex_61.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneCoeff
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneCoeff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:01:07.240571+00:00
-- url     : https://prove2.me/theorems/6110cb70-a04d-43d7-bb93-0cddba65fe68
-- title:
--   PFlag Int Mu One Coeff
-- statement:
--   Definitions and structural lemmas for PFlag Int Mu One Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneCoeff.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace FlagIntMuOne
open MvPolynomial Finset
noncomputable def rhoPerm (N : ℕ) (σ : Equiv.Perm (Fin N)) : Unit × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => N - 1 - (σ p.2 : ℕ)
end FlagIntMuOne
end GroundTheory.Heights₂.Heights.LowerBoundFree


