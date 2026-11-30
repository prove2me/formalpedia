-- Prove2me | Definitions.hex_fd.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleRingFiniteType
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleRingFiniteType
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-25T06:11:29.6096+00:00
-- url     : https://prove2.me/theorems/fdcf7745-c119-4429-b026-949e85bca864
-- title:
--   PAmple Ring Finite Type
-- statement:
--   Definitions and structural lemmas for PAmple Ring Finite Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PAmpleRingFiniteType.lean

import Mathlib
import Definitions.hex_04.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteTypeSt
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
namespace AmpleRingFiniteType
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
def chartGens (J : Chart x) : Finset Ω := by
  classical exact (Finset.univ ×ˢ J.1).image fun p => x p.1 / x p.2
end AmpleRingFiniteType
end
end GroundTheory.Heights₂.Heights.Kleiman


