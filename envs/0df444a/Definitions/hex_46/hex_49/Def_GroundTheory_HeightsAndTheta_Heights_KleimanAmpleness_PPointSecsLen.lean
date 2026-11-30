-- Prove2me | Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:32:59.845653+00:00
-- url     : https://prove2.me/theorems/4649979a-b662-5341-8171-489903981b0f
-- title:
--   PPoint Secs Len
-- statement:
--   Definitions and structural lemmas for PPoint Secs Len, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PPointSecsLen.lean

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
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
namespace CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
variable (S y) in

def dehomAt (j : Fin (N + 1)) : Poly S N →ₐ[S] K :=
  ((Polynomial.aeval (y j)⁻¹ : Polynomial K →ₐ[K] K).restrictScalars S).comp (cone (S := S) y)
end CycleSplit.PointSecs
end
end GroundTheory.Heights₂.Heights.Kleiman


