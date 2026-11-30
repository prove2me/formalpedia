-- Prove2me | Definitions.hex_1a.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TildeFiniteSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TildeFiniteSt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T06:15:59.14329+00:00
-- url     : https://prove2.me/theorems/1ae20d6a-df25-54dc-ad79-6576f5311c99
-- title:
--   Tilde Finite St
-- statement:
--   Definitions and structural lemmas for Tilde Finite St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TildeFiniteSt.lean

import Mathlib
import Definitions.hex_01.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Statements
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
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
def TildeFinite.Statement : Prop :=
  ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (Ω : Type w) [Field Ω] [Algebra S Ω] (N : ℕ)
    (x : Fin (N + 1) → Ω) (M : FinGradedSub (S := S) (x := x) Ω) (i : ℕ) (c : ℤ),
    Module.Finite S ((M.tildeSys c).H i)
end
end GroundTheory.Heights₂.Heights.Kleiman


