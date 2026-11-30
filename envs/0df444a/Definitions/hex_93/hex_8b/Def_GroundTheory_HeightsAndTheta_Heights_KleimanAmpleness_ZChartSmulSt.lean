-- Prove2me | Definitions.hex_93.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZChartSmulSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZChartSmulSt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T06:28:30.048812+00:00
-- url     : https://prove2.me/theorems/938b986e-de43-40e7-9ca6-f70b4e9860cf
-- title:
--   ZChart Smul St
-- statement:
--   Definitions and structural lemmas for ZChart Smul St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZChartSmulSt.lean

import Mathlib
import Definitions.hex_11.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleCechObj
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
noncomputable section
universe u v w
def ZChartSmul.Statement : Prop :=
  ∀ (S : Type u) [CommRing S] (Ω : Type w) [Field Ω] [Algebra S Ω] (N : ℕ) (x : Fin (N + 1) → Ω)
    (E : Type v) [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
    (G : SubSystem S x E) (H : SubSystem S x Ω) (r : ℕ) (h : Fin (r + 1) → Ω),
    (∀ l, h l ∈ H.secs) → ∀ (J : Chart h) (j : Fin (r + 1)), j ∈ J.1 → ∀ (I : Chart x) (a : Ω),
      a ∈ ampleRing H 1 (h j) → ∀ z ∈ secsOnZChart G H h I J, a • z ∈ secsOnZChart G H h I J
end
end GroundTheory.Heights₂.Heights.Kleiman


