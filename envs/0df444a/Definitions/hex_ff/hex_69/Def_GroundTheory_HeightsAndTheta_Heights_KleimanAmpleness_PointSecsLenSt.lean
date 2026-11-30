-- Prove2me | Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:55.704614+00:00
-- url     : https://prove2.me/theorems/ff69383c-424f-57a3-b445-96e8ce3a305c
-- title:
--   Point Secs Len St
-- statement:
--   Definitions and structural lemmas for Point Secs Len St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PointSecsLenSt.lean

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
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
open MvPolynomial Filter
noncomputable section
universe u w
def CycleSplit.PointSecs.Statement : Prop :=
  ∀ (S : Type u) [CommRing S] (K : Type w) [Field K] [Algebra S K] (N : ℕ) (y : Fin (N + 1) → K),
    (∃ i, (X i : Poly S N) ∉ primeOf (S := S) y) → ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1 →
    ∀ (Q₁ Q₂ : LineBundle S y) (c₁ c₂ : ℤ),
      Module.length S (Q₁.twist (twistSys S y c₁)).secs = Module.length S (Q₂.twist (twistSys S y c₂)).secs
end
end GroundTheory.Heights₂.Heights.Kleiman


