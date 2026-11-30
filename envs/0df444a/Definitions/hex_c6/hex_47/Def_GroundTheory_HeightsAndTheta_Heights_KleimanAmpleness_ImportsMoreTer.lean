-- Prove2me | Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:20:00.943289+00:00
-- url     : https://prove2.me/theorems/c647bab3-9d91-5763-a74e-0c2067f8e7e5
-- title:
--   Imports More Ter
-- statement:
--   Definitions and structural lemmas for Imports More Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsMoreTer.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver)
def DomEq.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (N N' : ℕ) (Ω : Type) [Field Ω] [Algebra S Ω] (x : Fin (N + 1) → Ω)
    (x' : Fin (N' + 1) → Ω),
    (Kleiman.IsDomination S x x' ↔
      IndefiniteRowSideFullHecke.Kleiman2.Dominates S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) ∧
    (Kleiman.IsDomination S x x' → ∀ (Q : Kleiman.LineBundle S x) (n : ℤ) (m : ℕ) (s : Fin m → Ω),
      IsGraphGen Q n s →
        Kleiman.pullSecs x' Q.toSubSystem =
          secOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (graphVec x s))
            (IndefiniteRowSideFullHecke.Kleiman2.pullDeg (graphDeg n)))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


