-- Prove2me | Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:22:54.928921+00:00
-- url     : https://prove2.me/theorems/cee7f2c8-8947-5f73-8514-fafa0b17dd7d
-- title:
--   Objects Alt
-- statement:
--   Definitions and structural lemmas for Objects Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ObjectsAlt.lean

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
def AmpleEq.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (N : ℕ) (Ω : Type) [Field Ω] [Algebra S Ω] (x : Fin (N + 1) → Ω)
    (Q : Kleiman.LineBundle S x) (n : ℤ) (m : ℕ) (s : Fin m → Ω),
    IsGraphGen Q n s → Nonempty (Kleiman.AmpleData S x Q) →
      IndefiniteRowSideFullHecke.Kleiman2.IsAmpleByFiniteMap S (graphVec x s) (graphDeg n)
def AmpleConverseFalse.Statement : Prop :=
  ∀ (k : Type) [Field k],
    IndefiniteRowSideFullHecke.Kleiman2.IsAmpleByFiniteMap k (graphVec (Kleiman.lineX k) (fun _ : Fin 1 => (1 : RatFunc k)))
                              (graphDeg 0) ∧
      IsEmpty (Kleiman.AmpleData k (Kleiman.lineX k) (Kleiman.twistBundle k (Kleiman.lineX k) 0))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


