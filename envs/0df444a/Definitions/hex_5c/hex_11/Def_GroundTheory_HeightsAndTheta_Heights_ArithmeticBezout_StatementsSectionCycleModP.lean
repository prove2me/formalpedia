-- Prove2me | Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:39:46.612991+00:00
-- url     : https://prove2.me/theorems/5c1143ae-0a7e-4d97-80cb-3f91b6e025aa
-- title:
--   Statements Section Cycle Mod P
-- statement:
--   Definitions and structural lemmas for Statements Section Cycle Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsSectionCycleModP.lean

import Mathlib
import Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
def SectionCycleModP.Statement : Prop :=
  ∀ (n p : ℕ) (W : Ideal (MRing (PBlk n))) (F : Type) [Field F],
    p.Prime → IsMultiProjPrime W → C (p : ℤ) ∈ W →
      Function.Surjective (Int.castRingHom F) → ((p : ℤ) : F) = 0 →
        ∀ i : Fin n, (X ⟨(), i⟩ : MRing (PBlk n)) ∉ W →
          divCycle ((IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map (MvPolynomial.map (Int.castRingHom F)))
              (Pi.single i 1) =
            Finsupp.mapDomain
              (fun W' => (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W').map (MvPolynomial.map (Int.castRingHom F)))
              (ReciprocityTheory.ChartRestriction.G.Geo.divCycle W (X ⟨(), i⟩))
end ObjectsChow
end GroundTheory.Heights₂.Heights


