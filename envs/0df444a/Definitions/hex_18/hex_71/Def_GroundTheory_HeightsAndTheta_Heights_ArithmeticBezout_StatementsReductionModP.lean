-- Prove2me | Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:40:26.624552+00:00
-- url     : https://prove2.me/theorems/1871eb3b-bde6-53c4-bc54-86c6598f2c12
-- title:
--   Statements Reduction Mod P
-- statement:
--   Definitions and structural lemmas for Statements Reduction Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsReductionModP.lean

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
def ReductionModP.Statement : Prop :=
  ∀ (n p : ℕ) (W : Ideal (MRing (PBlk n))) (F : Type) [Field F],
    p.Prime → IsMultiProjPrime W → C (p : ℤ) ∈ W →
      Function.Surjective (Int.castRingHom F) → ((p : ℤ) : F) = 0 →
        IsProjPrime ((IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map (MvPolynomial.map (Int.castRingHom F))) ∧
        ringKrullDim (MvPolynomial (Fin n) F ⧸
            (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map (MvPolynomial.map (Int.castRingHom F))) =
          ringKrullDim (MRing (PBlk n) ⧸ W) ∧
        ∀ i : Fin n, ((X i : MvPolynomial (Fin n) F) ∈
            (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map (MvPolynomial.map (Int.castRingHom F)) ↔
          (X ⟨(), i⟩ : MRing (PBlk n)) ∈ W)
end ObjectsChow
end GroundTheory.Heights₂.Heights


