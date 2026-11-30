-- Prove2me | Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:36.436835+00:00
-- url     : https://prove2.me/theorems/f579c00f-3cfd-58bc-bb7c-4147c8382c4d
-- title:
--   Statements Chow Degree Geo Num
-- statement:
--   Definitions and structural lemmas for Statements Chow Degree Geo Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/StatementsChowDegreeGeoNum.lean

import Mathlib
import Definitions.hex_45.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ImportsAlt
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
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime IsMultiHomog IsRelevant geoNum)
def ChowDegreeGeoNum.Statement : Prop :=
  ∀ (n e p : ℕ) (W : Ideal (MRing (PBlk n))) (F : Type) [Field F],
    p.Prime → IsMultiProjPrime W → C (p : ℤ) ∈ W →
      ringKrullDim (MRing (PBlk n) ⧸ W) = ((e + 1 : ℕ) : WithBot ℕ∞) →
      Function.Surjective (Int.castRingHom F) → ((p : ℤ) : F) = 0 →
        (chowDegree ((IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map (MvPolynomial.map (Int.castRingHom F))) (e + 1)
          : ℤ) = geoNum e W (fun _ _ => 1)
def redTwo : MRing (PBlk 1) →+* MvPolynomial (Σ _ : Unit, PBlk 1 ()) (ZMod 2) :=
  MvPolynomial.map (Int.castRingHom (ZMod 2))
def blkOneEquiv : (Σ _ : Unit, PBlk 1 ()) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨(), 0⟩
  left_inv := by
    rintro ⟨⟨⟩, i⟩
    fin_cases i
    rfl
  right_inv _ := rfl
end ObjectsChow
end GroundTheory.Heights₂.Heights


