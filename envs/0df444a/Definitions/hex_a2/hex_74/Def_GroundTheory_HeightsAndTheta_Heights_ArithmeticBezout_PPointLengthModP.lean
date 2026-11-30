-- Prove2me | Definitions.hex_a2.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PPointLengthModP
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PPointLengthModP
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:50:36.577216+00:00
-- url     : https://prove2.me/theorems/a274e33e-88fa-5ab8-9291-543b464170c2
-- title:
--   PPoint Length Mod P
-- statement:
--   Definitions and structural lemmas for PPoint Length Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PPointLengthModP.lean

import Mathlib
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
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
def PointLengthModP.varEquiv (n : ℕ) : Fin n ≃ (Σ _ : Unit, PBlk n ()) where
  toFun i := ⟨(), i⟩
  invFun x := x.2
  left_inv _ := rfl
  right_inv := fun ⟨(), _⟩ => rfl
end ObjectsChow
end GroundTheory.Heights₂.Heights


