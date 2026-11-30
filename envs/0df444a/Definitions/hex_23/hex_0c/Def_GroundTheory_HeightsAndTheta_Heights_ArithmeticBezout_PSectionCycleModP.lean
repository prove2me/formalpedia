-- Prove2me | Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:49:26.389377+00:00
-- url     : https://prove2.me/theorems/230c7271-6c30-5836-bf04-f19a80f51cdf
-- title:
--   PSection Cycle Mod P
-- statement:
--   Definitions and structural lemmas for PSection Cycle Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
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
namespace SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]
def red (n : ℕ) (F : Type) [Field F] : MRing (PBlk n) →+* MvPolynomial (Fin n) F :=
  (MvPolynomial.map (Int.castRingHom F)).comp
    ((renameEquiv ℤ (VerticalPartMultiplicity.eb n)).symm.toRingEquiv :
      MRing (PBlk n) →+* MvPolynomial (Fin n) ℤ)
end SectionCycleModP
end ObjectsChow
end GroundTheory.Heights₂.Heights


