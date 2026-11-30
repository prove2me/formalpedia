-- Prove2me | Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:00.745658+00:00
-- url     : https://prove2.me/theorems/dec32dd9-69f0-5f36-be56-5efc3c272ffb
-- title:
--   Statements Gen Deg Mat Act
-- statement:
--   Definitions and structural lemmas for Statements Gen Deg Mat Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsGenDegMatAct.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
def GenDegMatAct.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω)
    (B : Matrix (Ix κ) (Ix κ) ℚ),
    IsInvMat B → genDeg (ι := GlobalTheory κ) (coordIdeal ℤ (matAct B x)) D 1 = genDeg (ι := GlobalTheory κ) (coordIdeal ℤ x) D 1
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


