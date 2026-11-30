-- Prove2me | Definitions.hex_c5.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsVerticalGeneric
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsVerticalGeneric
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:29:21.180127+00:00
-- url     : https://prove2.me/theorems/c51e8a4a-da7f-5166-90bb-93f8ef16269e
-- title:
--   Statements Vertical Generic
-- statement:
--   Definitions and structural lemmas for Statements Vertical Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StatementsVerticalGeneric.lean

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_61.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_LineField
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
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.HilbertSamuel
def VerticalGenericDeg.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P W : Ideal (MRing ι)) (d p : ℕ) (b : K → ℤ)
    (f g : MRing ι), IsArithVar P (d + 1) → p.Prime → IsVerticalDivisorAt P p b f g → IsArithVar W 2 → P ≤ W →
    genDeg W 1 b = 0
end GroundTheory.Heights₂.Heights.NineStatements


