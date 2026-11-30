-- Prove2me | Definitions.hex_1f.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnimodF
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnimodF
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:17:42.595599+00:00
-- url     : https://prove2.me/theorems/1f0ce223-2d00-433c-9d53-a9fd5cc2a116
-- title:
--   Unimod F
-- statement:
--   Definitions and structural lemmas for Unimod F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/UnimodF.lean

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def RepA (X : CData) : Prop :=
  (∀ g h, X.R (g * h) = X.R g ∘L X.R h) ∧ X.R 1 = 1 ∧ (∀ g (F : X.L2), ‖X.R g F‖ = ‖F‖) ∧
    ∀ F : X.L2, Continuous fun g => X.R g F
def UnimodF (X : CData) : Prop := X.μf.IsMulRightInvariant
end Formalism.MainNotions.LeviCoordinates
end


