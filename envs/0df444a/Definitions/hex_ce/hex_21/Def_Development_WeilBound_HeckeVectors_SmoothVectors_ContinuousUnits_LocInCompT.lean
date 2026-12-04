-- Prove2me | Definitions.hex_ce.hex_21.Def_Development_WeilBound_HeckeVectors_SmoothVectors_ContinuousUnits_LocInCompT
-- name    : Development_WeilBound_HeckeVectors_SmoothVectors_ContinuousUnits_LocInCompT
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:48:05.253397+00:00
-- url     : https://prove2.me/theorems/ce21cbd0-dc9f-5762-a885-c7e451964883
-- title:
--   Loc In Comp T
-- statement:
--   Definitions and structural lemmas for Loc In Comp T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/ContinuousUnits/LocInCompT.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open GlobalTheory.CuspRep
namespace CompanionTheory.D.gk.Br.LIC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end CompanionTheory.D.gk.Br.LIC


