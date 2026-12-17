-- Prove2me | Definitions.hex_75.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QexpansionOnAllComponents
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QexpansionOnAllComponents
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:38:13.12866+00:00
-- url     : https://prove2.me/theorems/7593fdae-b021-5d94-831d-7e5d7af96ad6
-- title:
--   Qexpansion On All Components
-- statement:
--   Definitions and structural lemmas for Qexpansion On All Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QexpansionOnAllComponents.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRapoportOfIsUnitDiscr
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoport
import Definitions.hex_ff.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleAllObjOfExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult
end GlobalTheory.RealMult


