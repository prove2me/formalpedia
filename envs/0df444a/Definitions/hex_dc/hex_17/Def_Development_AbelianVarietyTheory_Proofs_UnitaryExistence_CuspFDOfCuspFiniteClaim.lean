-- Prove2me | Definitions.hex_dc.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFDOfCuspFiniteClaim
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFDOfCuspFiniteClaim
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:56.844986+00:00
-- url     : https://prove2.me/theorems/dc1798c1-ddd7-51c3-88c0-92a71e457ce1
-- title:
--   Cusp FDOf Cusp Finite Claim
-- statement:
--   Definitions and structural lemmas for Cusp FDOf Cusp Finite Claim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CuspFDOfCuspFiniteClaim.lean

import Mathlib
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c6.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspMultiplicationClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CuspFormsCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
end GlobalTheory.CuspFormsCompare


