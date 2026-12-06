-- Prove2me | Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMaps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:50:10.043456+00:00
-- url     : https://prove2.me/theorems/de0d11ad-f519-56f1-84c2-f573100a2a23
-- title:
--   Exists Compatible Level Maps
-- statement:
--   Definitions and structural lemmas for Exists Compatible Level Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleLevelMaps.lean

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleSystemOfLatticeMapsStatement
import Definitions.hex_1a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterionStatement
import Definitions.hex_c6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModNStatement
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModNStatement
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.TwistIsom
end GlobalTheory.TwistIsom
namespace GlobalTheory.TwistIsom
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section ModN
variable {H : Host E} (D : Datum H)
def multSub (n : ℕ) : Submodule (𝓞 E) D.La := LinearMap.range (n • LinearMap.id : D.La →ₗ[𝓞 E] D.La)
end ModN
end GlobalTheory.TwistIsom
namespace GlobalTheory.TwistIsom
end GlobalTheory.TwistIsom


