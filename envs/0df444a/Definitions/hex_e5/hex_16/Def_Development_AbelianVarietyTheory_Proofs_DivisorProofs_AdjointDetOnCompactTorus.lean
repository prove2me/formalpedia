-- Prove2me | Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:18:04.351479+00:00
-- url     : https://prove2.me/theorems/e5165f7c-f842-5b16-aef5-996972f4f7b3
-- title:
--   Adjoint Det On Compact Torus
-- statement:
--   Definitions and structural lemmas for Adjoint Det On Compact Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
namespace GlobalTheory.PsCo.PcEF.PhysicalTorus
variable {n : ℕ}
end PhysicalTorus
open PhysicalTorus
end GlobalTheory.PsCo.PcEF
end


