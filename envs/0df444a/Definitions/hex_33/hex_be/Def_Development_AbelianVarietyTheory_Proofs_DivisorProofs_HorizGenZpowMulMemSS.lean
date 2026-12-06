-- Prove2me | Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizGenZpowMulMemSS
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizGenZpowMulMemSS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:49:08.517479+00:00
-- url     : https://prove2.me/theorems/33be7c8f-9dbc-589b-940e-440ff8add612
-- title:
--   Horiz Gen Zpow Mul Mem SS
-- statement:
--   Definitions and structural lemmas for Horiz Gen Zpow Mul Mem SS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizGenZpowMulMemSS.lean

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_fa.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecMulAndConstTermMul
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
namespace GlobalTheory.FlatCore.HorizMul
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.FlatCore.HorizMul


