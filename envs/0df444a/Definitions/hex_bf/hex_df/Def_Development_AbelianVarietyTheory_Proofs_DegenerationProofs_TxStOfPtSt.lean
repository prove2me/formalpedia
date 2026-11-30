-- Prove2me | Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:07:38.745723+00:00
-- url     : https://prove2.me/theorems/bfdf5cb2-1a6f-5db6-b114-2a211e4e0d91
-- title:
--   Tx St Of Pt St
-- statement:
--   Definitions and structural lemmas for Tx St Of Pt St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxStOfPtSt.lean

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
namespace GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O}
namespace Dict
variable (d : Dict N B)
end Dict
end GlobalTheory.Ex.Arch
end


