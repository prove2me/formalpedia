-- Prove2me | Definitions.hex_4c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormsVanishingLowCoeffSpannedByRational
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormsVanishingLowCoeffSpannedByRational
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:41:42.560141+00:00
-- url     : https://prove2.me/theorems/4caf7fdb-0b0e-5082-971a-fbb40aeef0ee
-- title:
--   Forms Vanishing Low Coeff Spanned By Rational
-- statement:
--   Definitions and structural lemmas for Forms Vanishing Low Coeff Spanned By Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FormsVanishingLowCoeffSpannedByRational.lean

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_47.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisOverEmbedding
import Definitions.hex_33.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallEmbeddingSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcCM
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.Shares
end GlobalTheory.ArcCM


