-- Prove2me | Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleExternalProductOfHyps
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleExternalProductOfHyps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:40.621126+00:00
-- url     : https://prove2.me/theorems/2dd7319f-17b3-59d5-980d-806ec86fee14
-- title:
--   Admissible External Product Of Hyps
-- statement:
--   Definitions and structural lemmas for Admissible External Product Of Hyps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/AdmissibleExternalProductOfHyps.lean

import Definitions.hex_6a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
end Formalism.MainNotions.G.ColumnFamilies


