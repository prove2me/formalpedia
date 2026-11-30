-- Prove2me | Definitions.hex_ed.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ToralGalois
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ToralGalois
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:19:12.756304+00:00
-- url     : https://prove2.me/theorems/edb263aa-c215-405e-8e85-c88911546575
-- title:
--   Toral Galois
-- statement:
--   Definitions and structural lemmas for Toral Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ToralGalois.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
end Formalism.MainNotions.G.ColumnFamilies


