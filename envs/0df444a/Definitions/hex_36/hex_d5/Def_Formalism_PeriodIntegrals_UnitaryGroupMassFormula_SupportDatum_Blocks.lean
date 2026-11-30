-- Prove2me | Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:13:16.385299+00:00
-- url     : https://prove2.me/theorems/36d5c5f9-b52a-4364-ad55-4c9c3a084397
-- title:
--   Blocks
-- statement:
--   Definitions and structural lemmas for Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/Blocks.lean

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def blkDet {K : Type} [CommRing K] : List (K × ℕ) → K
  | [] => 1
  | (t, s) :: bs => (-1) ^ (s * (s - 1) / 2) * t ^ s * blkDet bs
end PI.SupportDatumW


