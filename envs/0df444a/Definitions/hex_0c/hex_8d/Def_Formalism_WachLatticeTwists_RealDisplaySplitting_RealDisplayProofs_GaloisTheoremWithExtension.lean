-- Prove2me | Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
-- name    : Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:26:45.434515+00:00
-- url     : https://prove2.me/theorems/0c8da29c-c1db-54b1-b18e-41b43df7f1bc
-- title:
--   Galois Theorem With Extension
-- statement:
--   Definitions and structural lemmas for Galois Theorem With Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/GaloisTheoremWithExtension.lean

import Definitions.hex_13.hex_f8.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealDisplayAllWAOf
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
end Formalism.RepresentationBoundsCohomology.SF


