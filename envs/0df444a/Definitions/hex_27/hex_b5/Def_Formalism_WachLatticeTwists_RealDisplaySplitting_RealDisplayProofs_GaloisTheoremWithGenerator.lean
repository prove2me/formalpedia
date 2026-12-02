-- Prove2me | Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
-- name    : Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:28:22.487461+00:00
-- url     : https://prove2.me/theorems/27b5cf1f-8abc-5a23-bb17-c67842ce9d1d
-- title:
--   Galois Theorem With Generator
-- statement:
--   Definitions and structural lemmas for Galois Theorem With Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/GaloisTheoremWithGenerator.lean

import Definitions.hex_8b.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremWithGenerator
import Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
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
open Formalism.NG Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
end Formalism.RepresentationBoundsCohomology.SF


