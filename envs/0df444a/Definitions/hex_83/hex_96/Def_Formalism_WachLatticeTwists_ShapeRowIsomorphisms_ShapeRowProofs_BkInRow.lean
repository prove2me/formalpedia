-- Prove2me | Definitions.hex_83.hex_96.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_BkInRow
-- name    : Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_BkInRow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T20:05:13.084865+00:00
-- url     : https://prove2.me/theorems/8396b9e6-3c6c-5b88-a0a0-1461f046e1f2
-- title:
--   Bk In Row
-- statement:
--   Definitions and structural lemmas for Bk In Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/ShapeRowIsomorphisms/ShapeRowProofs/BkInRow.lean

import Definitions.hex_39.hex_19.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_StatBKInIso
import Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.T2
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc RealLatG fracBilinear)
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
end Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology


