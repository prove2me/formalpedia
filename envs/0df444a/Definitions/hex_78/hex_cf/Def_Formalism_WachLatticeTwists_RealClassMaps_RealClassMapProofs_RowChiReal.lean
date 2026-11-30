-- Prove2me | Definitions.hex_78.hex_cf.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_RowChiReal
-- name    : Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_RowChiReal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:34:55.347246+00:00
-- url     : https://prove2.me/theorems/78cfb68e-5bb0-5287-a77b-7cf2d90fc9f0
-- title:
--   Row Chi Real
-- statement:
--   Definitions and structural lemmas for Row Chi Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/RowChiReal.lean

import Definitions.hex_fb.hex_12.Def_Formalism_WachLatticeTwists_RealClassMaps_Statement
import Definitions.hex_dc.hex_41.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_Imports
import Definitions.hex_73.hex_2a.Def_Formalism_WachLatticeTwists_CupProductVanishing_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn IsFGTop cupFG RealLatG fracBilinear)
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.FIN
end Formalism.RepresentationBoundsCohomology.FIN


