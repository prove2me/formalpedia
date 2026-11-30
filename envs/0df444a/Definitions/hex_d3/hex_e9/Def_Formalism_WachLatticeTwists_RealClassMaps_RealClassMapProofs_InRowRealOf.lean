-- Prove2me | Definitions.hex_d3.hex_e9.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_InRowRealOf
-- name    : Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_InRowRealOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:10.824189+00:00
-- url     : https://prove2.me/theorems/d3e9d2a9-2738-592c-bffc-e8944a9fafc1
-- title:
--   In Row Real Of
-- statement:
--   Definitions and structural lemmas for In Row Real Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/InRowRealOf.lean

import Definitions.hex_c3.hex_0d.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_ClsRowVOfMem
import Definitions.hex_78.hex_cf.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_RowChiReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn IsFGTop cupFG)
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.FIN
end Formalism.RepresentationBoundsCohomology.FIN


