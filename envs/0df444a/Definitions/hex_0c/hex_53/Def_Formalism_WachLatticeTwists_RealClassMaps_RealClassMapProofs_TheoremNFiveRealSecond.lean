-- Prove2me | Definitions.hex_0c.hex_53.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealSecond
-- name    : Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealSecond
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:47:13.869272+00:00
-- url     : https://prove2.me/theorems/0c53ba90-6a7f-5172-8298-2a7eb0f1c9ff
-- title:
--   Theorem NFive Real Second
-- statement:
--   Definitions and structural lemmas for Theorem NFive Real Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TheoremNFiveRealSecond.lean

import Definitions.hex_9d.hex_37.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapSecondPlace
import Definitions.hex_38.hex_c1.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveReal
import Definitions.hex_d3.hex_e9.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_InRowRealOf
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
namespace Formalism.RepresentationBoundsCohomology.FIN
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
end Formalism.RepresentationBoundsCohomology.FIN


