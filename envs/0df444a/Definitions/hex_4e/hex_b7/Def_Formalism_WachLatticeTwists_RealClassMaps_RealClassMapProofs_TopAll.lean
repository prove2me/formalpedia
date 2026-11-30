-- Prove2me | Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
-- name    : Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:24:14.119203+00:00
-- url     : https://prove2.me/theorems/4eb716a1-238b-581a-a2b8-2944c315a0b5
-- title:
--   Top All
-- statement:
--   Definitions and structural lemmas for Top All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TopAll.lean

import Definitions.hex_05.hex_0c.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapEverySecondPlace
import Definitions.hex_53.hex_45.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealLift
import Definitions.hex_f9.hex_70.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_TheoremNFiveAllForms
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


