-- Prove2me | Definitions.hex_13.hex_f8.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealDisplayAllWAOf
-- name    : Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealDisplayAllWAOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:23.278484+00:00
-- url     : https://prove2.me/theorems/13f8d539-c7a1-59cb-8b71-56510800838c
-- title:
--   Real Display All WAOf
-- statement:
--   Definitions and structural lemmas for Real Display All WAOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/RealDisplayAllWAOf.lean

import Definitions.hex_62.hex_f6.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_Statement
import Definitions.hex_0c.hex_e5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopAllF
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
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2 Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
end Formalism.RepresentationBoundsCohomology.SF


