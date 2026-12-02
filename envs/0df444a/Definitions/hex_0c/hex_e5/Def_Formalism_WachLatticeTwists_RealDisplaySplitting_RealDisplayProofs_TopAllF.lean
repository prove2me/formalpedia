-- Prove2me | Definitions.hex_0c.hex_e5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopAllF
-- name    : Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopAllF
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:18:20.128521+00:00
-- url     : https://prove2.me/theorems/0ce59457-6890-5840-8c01-980aad9622d1
-- title:
--   Top All F
-- statement:
--   Definitions and structural lemmas for Top All F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/TopAllF.lean

import Definitions.hex_93.hex_b9.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TopWAF
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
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


