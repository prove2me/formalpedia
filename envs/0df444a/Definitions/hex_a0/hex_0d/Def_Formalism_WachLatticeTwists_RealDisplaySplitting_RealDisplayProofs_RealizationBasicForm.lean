-- Prove2me | Definitions.hex_a0.hex_0d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealizationBasicForm
-- name    : Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealizationBasicForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:47:35.543474+00:00
-- url     : https://prove2.me/theorems/a00d1fb2-7e6f-5736-a4a6-7e22dd33559f
-- title:
--   Realization Basic Form
-- statement:
--   Definitions and structural lemmas for Realization Basic Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealDisplaySplitting/RealDisplayProofs/RealizationBasicForm.lean

import Definitions.hex_82.hex_fb.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_StatementB
import Definitions.hex_42.hex_97.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SplitF
import Definitions.hex_38.hex_c1.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveReal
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


