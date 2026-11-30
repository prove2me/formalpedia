-- Prove2me | Definitions.hex_c3.hex_0d.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_ClsRowVOfMem
-- name    : Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_ClsRowVOfMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T22:24:14.545187+00:00
-- url     : https://prove2.me/theorems/c30df21a-1449-453a-a4d8-14adb68d9d1d
-- title:
--   Cls Row VOf Mem
-- statement:
--   Definitions and structural lemmas for Cls Row VOf Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/ClsRowVOfMem.lean

import Definitions.hex_ba.hex_d1.Def_Formalism_WachLatticeTwists_RealClassMaps_StatClassMapReal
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
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn IsFGTop cupFG toH1Cocycles traceH1 transportCocycles)
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.FIN
section
variable {O Γ VT VT' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT] [ContinuousSMul O VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT'] [ContinuousSMul O VT']
end
end Formalism.RepresentationBoundsCohomology.FIN


