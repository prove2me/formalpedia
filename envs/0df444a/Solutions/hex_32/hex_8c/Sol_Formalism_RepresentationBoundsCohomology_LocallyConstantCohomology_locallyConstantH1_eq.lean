-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology.locallyConstantH1_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:40:02.440694+00:00
-- url     : https://prove2.me/submissions/c9bc70c9-ad48-493c-a55d-64e212a2de56

import Definitions.hex_ab.hex_98.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_Statement
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
import Definitions.hex_6b.hex_01.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_LocallyConstantH1Eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.JT
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsCycOn)
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
namespace Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
theorem _root_.solution {O Γ M : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module O M]
    (ρ : Representation O Γ M) : lcH1 ρ = ReciprocityTheory.ChartRestriction.T2.HcLC ρ := rfl
end Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
