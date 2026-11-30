-- Prove2me | Definitions.hex_6b.hex_01.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_LocallyConstantH1Eq
-- name    : Formalism_WachLatticeTwists_ShapeRowIsomorphisms_ShapeRowProofs_LocallyConstantH1Eq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:42:58.218974+00:00
-- url     : https://prove2.me/theorems/6b013ded-8932-4d67-9277-f76b7eef621e
-- title:
--   Locally Constant H1 Eq
-- statement:
--   Definitions and structural lemmas for Locally Constant H1 Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/ShapeRowIsomorphisms/ShapeRowProofs/LocallyConstantH1Eq.lean

import Definitions.hex_ab.hex_98.Def_Formalism_WachLatticeTwists_ShapeRowIsomorphisms_Statement
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit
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
namespace Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
end Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology


