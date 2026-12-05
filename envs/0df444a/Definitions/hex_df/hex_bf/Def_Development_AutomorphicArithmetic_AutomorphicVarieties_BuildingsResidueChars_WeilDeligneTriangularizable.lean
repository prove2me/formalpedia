-- Prove2me | Definitions.hex_df.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneTriangularizable
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneTriangularizable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T23:24:14.785044+00:00
-- url     : https://prove2.me/theorems/dfbf2d4d-e1e4-5e77-97e8-416791608d01
-- title:
--   Weil Deligne Triangularizable
-- statement:
--   Definitions and structural lemmas for Weil Deligne Triangularizable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/WeilDeligneTriangularizable.lean

import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_0d.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AbelianFieldWindowTripleSnoc
import Definitions.hex_1d.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneTriangularInitialSegment
import Definitions.hex_7e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneFunctorExactness
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Module
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.Pst.DpstMap UpperTheory.V UpperTheory.V.Af.Wd


