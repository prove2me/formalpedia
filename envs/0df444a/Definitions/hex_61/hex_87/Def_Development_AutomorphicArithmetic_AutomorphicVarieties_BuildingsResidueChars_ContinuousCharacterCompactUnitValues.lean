-- Prove2me | Definitions.hex_61.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousCharacterCompactUnitValues
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ContinuousCharacterCompactUnitValues
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:37:19.907677+00:00
-- url     : https://prove2.me/theorems/6187c4bf-df37-5ccc-a1e6-2899057d3a7f
-- title:
--   Continuous Character Compact Unit Values
-- statement:
--   Definitions and structural lemmas for Continuous Character Compact Unit Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ContinuousCharacterCompactUnitValues.lean

import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_8c.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilGroupDenseInGaloisGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.Pst.DpstMap GlobalTheory.GalOfCusp


