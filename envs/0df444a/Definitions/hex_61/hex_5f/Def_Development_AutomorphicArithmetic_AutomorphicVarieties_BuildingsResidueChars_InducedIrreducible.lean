-- Prove2me | Definitions.hex_61.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedIrreducible
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InducedIrreducible
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T14:55:47.068305+00:00
-- url     : https://prove2.me/theorems/615f222d-c876-5760-9500-25aa2b91d04b
-- title:
--   Induced Irreducible
-- statement:
--   Definitions and structural lemmas for Induced Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/InducedIrreducible.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_9c.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixInvariantPlaneDecomposition
import Definitions.hex_fa.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MixSignTwist
import Definitions.hex_c8.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ResidualCharactersPsiNe
import Definitions.hex_43.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_IrrAb
import Definitions.hex_92.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ResFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Ws UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Sd.S2


