-- Prove2me | Definitions.hex_f4.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisReg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_EisReg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T14:48:59.728625+00:00
-- url     : https://prove2.me/theorems/f498a8c1-9f00-532f-bc50-027d711be201
-- title:
--   Eis Reg
-- statement:
--   Definitions and structural lemmas for Eis Reg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/EisReg.lean

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_00.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowN
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Sd


