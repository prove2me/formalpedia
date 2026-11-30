-- Prove2me | Definitions.hex_2f.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_LaDimArith
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_LaDimArith
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:47:01.473164+00:00
-- url     : https://prove2.me/theorems/2fa220c8-ef6d-5a91-89b9-a3a274305b4b
-- title:
--   La Dim Arith
-- statement:
--   Definitions and structural lemmas for La Dim Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/LaDimArith.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_62.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaMvpsCot
import Definitions.hex_2d.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaRegPrime
import Definitions.hex_54.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplReg
import Definitions.hex_09.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplEx
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct


