-- Prove2me | Definitions.hex_97.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SplittingAlgebraNontrivialFreeGenerated
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SplittingAlgebraNontrivialFreeGenerated
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:47:04.740193+00:00
-- url     : https://prove2.me/theorems/978a96c9-f6f6-5966-91f9-6912f818bce4
-- title:
--   Splitting Algebra Nontrivial Free Generated
-- statement:
--   Definitions and structural lemmas for Splitting Algebra Nontrivial Free Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/SplittingAlgebraNontrivialFreeGenerated.lean

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_da.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSpBasis
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LocFactor
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_7f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_SpFin
import Definitions.hex_46.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpRoots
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


