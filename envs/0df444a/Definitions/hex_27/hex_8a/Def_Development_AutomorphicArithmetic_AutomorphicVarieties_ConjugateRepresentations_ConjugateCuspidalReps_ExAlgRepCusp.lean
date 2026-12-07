-- Prove2me | Definitions.hex_27.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_ExAlgRepCusp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_ExAlgRepCusp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:26:57.166276+00:00
-- url     : https://prove2.me/theorems/278a8e12-6300-5058-a06a-6b0b583282c5
-- title:
--   Ex Alg Rep Cusp
-- statement:
--   Definitions and structural lemmas for Ex Alg Rep Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/ExAlgRepCusp.lean

import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_MapInfChar
import Definitions.hex_d0.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_ExistsAlgRepQdetEqSmulOneOfIsReg
import Definitions.hex_0f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_WindowLinearEntryEstimate
import Definitions.hex_b1.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_WindowIntegerGapBound
import Definitions.hex_a6.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_ExistsScalar
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.WeylC UpperTheory.V.Af
namespace UpperTheory.V.Cj.R
end UpperTheory.V.Cj.R


