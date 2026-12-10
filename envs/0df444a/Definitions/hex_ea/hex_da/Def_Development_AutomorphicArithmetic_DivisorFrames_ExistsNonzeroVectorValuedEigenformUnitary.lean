-- Prove2me | Definitions.hex_ea.hex_da.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsNonzeroVectorValuedEigenformUnitary
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsNonzeroVectorValuedEigenformUnitary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:08:19.930301+00:00
-- url     : https://prove2.me/theorems/eada60fb-9a11-5893-9e46-af6d3cda0418
-- title:
--   Exists Nonzero Vector Valued Eigenform Unitary
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Vector Valued Eigenform Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsNonzeroVectorValuedEigenformUnitary.lean

import Mathlib
import Definitions.hex_28.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsInjectiveSemilinearNablaTWtOpEquivariant
import Definitions.hex_6d.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_EvalLocalElementMatrixEqOneOfPrimeNotDvd
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn
open Formalism.CohomologicalDescent.LogSmallConstantBounds (Par)
open Formalism.CohomologicalDescent.ShortWeightBounds (Wts)
open Formalism.CohomologicalDescent.DepthNonnegative (NablaT)
open GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.FrameAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar


