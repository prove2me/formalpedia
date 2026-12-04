-- Prove2me | Definitions.hex_d5.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvolutiveAlgebraAdjoinRootSelfReciprocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvolutiveAlgebraAdjoinRootSelfReciprocal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:32:46.407884+00:00
-- url     : https://prove2.me/theorems/d5c03942-9602-5ff8-8cea-8a06cfd0f9b5
-- title:
--   Exists Involutive Algebra Adjoin Root Self Reciprocal
-- statement:
--   Definitions and structural lemmas for Exists Involutive Algebra Adjoin Root Self Reciprocal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvolutiveAlgebraAdjoinRootSelfReciprocal.lean

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
namespace GlobalTheory.InvAlgConstr
end GlobalTheory.InvAlgConstr


