-- Prove2me | Definitions.hex_07.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceGLConjMaxCompactIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceGLConjMaxCompactIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:47:00.55948+00:00
-- url     : https://prove2.me/theorems/0781d7aa-54cd-5a57-94db-e04c756329b3
-- title:
--   Principal Congruence GLConj Max Compact Iff
-- statement:
--   Definitions and structural lemmas for Principal Congruence GLConj Max Compact Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalCongruenceGLConjMaxCompactIff.lean

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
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
noncomputable section
namespace GlobalTheory.CongConj
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {m : ℕ}
end GlobalTheory.CongConj


