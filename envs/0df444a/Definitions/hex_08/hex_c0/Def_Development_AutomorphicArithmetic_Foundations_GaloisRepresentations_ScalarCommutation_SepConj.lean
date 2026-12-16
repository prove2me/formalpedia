-- Prove2me | Definitions.hex_08.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SepConj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SepConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:13:02.245481+00:00
-- url     : https://prove2.me/theorems/08c0cfba-d064-5cf6-9491-1bab8ec7a63e
-- title:
--   Sep Conj
-- statement:
--   Definitions and structural lemmas for Sep Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/SepConj.lean

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep
open GlobalTheory.SplitPts (conjE)
namespace UpperTheory.Gal.Spc
section LinAlg
variable {K : Type*} [Field K] {m : ℕ}
end LinAlg
end UpperTheory.Gal.Spc


