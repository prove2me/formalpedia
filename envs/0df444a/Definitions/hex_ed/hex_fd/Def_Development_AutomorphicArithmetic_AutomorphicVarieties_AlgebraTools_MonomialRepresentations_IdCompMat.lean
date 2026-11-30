-- Prove2me | Definitions.hex_ed.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_IdCompMat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_IdCompMat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:48.28832+00:00
-- url     : https://prove2.me/theorems/edfda9aa-eea9-472e-ba18-a0a2f3d6e129
-- title:
--   Id Comp Mat
-- statement:
--   Definitions and structural lemmas for Id Comp Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/IdCompMat.lean

import Mathlib
import Definitions.hex_4b.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_IdComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix
noncomputable def UpperTheory.V.AlgebraTools.icmPt {K ι : Type} [Field K] (A : Matrix ι ι K) :
    PrimeSpectrum (MvPolynomial (ι × ι) K) :=
  ⟨RingHom.ker (MvPolynomial.eval (fun p : ι × ι => A p.1 p.2)), RingHom.ker_isPrime _⟩


