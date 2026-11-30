-- Prove2me | Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:59:28.215212+00:00
-- url     : https://prove2.me/theorems/a64e5720-cea5-572a-a007-1a8937083d2d
-- title:
--   Siegel Conj
-- statement:
--   Definitions and structural lemmas for Siegel Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K n) in

def archMat : Matrix (Fin n) (Fin n) 𝔸[K] →+* ArchMatrix K n :=
  (archMatrixEquiv K n).toRingHom.comp
    ((RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)).mapMatrix)
end CuspidalSpectrum
end
end GroundTheory.Automorphic


