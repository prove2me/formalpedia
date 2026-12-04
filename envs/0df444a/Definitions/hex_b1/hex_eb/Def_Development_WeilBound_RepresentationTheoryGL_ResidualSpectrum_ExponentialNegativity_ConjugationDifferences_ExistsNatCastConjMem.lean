-- Prove2me | Definitions.hex_b1.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNatCastConjMem
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNatCastConjMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:16:46.309264+00:00
-- url     : https://prove2.me/theorems/b1eb45ca-fc81-5b82-a30b-c7670a45bda3
-- title:
--   Exists Nat Cast Conj Mem
-- statement:
--   Definitions and structural lemmas for Exists Nat Cast Conj Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExistsNatCastConjMem.lean

import Mathlib
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
namespace PositivityTheory.Rg.Rs.diffstep
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end PositivityTheory.Rg.Rs.diffstep
end


