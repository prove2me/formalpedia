-- Prove2me | Definitions.hex_85.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CompactPowers_ExistsPowSmulMemOfIsCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:52:29.324182+00:00
-- url     : https://prove2.me/theorems/85f7e092-452c-50aa-a7fb-326022ece599
-- title:
--   Exists Pow Smul Mem Of Is Compact
-- statement:
--   Definitions and structural lemmas for Exists Pow Smul Mem Of Is Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/CompactPowers/ExistsPowSmulMemOfIsCompact.lean

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_30.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ValuativeRel Topology Filter Set
namespace PositivityTheory.RgUd.T.Nil.Orb.Ozn
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def ball (n : ℕ) (γ : ValueGroupWithZero k) : Set (Matrix (Fin n) (Fin n) k) :=
  {M | ∀ i j, valuation k (M i j) ≤ γ}
abbrev ϖ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : k :=
  (uniformizer k : k)
end PositivityTheory.RgUd.T.Nil.Orb.Ozn


