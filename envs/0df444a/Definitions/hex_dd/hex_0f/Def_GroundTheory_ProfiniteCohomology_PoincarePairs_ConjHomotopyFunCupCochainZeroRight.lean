-- Prove2me | Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
-- name    : GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:07.72796+00:00
-- url     : https://prove2.me/theorems/dd0fddd0-b54b-58e5-848e-76c9178d4979
-- title:
--   Conj Homotopy Fun Cup Cochain Zero Right
-- statement:
--   Definitions and structural lemmas for Conj Homotopy Fun Cup Cochain Zero Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConjHomotopyFunCupCochainZeroRight.lean

import Mathlib
import Definitions.hex_f4.hex_6e.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConjHomotopy
import Definitions.hex_fc.hex_6c.Def_GroundTheory_TateCohomology_CupCochains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct Finset GroundTheory.GroupCoh
universe u
section Sequences
variable {Γ : Type*} [Group Γ]
def seqProd (F : ℕ → Γ) : ℕ → Γ
  | 0 => 1
  | r + 1 => seqProd F r * F r
end Sequences
section Cup
variable {k Γ : Type u} [CommRing k] [Group Γ] {A B : Rep.{u} k Γ}
end Cup
section Leibniz
variable {k Γ : Type u} [CommRing k] [Group Γ] {A B : Rep.{u} k Γ}
end Leibniz
end GroundTheory.ProfCoh


