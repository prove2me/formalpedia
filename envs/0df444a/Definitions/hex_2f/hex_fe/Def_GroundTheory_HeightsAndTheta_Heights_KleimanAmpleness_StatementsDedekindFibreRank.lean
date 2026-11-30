-- Prove2me | Definitions.hex_2f.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsDedekindFibreRank
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsDedekindFibreRank
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:06:02.702721+00:00
-- url     : https://prove2.me/theorems/2ffef76b-5fd0-4225-8b87-a61347151c5c
-- title:
--   Statements Dedekind Fibre Rank
-- statement:
--   Definitions and structural lemmas for Statements Dedekind Fibre Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/StatementsDedekindFibreRank.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
noncomputable section
universe u w
def DedekindFibreRank.Statement : Prop :=
  ∀ (S : Type u) [CommRing S] [IsDedekindDomain S] (G : Type w) [AddCommGroup G] [Module S G],
    Module.Finite S G → Module.IsTorsionFree S G → ∀ 𝔪 : Ideal S, 𝔪.IsMaximal →
      Module.length S (G ⧸ 𝔪 • (⊤ : Submodule S G)) = Module.finrank S G
end
end GroundTheory.Heights₂.Heights.Kleiman


