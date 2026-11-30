-- Prove2me | Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T06:55:52.503275+00:00
-- url     : https://prove2.me/theorems/bcee0c06-957d-4390-8669-5efa1ec5dd89
-- title:
--   Green Series St
-- statement:
--   Definitions and structural lemmas for Green Series St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/GreenSeriesSt.lean

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.Published
def GreenSeriesSt : Prop :=
  ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∃ τ : (ZMod g)[X] → GlobalTheory.BadShare.GG g N → ℂ, 0 < N → GlobalTheory.BadShare.IsSeries τ
end GlobalTheory.Published


