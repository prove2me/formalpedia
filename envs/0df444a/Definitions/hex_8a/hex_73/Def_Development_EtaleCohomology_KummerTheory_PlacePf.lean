-- Prove2me | Definitions.hex_8a.hex_73.Def_Development_EtaleCohomology_KummerTheory_PlacePf
-- name    : Development_EtaleCohomology_KummerTheory_PlacePf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:16:46.519898+00:00
-- url     : https://prove2.me/theorems/8a735953-0683-5c91-9783-c0c737c309bf
-- title:
--   Place Pf
-- statement:
--   Definitions and structural lemmas for Place Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePf.lean

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
namespace LateralTheory.KummerTheory
def PlaceEx : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K],
  ∃ (T : ValuationSubring K) (σ : k →+* T), (∀ x, (σ x : K) = algebraMap k K x) ∧
    Function.Surjective ((IsLocalRing.residue T).comp σ)
def ValAIC : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (T : ValuationSubring K), AIC T ∧ HenselianLocalRing T
end LateralTheory.KummerTheory


