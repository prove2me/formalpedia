-- Prove2me | Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:55.817164+00:00
-- url     : https://prove2.me/theorems/37148694-ed6a-525d-9bf3-0a49e6951e87
-- title:
--   Depth Zero Induction
-- statement:
--   Definitions and structural lemmas for Depth Zero Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/DepthZeroInduction.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
namespace GlobalTheory.Published
def DepthZeroInduction : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (x : IrrGL k) (s : Multiset (IrrGL k)), HasSupport x.rep s →
    (∀ y ∈ s, fixed y.rep (KOne k (Fin y.1)) ≠ ⊥) → fixed x.rep (KOne k (Fin x.1)) ≠ ⊥
end GlobalTheory.Published
end


