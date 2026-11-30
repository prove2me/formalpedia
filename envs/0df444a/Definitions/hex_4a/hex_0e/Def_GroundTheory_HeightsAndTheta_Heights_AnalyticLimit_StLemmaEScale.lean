-- Prove2me | Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:12.439129+00:00
-- url     : https://prove2.me/theorems/4a0e42b2-107a-5ad0-9b39-8ff72dd7cfcb
-- title:
--   St Lemma EScale
-- statement:
--   Definitions and structural lemmas for St Lemma EScale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StLemmaEScale.lean

import Mathlib
import Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt)
def LemmaEScale.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (Om : KaehlerForm A) (M : ℝ) (v : Fin D → X → ℝ), 1 ≤ M → (∀ i, A.Smooth (v i)) →
    (∀ i, IsPsh A (potForm Om.pot (v i))) →
    (∀ i, IsPsh A (potForm Om.pot fun x => v i x / M)) ∧
    ∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      mInt A (fun i => potForm Om.pot (v i)) g ≤
        M ^ D * mInt A (fun i => potForm Om.pot fun x => v i x / M) g
section Inhabitants
open ReciprocityTheory.AnForm.M (p1)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


