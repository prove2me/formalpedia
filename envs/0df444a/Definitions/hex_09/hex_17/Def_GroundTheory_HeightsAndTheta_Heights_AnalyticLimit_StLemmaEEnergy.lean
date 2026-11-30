-- Prove2me | Definitions.hex_09.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEEnergy
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEEnergy
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:10.774569+00:00
-- url     : https://prove2.me/theorems/0917e9a6-55e5-5c8c-99d8-fa191743d056
-- title:
--   St Lemma EEnergy
-- statement:
--   Definitions and structural lemmas for St Lemma EEnergy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StLemmaEEnergy.lean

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
def LemmaEEnergy.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (Om : KaehlerForm A) (v : Fin D → X → ℝ) (w : X → ℝ), (∀ i, A.Smooth (v i)) →
    (∀ i, IsPsh A (potForm Om.pot (v i))) → (∀ i x, -1 ≤ v i x ∧ v i x ≤ 0) → A.Smooth w →
    IsPsh A (potForm Om.pot w) →
    mInt A (fun i => potForm Om.pot (v i)) (fun x => -w x) ≤
      mInt A (fun _ => Om.pot) (fun x => -w x) + D * Om.vol
section Inhabitants
open ReciprocityTheory.AnForm.M (p1)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


