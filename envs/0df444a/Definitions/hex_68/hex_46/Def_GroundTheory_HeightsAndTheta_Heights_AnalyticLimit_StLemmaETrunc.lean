-- Prove2me | Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:42:48.235743+00:00
-- url     : https://prove2.me/theorems/68460d57-9f25-558e-9d9b-5875f832955a
-- title:
--   St Lemma ETrunc
-- statement:
--   Definitions and structural lemmas for St Lemma ETrunc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StLemmaETrunc.lean

import Mathlib
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Theorems.hex_77.hex_fe.Thm_ReciprocityTheory_AnForm_M_projLine_isHolomorphicSection
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential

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
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh)
def LemmaETrunc.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas D X) (Om : KaehlerForm A)
    (Yo : Set X) (r : X → ℝ) (C₁ : ℝ) (u : X → ℝ), IsOpen Yo → Dense Yo →
    (∀ x ∈ Yo, Real.exp 1 ≤ r x) → 0 ≤ C₁ → A.SmoothOn Yo u → FormNonneg A Yo (potForm Om.pot u) →
    (∀ x ∈ Yo, u x ≤ 0) → (∀ x ∈ Yo, -(C₁ * Real.log (r x)) ≤ u x) →
    (A.Smooth u ∨ ∀ y, y ∉ Yo → Tendsto u (𝓝[Yo] y) atBot) →
    ∀ R : ℝ, Real.exp 1 ≤ R → ∃ v : X → ℝ, A.Smooth v ∧ IsPsh A (potForm Om.pot v) ∧
      (∀ x, -(C₁ * Real.log R + 2) ≤ v x ∧ v x ≤ 0) ∧
      ∃ c : ℝ, ∀ x ∈ Yo, r x < R → v x = u x + c
section Inhabitants
open ReciprocityTheory.AnForm.M (p1 fsPot projectiveLinePairSection projLine_isSmoothPotential projLine_isHolomorphicSection)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


