-- Prove2me | Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:06.420004+00:00
-- url     : https://prove2.me/theorems/8e6ebb90-6e7d-5924-b359-baae983896c7
-- title:
--   St Lemma ETail Log
-- statement:
--   Definitions and structural lemmas for St Lemma ETail Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StLemmaETailLog.lean

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Theorems.hex_62.hex_14.Thm_P2M_ReciprocityTheory_AnForm_M_fsPot___coe_5dad99c71fe1
import Theorems.hex_30.hex_0e.Thm_ReciprocityTheory_AnForm_M_projLineSection_coe
import Theorems.hex_08.hex_0f.Thm_ReciprocityTheory_AnForm_M_projLineSection_infty
import Theorems.hex_77.hex_fe.Thm_ReciprocityTheory_AnForm_M_projLine_isHolomorphicSection
import Theorems.hex_30.hex_7a.Thm_ReciprocityTheory_AnForm_M_projLine_isPlurisubharmonic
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
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X]
def secOpen (s : X → X → ℂ) : Set X := {y | s y y ≠ 0}
def rSec (L : LocPot X) (s : X → X → ℂ) (y : X) : ℝ := Real.exp 1 - 2 * logNormSec L s y
structure IsLemmaEPot (A : FinHolAtlas D X) (Om : KaehlerForm A) (L : LocPot X)
    (s : X → X → ℂ) (C₁ : ℝ) (u : X → ℝ) : Prop where
  smooth : A.SmoothOn (secOpen s) u
  nonneg : FormNonneg A (secOpen s) (potForm Om.pot u)
  nonpos : ∀ x ∈ secOpen s, u x ≤ 0
  le_u : ∀ x ∈ secOpen s, -(C₁ * Real.log (rSec L s x)) ≤ u x
  smooth_or_pole : A.Smooth u ∨ ∀ y, y ∉ secOpen s → Tendsto u (𝓝[secOpen s] y) atBot
def LemmaETailLog.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (Om : KaehlerForm A) (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s →
    Dense (secOpen s) → (∀ y, ‖s y y‖ * Real.exp (-L.φ y y) ≤ 1) → ∀ C₁ : ℝ, 0 ≤ C₁ →
    ∃ CE : ℝ, ∀ u : Fin D → X → ℝ, (∀ i, IsLemmaEPot A Om L s C₁ (u i)) →
      TailLogBound A (secOpen s) (rSec L s) (fun i => potForm Om.pot (u i)) CE
section Inhabitants
open OnePoint
open ReciprocityTheory.AnForm.M (p1 fsPot projectiveLinePairSection projLine_isSmoothPotential projLine_isPlurisubharmonic projLine_isHolomorphicSection crd0 crd1 fsPot_φ_coe
  projLineSection_infty projLineSection_coe)
end Inhabitants
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


