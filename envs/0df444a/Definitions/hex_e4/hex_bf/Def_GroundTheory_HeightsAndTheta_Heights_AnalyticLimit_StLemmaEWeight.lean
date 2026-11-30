-- Prove2me | Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:11.017535+00:00
-- url     : https://prove2.me/theorems/e4bfeb43-1bc9-5a7f-98ec-dd8427e3e72a
-- title:
--   St Lemma EWeight
-- statement:
--   Definitions and structural lemmas for St Lemma EWeight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StLemmaEWeight.lean

import Mathlib
import Definitions.hex_68.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETrunc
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh)
def LemmaEWeight.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (Om : KaehlerForm A) (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ l : ℝ, 1 ≤ l → ∃ w : X → ℝ, A.Smooth w ∧ IsPsh A (potForm Om.pot w) ∧
      (∀ x ∈ secOpen s, min (c₀ * rSec L s x) l ≤ -w x ∧ -w x ≤ c₀ * rSec L s x + 1) ∧
      (∀ x, x ∉ secOpen s → l ≤ -w x)
section Inhabitants
open ReciprocityTheory.AnForm.M (p1 fsPot projectiveLinePairSection projLine_isSmoothPotential projLine_isHolomorphicSection)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


