-- Prove2me | Definitions.hex_57.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:50:12.347171+00:00
-- url     : https://prove2.me/theorems/573bb0cc-e88b-5e8a-b178-7f6345cda851
-- title:
--   St Lemma ETrunc Tail
-- statement:
--   Definitions and structural lemmas for St Lemma ETrunc Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/StLemmaETruncTail.lean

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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh mInt)
def LemmaETruncTail.Statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : ℕ) (A : FinHolAtlas D X)
    (Om : KaehlerForm A) (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s →
    Dense (secOpen s) → (∀ y, ‖s y y‖ * Real.exp (-L.φ y y) ≤ 1) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, 1 ≤ M → ∀ v : Fin D → X → ℝ, (∀ i, A.Smooth (v i)) →
      (∀ i, IsPsh A (potForm Om.pot (v i))) → (∀ i x, -M ≤ v i x ∧ v i x ≤ 0) →
      ∀ ρ : ℝ, Real.exp 1 ≤ ρ →
        mInt A (fun i => potForm Om.pot (v i))
            ({x | x ∉ secOpen s ∨ ρ ≤ rSec L s x}.indicator 1) ≤ M ^ D * K / ρ
section Inhabitants
open ReciprocityTheory.AnForm.M (p1 fsPot projectiveLinePairSection projLine_isSmoothPotential projLine_isHolomorphicSection)
end Inhabitants
end GroundTheory.Heights₂.Heights.AnalyticLimit


