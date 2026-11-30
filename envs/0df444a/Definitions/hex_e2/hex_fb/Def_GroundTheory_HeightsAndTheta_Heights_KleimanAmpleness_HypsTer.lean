-- Prove2me | Definitions.hex_e2.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsTer
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsTer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:25:51.006069+00:00
-- url     : https://prove2.me/theorems/e2fbec32-cca6-582a-9a35-658d476b6c78
-- title:
--   Hyps Ter
-- statement:
--   Definitions and structural lemmas for Hyps Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/HypsTer.lean

import Mathlib
import Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver cechZc quotPart cechMap CechC)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomogIdeal)
def QuotCocycleValues.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (J : Ideal (MRingOver S ι))
    (hJ : mIdealOver S y ≤ J) (γ : K → ℤ),
    ∀ z'' ∈ cechZc ι (quotPart S J) γ 0,
      ∃ w : (∀ k, ι k) → Ω,
        (∀ d : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) → w d * genInv y γ d ∈ chartRingOver S y d) ∧
        (∀ d d' : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) → (∀ k, y ⟨k, d' k⟩ ≠ 0) →
          (w d - w d') * genInv y γ d ∈
            Submodule.span ↥(chartRingOver S y d ⊔ chartRingOver S y d') (dehom S y J d)) ∧
        ∀ t ∈ secOver S y γ,
          (∀ d : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) →
            (t - w d) * genInv y γ d ∈ Submodule.span ↥(chartRingOver S y d) (dehom S y J d)) →
          ∃ z ∈ cechZc ι (quotPart S (mIdealOver S y)) γ 0, cechMap S ι (Submodule.factor hJ) 0 z = z''
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


