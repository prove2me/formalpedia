-- Prove2me | solution 1 for GroundTheory.PAdicHodge.image_fixedPoints_fractionRing_of_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:13:54.189984+00:00
-- url     : https://prove2.me/submissions/af099a1f-9216-4199-9529-8c40be1f31c9

import Mathlib
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {G B E : Type*} [Group G] [CommRing B] [IsDomain B] [MulSemiringAction G B] [Field E]
  [MulSemiringAction G E]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (ι : B →+* E) (hι : Function.Injective ι)
    (hequiv : ∀ (g : G) (b : B), ι (g • b) = g • ι b)
    (hfix : ∀ a b : B, b ≠ 0 → (∀ g : G, g • (ι a / ι b) = ι a / ι b) →
      ∃ y : B, (∀ g : G, g • y = y) ∧ ι y = ι a / ι b) :
    letI := IsFractionRing.mulSemiringAction G B (FractionRing B)
    algebraMap B (FractionRing B) '' MulAction.fixedPoints G B =
      MulAction.fixedPoints G (FractionRing B) := by
  let := IsFractionRing.mulSemiringAction G B (FractionRing B)
  set j : FractionRing B →+* E := IsFractionRing.lift hι with hj
  have hjalg : ∀ x : B, j (algebraMap B (FractionRing B) x) = ι x := fun x =>
    IsFractionRing.lift_algebraMap _ _
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ g
    rw [← algebraMap.coe_smul', hy g]
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hfixE : ∀ g : G, g • (ι a / ι b) = ι a / ι b := by
      intro g
      have h1 := congrArg j (hx g)
      rw [smul_div₀', ← algebraMap.coe_smul', ← algebraMap.coe_smul', map_div₀, map_div₀, hjalg,
        hjalg, hjalg, hjalg, hequiv, hequiv] at h1
      rw [smul_div₀']
      exact h1
    obtain ⟨y, hy, hyab⟩ := hfix a b hb0 hfixE
    refine ⟨y, hy, j.injective ?_⟩
    rw [hjalg, hyab, map_div₀, hjalg, hjalg]
end GroundTheory.PAdicHodge
