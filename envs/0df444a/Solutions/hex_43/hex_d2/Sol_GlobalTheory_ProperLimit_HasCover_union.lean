-- Prove2me | solution 1 for GlobalTheory.ProperLimit.HasCover.union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:23:40.816689+00:00
-- url     : https://prove2.me/submissions/79349e76-dfc1-44c4-9925-a1a246422abf

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_df.hex_ac.Thm_GlobalTheory_ProperLimit_GoodAt_of_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
namespace GlobalTheory.ProperLimit
namespace HasCover
theorem _root_.solution {X S : Scheme.{0}} {p : X ⟶ S} {V V' : Set X} (h : HasCover p V) (h' : HasCover p V') :
    HasCover p (V ∪ V') := by
  obtain ⟨Y, P, π, q, t, _, _, _, w, H⟩ := h
  obtain ⟨Y', P', π', q', t', _, _, _, w', H'⟩ := h'
  let Q : pullback π π' ⟶ pullback t t' :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _ ≫ q') (by
      rw [Category.assoc, Category.assoc, ← w, ← w', pullback.condition_assoc])
  have e₁ : Q ≫ pullback.fst _ _ = pullback.fst _ _ ≫ q := pullback.lift_fst _ _ _
  have e₂ : Q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ q' := pullback.lift_snd _ _ _
  refine ⟨_, _, pullback.fst π π' ≫ π, Q, pullback.fst t t' ≫ t, inferInstance, inferInstance, inferInstance,
    by rw [reassoc_of% e₁, Category.assoc, w], ?_⟩
  rintro y (hy | hy)
  · exact GoodAt.of_comp e₁.symm (H _ hy)
  · rw [pullback.condition] at hy
    exact GoodAt.of_comp e₂.symm (H' _ hy)
end HasCover
end GlobalTheory.ProperLimit
