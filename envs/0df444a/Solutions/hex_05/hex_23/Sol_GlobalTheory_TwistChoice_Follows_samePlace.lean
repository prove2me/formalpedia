-- Prove2me | solution 1 for GlobalTheory.TwistChoice.Follows.samePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:16:09.090755+00:00
-- url     : https://prove2.me/submissions/e8bfe01a-cd2a-4d66-9abb-4558492f81ad

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_a7.hex_2f.Thm_GlobalTheory_TwistChoice_Follows_trans
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
namespace Follows
theorem _root_.solution (h : Follows D₀ E₀ D E) {i₀ j₀ : D₀.ntw.Tw} {i j : D.ntw.Tw} (hi : HEq i₀ i) (hj : HEq j₀ j)
    (b b' : Bool) : SamePlace i₀ b j₀ b' ↔ SamePlace i b j b' := by
  obtain ⟨h1, -, ⟨φ, h3⟩, -⟩ := h
  have h2 := (same_basic h1.gal h1.set h1.frm).2.2.2.2
  have h4 := fun x : 𝓞 ↥D₀.LL0 => (h2 _ _ hi).2.2 _ _ (h3 _ _ hi b (x : ↥D₀.LL0))
  have h5 := fun x : 𝓞 ↥D₀.LL0 => (h2 _ _ hj).2.2 _ _ (h3 _ _ hj b' (x : ↥D₀.LL0))
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨x₀, rfl⟩ := (RingOfIntegers.mapRingEquiv φ).surjective x
    exact (h4 x₀).symm.trans ((h x₀).trans (h5 x₀))
  · exact (h4 x).trans ((h (RingOfIntegers.mapRingEquiv φ x)).trans (h5 x).symm)
end Follows
end GlobalTheory.TwistChoice
