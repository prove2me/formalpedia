-- Prove2me | solution 1 for GlobalTheory.ProperLimit.isOpen_diff_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:31:38.604387+00:00
-- url     : https://prove2.me/submissions/b02ec659-1de7-4ab9-a66f-68dc0c6b3d4a

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_df.hex_ac.Thm_GlobalTheory_ProperLimit_GoodAt_of_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
namespace GlobalTheory.ProperLimit
theorem _root_.solution {X U P S Z : Scheme.{0}} {p : X ⟶ S} {t : P ⟶ S} [IsSeparated t] {a : Z ⟶ X} {b : Z ⟶ P}
    (h : IsPullback a b p t) (i : U ⟶ X) [IsOpenImmersion i] (δ : U ⟶ Z) (hδ : δ ≫ a = i) :
    IsOpen (a ⁻¹' Set.range i \ Set.range δ) := by
  have : IsSeparated a := MorphismProperty.of_isPullback h.flip ‹_›
  let γ : U ⟶ pullback a i := pullback.lift δ (𝟙 _) (by simpa)
  have e : γ ≫ pullback.snd a i = 𝟙 _ := pullback.lift_snd _ _ _
  have e' : γ ≫ pullback.fst a i = δ := pullback.lift_fst _ _ _
  have : IsClosedImmersion (γ ≫ pullback.snd a i) := by rw [e]; infer_instance
  have : IsClosedImmersion γ := IsClosedImmersion.of_comp γ (pullback.snd a i)
  have ho := (pullback.fst a i).isOpenEmbedding.isOpenMap _ γ.isClosedEmbedding.isClosed_range.isOpen_compl
  convert ho using 1
  rw [← Scheme.Pullback.range_fst, Set.compl_eq_univ_diff,
    Set.image_diff (pullback.fst a i).isOpenEmbedding.injective, Set.image_univ, ← Set.range_comp, ← e']
  rfl
end GlobalTheory.ProperLimit
