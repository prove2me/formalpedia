-- Prove2me | solution 1 for GlobalTheory.EtaForm.Model.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:21:16.975072+00:00
-- url     : https://prove2.me/submissions/384a7020-5c42-4ab9-b5c4-74d5f5165f1b

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalisedMulPullIsoOrigin
import Definitions.hex_9f.hex_11.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDVal
import Definitions.hex_a8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatFullLinearLevelStructure
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_d0.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PowEqOneOfIsFullLev
import Theorems.hex_96.hex_b8.Thm_GlobalTheory_EtaForm_Model_mem_iff
import Theorems.hex_ff.hex_10.Thm_GlobalTheory_EtaForm_Model_exists_isNullVal
import Theorems.hex_ef.hex_3a.Thm_GlobalTheory_EtaForm_Model_pow_eq_one_of_isFullLev
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_a7.hex_6b.Thm_GlobalTheory_exists_faithfullyFlat_linear_level
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaForm GlobalTheory.EtaForm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.EtaForm.Model
theorem _root_.solution (hL : Laws) {R : ℕ} (hR : Odd R) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra c.F S') (φ : S →ₐ[c.F] S') (y' : FrPt Xo c S')
      (ev : LatMod Dw (R ^ 4) → (ptO Xo y'.x ⟶ Xo.univ.t.G)) (w : LatMod Dw (R ^ 4) → S'),
      φ.toRingHom.FaithfullyFlat ∧ FrMap φ y y' ∧ IsFullLev Xo (R ^ 4) y'.x ev ∧
      ∀ q, IsNullVal Xo c (R ^ 2) y' (ev q) (w q) := by
  obtain ⟨B, _, ψ, e, hψ, ha, hl, hk, hi⟩ :=
    GlobalTheory.exists_faithfullyFlat_linear_level hL E H Dw l Xo S y.x (R ^ 4) (pow_pos hR.pos 4)
  letI : Algebra c.F B := (ψ.comp (algebraMap c.F S)).toAlgebra
  let φ : S →ₐ[c.F] B := { ψ with commutes' := fun _ => rfl }
  obtain ⟨y', hy'⟩ := GlobalTheory.FramedBaseChange.exists_frMap hL E H Dw l Xo c S B φ y
  obtain ⟨x', p1, p2, p3, p4, p5, p6, p7⟩ := y'
  obtain rfl : x' = spMap ψ ≫ y.x := hy'.1
  have hq : ∀ q : LatMod Dw (R ^ 4), (Submodule.Quotient.mk (qRep q) : LatMod Dw (R ^ 4)) = q := fun q =>
    Classical.choose_spec (Submodule.Quotient.mk_surjective _ q)
  have key : ∀ a b, (Submodule.Quotient.mk a : LatMod Dw (R ^ 4)) = Submodule.Quotient.mk b → e a = e b := by
    intro a b h
    obtain ⟨d, hd⟩ := (mem_iff _ _).1 ((Submodule.Quotient.eq _).1 h)
    rw [← sub_add_cancel a b, hd, ha, hk, _root_.one_mul]
  have hev : IsFullLev Xo (R ^ 4) (spMap ψ ≫ y.x) fun q => e (qRep q) := by
    refine ⟨fun a b => ?_, fun o a => ?_, fun L _ χ a b h => ?_⟩
    · rw [← ha]
      exact key _ _ (by rw [Submodule.Quotient.mk_add, hq, hq, hq])
    · rw [← hl]
      exact key _ _ (by rw [Submodule.Quotient.mk_smul, hq, hq])
    · rw [← hq a, ← hq b, Submodule.Quotient.eq, mem_iff]
      exact hi L χ _ _ h
  have : ∀ q, ∃ w, IsNullVal Xo c (R ^ 2) ⟨_, p1, p2, p3, p4, p5, p6, p7⟩ (e (qRep q)) w := fun q =>
    exists_isNullVal Xo c hL hR.pow _ _ (by rw [← pow_mul]; exact pow_eq_one_of_isFullLev Xo hev q)
  choose w hw using this
  exact ⟨B, inferInstance, inferInstance, φ, _, _, w, hψ, hy', hev, hw⟩
end GlobalTheory.EtaForm.Model
