-- Prove2me | solution 1 for GlobalTheory.AbCoh.pull_comp_cup_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:15:30.64294+00:00
-- url     : https://prove2.me/submissions/5c6616d0-4ce0-4533-b1d7-d29da4ace688

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_bd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupId
import Theorems.hex_6a.hex_f4.Thm_GlobalTheory_CechDR_pullHO1_comp
import Theorems.hex_21.hex_65.Thm_GlobalTheory_CechDR_pullHO2_comp
import Theorems.hex_57.hex_71.Thm_GlobalTheory_CechDR_pullForm_comp
import Theorems.hex_23.hex_9d.Thm_GlobalTheory_CechDR_pullHH1_comp
import Theorems.hex_15.hex_91.Thm_GlobalTheory_CechDR_pullHH2_comp
import Theorems.hex_6a.hex_70.Thm_GlobalTheory_CechDR_pullHO2_cup
import Theorems.hex_34.hex_4c.Thm_GlobalTheory_CechDR_pullHH2_cupHH
import Theorems.hex_ec.hex_52.Thm_GlobalTheory_CechDR_toHO1_pullHH1
import Theorems.hex_60.hex_d1.Thm_GlobalTheory_CechDR_pullHO1_id
import Theorems.hex_8d.hex_5a.Thm_GlobalTheory_CechDR_pullHO2_id
import Theorems.hex_bf.hex_b6.Thm_GlobalTheory_CechDR_pullForm_id
import Theorems.hex_e8.hex_fa.Thm_GlobalTheory_CechDR_pullHH1_id
import Theorems.hex_4d.hex_c2.Thm_GlobalTheory_CechDR_pullHH2_id
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh
namespace GlobalTheory.AbCoh
theorem _root_.solution : (∀ (R R' : Type) [CommRing R] [CommRing R'] (X X' : Scheme.{0}) (s : X ⟶ Sp R) (s' : X' ⟶ Sp R') (σ : R →+* R') (φ : X' ⟶ X) (h : φ ≫ s = s' ≫ spMap σ) (R'' : Type) [CommRing R''] (X'' : Scheme.{0}) (s'' : X'' ⟶ Sp R'') (τ : R' →+* R'') (ψ : X'' ⟶ X') (h' : ψ ≫ s' = s'' ≫ spMap τ) (ρ : R →+* R'') (χ : X'' ⟶ X) (h'' : χ ≫ s = s'' ≫ spMap ρ), χ = ψ ≫ φ → (∀ r, ρ r = τ (σ r)) → (∀ a, pullHO1 h' (pullHO1 h a) = pullHO1 h'' a) ∧ (∀ a, pullHO2 h' (pullHO2 h a) = pullHO2 h'' a) ∧ (∀ a, GlobalTheory.CechDR.pullForm h' (GlobalTheory.CechDR.pullForm h a) = GlobalTheory.CechDR.pullForm h'' a) ∧ (∀ a, pullHH1 h' (pullHH1 h a) = pullHH1 h'' a) ∧ ∀ a, pullHH2 h' (pullHH2 h a) = pullHH2 h'' a) ∧ (∀ (R R' : Type) [CommRing R] [CommRing R'] (X X' : Scheme.{0}) (s : X ⟶ Sp R) (s' : X' ⟶ Sp R') (σ : R →+* R') (φ : X' ⟶ X) (h : φ ≫ s = s' ≫ spMap σ), (∀ a b, pullHO2 h (cup _ a b) = cup _ (pullHO1 h a) (pullHO1 h b)) ∧ (∀ a b, pullHH2 h (cupHH s a b) = cupHH s' (pullHH1 h a) (pullHH1 h b)) ∧ ∀ a, toHO1 s' (pullHH1 h a) = pullHO1 h (toHO1 s a)) ∧ ∀ (R : Type) [CommRing R] (A : Over (Sp R)), (∀ a, pO1 (𝟙 A) a = a) ∧ (∀ a, structureSheafH2Pullback (𝟙 A) a = a) ∧ (∀ a, pF (𝟙 A) a = a) ∧ (∀ a, deRhamH1Pullback (𝟙 A) a = a) ∧ ∀ a, deRhamH2Pullback (𝟙 A) a = a := by
  refine ⟨?_, ?_, ?_⟩
  · intro R R' _ _ X X' s s' σ φ h R'' _ X'' s'' τ ψ h' ρ χ h'' hχ hρ
    subst hχ
    obtain rfl : ρ = τ.comp σ := RingHom.ext hρ
    exact ⟨pullHO1_comp h h' h'', pullHO2_comp h h' h'', pullForm_comp h h' h'', pullHH1_comp h h' h'',
      pullHH2_comp h h' h''⟩
  · intro R R' _ _ X X' s s' σ φ h
    exact ⟨pullHO2_cup h, pullHH2_cupHH h, toHO1_pullHH1 h⟩
  · intro R _ A
    exact ⟨pullHO1_id (ovw (𝟙 A)), pullHO2_id (ovw (𝟙 A)), pullForm_id (ovw (𝟙 A)),
      pullHH1_id (ovw (𝟙 A)), pullHH2_id (ovw (𝟙 A))⟩
end GlobalTheory.AbCoh
