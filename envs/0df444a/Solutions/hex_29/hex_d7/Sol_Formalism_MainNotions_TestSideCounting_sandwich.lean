-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:43:41.986373+00:00
-- url     : https://prove2.me/submissions/a87b0490-9be2-4542-bcdb-92917a5d4680

import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_c4.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRAddRight
import Theorems.hex_9d.hex_fc.Thm_Formalism_MainNotions_TestSideCounting_TY_apply
import Theorems.hex_05.hex_d1.Thm_Formalism_MainNotions_TestSideCounting_int_pair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_4e.hex_66.Thm_Formalism_L2_G_Model_flat_lam
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla
import Theorems.hex_c4.hex_ed.Thm_Formalism_MainNotions_TestSideCounting_Aa_dual
import Theorems.hex_f5.hex_59.Thm_Formalism_MainNotions_TestSideCounting_fockR_Lin_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Lin Th0 Aa Lin_comp Lin_one Lin_Pol Th0_inj mem_tens_nabla mem_tens_dw map_Pol mem_Pol VS
  letterWt_anti flat_lam)
open Formalism.L2.G.Model.TS
variable {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] {n' m : ℕ}
variable {d : Fin n' → ℕ} (thK : ↥(Pol Kf (ι := Fin n') (m + 1) d) ≃ₗ[Kf] ↥(Vsp Kf (flW (m := m) d)))
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hm : 1 ≤ m)
    (hthK : ∀ P, ((thK P : ↥(Vsp Kf (flW (m := m) d))) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) =
      Th0 Kf m (vecE n') (P : MvPolynomial (Fin n' × Fin (m + 1)) Kf))
    (p κ : ℕ) (hMD : MultDiv O p κ (k := m + 1) d)
    (M : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hM : ∀ s, IsUnit (M s).det)
    (u y : ↥(Vsp Kf (flW (m := m) d)))
    (hu : (u : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) ∈ LatM O d M)
    (hy : (y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) ∈ LatM O d (fun s => ((M s)⁻¹).transpose)) :
    TY thK ((p : Kf) ^ κ / (((∏ s, (d s).factorial : ℕ) : ℕ) : Kf)) y u ∈ Set.range (algebraMap O Kf) := by
  obtain ⟨F, hF, hFu⟩ := (mem_tens_nabla O Kf m hm (vecE n') d M hM _).mp hu
  have hM' : ∀ s, IsUnit (((M s)⁻¹).transpose).det := fun s => by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det _ (hM s)
  obtain ⟨G, hG, hGy⟩ := (mem_tens_nabla O Kf m hm (vecE n') d _ hM' _).mp hy
  have hP : ((thK.symm u : ↥(Pol Kf (ι := Fin n') (m + 1) d)) : MvPolynomial (Fin n' × Fin (m + 1)) Kf) =
      Lin (fun s => Aa (vecE n' s) (M s)⁻¹) (map (algebraMap O Kf) F) := by
    apply Th0_inj Kf m hm (vecE n') d _ _ (thK.symm u).2 (Lin_Pol _ _ (map_Pol _ _ hF))
    rw [← hthK, LinearEquiv.apply_symm_apply, ← hFu]
  have hQ : ((thK.symm y : ↥(Pol Kf (ι := Fin n') (m + 1) d)) : MvPolynomial (Fin n' × Fin (m + 1)) Kf) =
      Lin (fun s => Aa (vecE n' s) (((M s)⁻¹).transpose)⁻¹) (map (algebraMap O Kf) G) := by
    apply Th0_inj Kf m hm (vecE n') d _ _ (thK.symm y).2 (Lin_Pol _ _ (map_Pol _ _ hG))
    rw [← hthK, LinearEquiv.apply_symm_apply, ← hGy]
  have e := TY_apply thK ((p : Kf) ^ κ / (((∏ s, (d s).factorial : ℕ) : ℕ) : Kf)) (thK.symm u) (thK.symm y)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at e
  obtain ⟨z, hz⟩ := int_pair (Kf := Kf) p κ hMD F hF G
  refine ⟨z, ?_⟩
  rw [e, hP, hQ, fockR_Lin_dual _ _ (fun s => Aa_dual (vecE n' s) (M s) (hM s))]
  exact hz.symm
end Formalism.MainNotions.TestSideCounting
