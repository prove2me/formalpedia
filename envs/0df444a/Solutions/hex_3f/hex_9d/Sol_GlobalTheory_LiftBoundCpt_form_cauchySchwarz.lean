-- Prove2me | solution 1 for GlobalTheory.LiftBoundCpt.form_cauchySchwarz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:56.718915+00:00
-- url     : https://prove2.me/submissions/9aea75af-66b1-44f9-8507-2598074c64d0

import Mathlib
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_95.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegLift
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable
import Definitions.hex_88.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableWeightNormSq
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiftBoundOfCompactPositivity
import Theorems.hex_d5.hex_b3.Thm_Formalism_FourierDecayAlt_P_B4_cv_add
import Theorems.hex_20.hex_2a.Thm_Formalism_FourierDecayAlt_P_B4_cv_zero
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_ce.hex_0c.Thm_Formalism_FourierDecayAlt_P_PBG_decV_of_nice
import Theorems.hex_7c.hex_89.Thm_Formalism_FourierDecayAlt_P_PBL_cv_add
import Theorems.hex_88.hex_18.Thm_Formalism_FourierDecayAlt_P_PBL_cv_smul
import Theorems.hex_2e.hex_90.Thm_Formalism_FourierDecayAlt_P_PBL_cv_zero
import Theorems.hex_28.hex_96.Thm_Formalism_FourierDecayAlt_P_PBL_exists_norm_bound_three_families
import Theorems.hex_7b.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBL_herm_of_nonneg
import Theorems.hex_c8.hex_b6.Thm_Formalism_FourierDecayAlt_P_TBBx5_cs_abs
import Theorems.hex_93.hex_fc.Thm_GlobalTheory_FormsFromXi_formLev_add_smul_left
import Theorems.hex_bd.hex_73.Thm_GlobalTheory_FormsFromXi_formLev_add_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LiftBoundCpt
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5 Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.LiftBoundCpt
theorem _root_.solution (hXi : B.XiExists) (hA : P5.ThmPActualCpt) (hFP : PBL.FormPosCpt) (p : KB.Pl P Wp Wq) (j : ℕ)
    (hj : j ≤ P.r) (w : List C.Letter) (hw : KB.CutWord P p.l0 w)
    (x y : Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp))
    (hx : PBL.CV (p.T.bs j) x) (hy : PBL.CV (p.T.bs j) y) :
    ‖p.form j hj w x y‖ ^ 2 ≤ (p.form j hj w x x).re * (p.form j hj w y y).re := by
  let VT := Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)
  have hadd : ∀ x y : VT, PBL.CV (p.T.bs j) x → PBL.CV (p.T.bs j) y → PBL.CV (p.T.bs j) (x + y) :=
    fun _ _ => PBL.cv_add
  have hsmul : ∀ (c : ℂ) (x : VT), PBL.CV (p.T.bs j) x → PBL.CV (p.T.bs j) (c • x) := fun c _ => PBL.cv_smul c
  have hl : ∀ (x₁ x₂ y : VT) (c : ℂ), PBL.CV (p.T.bs j) x₁ → PBL.CV (p.T.bs j) x₂ → PBL.CV (p.T.bs j) y →
      p.form j hj w (x₁ + c • x₂) y = p.form j hj w x₁ y + c * p.form j hj w x₂ y :=
    fun x₁ x₂ y c h₁ h₂ h₃ => by
      obtain ⟨ε, -, a, b, d⟩ := PBL.exists_norm_bound_three_families h₁ h₂ h₃
      exact FormsFromXi.formLev_add_smul_left hXi P p.T (M.sgn P p.l0) ⟨j, by omega⟩ w x₁ x₂ y c
        (PBG.decV_of_nice a) (PBG.decV_of_nice b) (PBG.decV_of_nice d)
  have hr : ∀ (x y₁ y₂ : VT) (c : ℂ), PBL.CV (p.T.bs j) x → PBL.CV (p.T.bs j) y₁ → PBL.CV (p.T.bs j) y₂ →
      p.form j hj w x (y₁ + c • y₂) = p.form j hj w x y₁ + conj c * p.form j hj w x y₂ :=
    fun x y₁ y₂ c h₁ h₂ h₃ => by
      obtain ⟨ε, -, a, b, d⟩ := PBL.exists_norm_bound_three_families h₁ h₂ h₃
      exact FormsFromXi.formLev_add_smul_right hXi P p.T (M.sgn P p.l0) ⟨j, by omega⟩ w x y₁ y₂ c
        (PBG.decV_of_nice a) (PBG.decV_of_nice b) (PBG.decV_of_nice d)
  have hp : ∀ x : VT, PBL.CV (p.T.bs j) x → 0 ≤ p.form j hj w x x :=
    fun x hx => hFP hA Wp Wq P p j hj w hw x hx
  refine cs_abs (PBL.CV (p.T.bs j)) (p.form j hj w) hadd hsmul hl hr hp x y hx hy ?_
  exact PBL.herm_of_nonneg (PBL.CV (p.T.bs j)) (p.form j hj w) PBL.cv_zero hadd hsmul hl hr hp x y hx hy
end GlobalTheory.LiftBoundCpt
