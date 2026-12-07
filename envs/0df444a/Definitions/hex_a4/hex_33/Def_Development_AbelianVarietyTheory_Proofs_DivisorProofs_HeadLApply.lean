-- Prove2me | Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:16:28.840483+00:00
-- url     : https://prove2.me/theorems/a4331dbd-f7f1-584e-abe5-5b37e74146a4
-- title:
--   Head LApply
-- statement:
--   Definitions and structural lemmas for Head LApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLApply.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
namespace GlobalTheory.LocFub
open GlobalTheory.CxForm
def headL (n : ℕ) : V (n + 1) →L[ℂ] V n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun a : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ)
      (Fin.castSucc a)).comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) => ℂ)).toContinuousLinearMap)
def fibL (n : ℕ) : V 1 →L[ℂ] V (n + 1) :=
  (EuclideanSpace.proj (0 : Fin 1) : V 1 →L[ℂ] ℂ).smulRight (EuclideanSpace.single (Fin.last n) (1 : ℂ))
variable {M : Type} [TopologicalSpace M]
def pbDensC {m k : ℕ} (A : HolAtlas M m) (α : A.Fld) (Ψ : V k → M) (v : V k) : ℂ :=
  dens (pull (fderiv ℂ (A.e (A.cover (Ψ v)).choose ∘ Ψ) v)
    (α ⟨((A.cover (Ψ v)).choose, Ψ v), (A.cover (Ψ v)).choose_spec⟩))
def pbDens {m k : ℕ} (A : HolAtlas M m) (α : A.Fld) (Ψ : V k → M) (v : V k) : ℝ := (pbDensC A α Ψ v).re
def fibDensC {m : ℕ} (A : HolAtlas M m) (α : A.Fld) (φ : ℂ → M) (x : ℂ) : ℂ :=
  dens (pull ((fderiv ℂ (A.e (A.cover (φ x)).choose ∘ φ) x).comp (EuclideanSpace.proj (0 : Fin 1) : V 1 →L[ℂ] ℂ))
    (α ⟨((A.cover (φ x)).choose, φ x), (A.cover (φ x)).choose_spec⟩))
def fibDens {m : ℕ} (A : HolAtlas M m) (α : A.Fld) (φ : ℂ → M) (x : ℂ) : ℝ := (fibDensC A α φ x).re
def prodMap {N : Type} [TopologicalSpace N] {n : ℕ} (A : HolAtlas N n) (i : A.ι) (Φ : N → ℂ → M) (v : V (n + 1)) : M :=
  Φ ((A.e i).symm (headL n v)) (v (Fin.last n))
end GlobalTheory.LocFub


