-- Prove2me | Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ParOfTraceOne
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ParOfTraceOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:09:07.098402+00:00
-- url     : https://prove2.me/theorems/078b01cf-7199-58ca-bb97-372c2a21dd59
-- title:
--   Par Of Trace One
-- statement:
--   Definitions and structural lemmas for Par Of Trace One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ParOfTraceOne.lean

import Mathlib
import Definitions.hex_fd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_TorusAtExists
import Definitions.hex_dc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_f0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsGeneratorsLattice
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_e2.hex_54.Thm_GlobalTheory_TupleSumPos_act_add_vec
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorusFrameRigid
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
def hfR (ι : Type) [Fintype ι] : EuclideanSpace ℂ ι →ₗ[ℝ] EuclideanSpace ℂ ι →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ Hf
    (fun u v w => by simp [Hf, add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp [Hf, Finset.mul_sum, mul_assoc])
    (fun u v w => by simp [Hf, mul_add, Finset.sum_add_distrib])
    (fun c u v => by simp [Hf, Finset.mul_sum, mul_left_comm])
def actR (dim : (E →+* ℂ) → ℕ) (α : 𝓞 E) : Vsp dim →ₗ[ℝ] Vsp dim where
  toFun := act α
  map_add' := GlobalTheory.TupleSumPos.act_add_vec α
  map_smul' c v := by ext i; simp [act, mul_left_comm]
structure Match (Y Y' : PT E) (ψ : Vsp Y.dim ≃ₗ[ℝ] Vsp Y'.dim) : Prop where
  lat : ∀ y, y ∈ Y.L ↔ ψ y ∈ Y'.L
  act : ∀ α y, ψ (act α y) = act α (ψ y)
  herm : (∀ u v, Hf (ψ u) (ψ v) = Hf u v) ∨ ∀ u v, Hf (ψ u) (ψ v) = conj (Hf u v)
variable {Y Y' : PT E} {ψ : Vsp Y.dim ≃ₗ[ℝ] Vsp Y'.dim}
variable [IsCMField E] {r : ℕ} {X : Data E r} {x : Frame X.Ψ r}
open GlobalTheory.SemicharIndep
def EpsBy (Y : PT E) (w : 𝓞 E) : Prop := ∀ y ∈ Y.L, (Y.eps y : ℝ) = Real.cos (Real.pi * (Hf y (act w y)).im)
end GlobalTheory.TorusFrameRigid


