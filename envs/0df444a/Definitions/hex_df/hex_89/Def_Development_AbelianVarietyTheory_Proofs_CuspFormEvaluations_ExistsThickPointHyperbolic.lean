-- Prove2me | Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T10:28:43.939147+00:00
-- url     : https://prove2.me/theorems/df89c2d7-c182-4def-af34-8601615230f5
-- title:
--   Exists Thick Point Hyperbolic
-- statement:
--   Definitions and structural lemmas for Exists Thick Point Hyperbolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsThickPointHyperbolic.lean

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a4.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOperators
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_9a.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_ScaledBoundInequality
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Theorems.hex_6b.hex_01.Thm_GlobalTheory_TraceDualMin_herm_smul_left
import Theorems.hex_e8.hex_ee.Thm_GlobalTheory_TraceDualMin_herm_smul_right
import Theorems.hex_3c.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_jp_add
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
import Theorems.hex_3f.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_add_left
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_2c.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_gI_add_left
import Theorems.hex_58.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_gI_comm
import Theorems.hex_25.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_gI_smul_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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


set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Module Submodule
open scoped nonZeroDivisors
namespace GlobalTheory
namespace ThickPoint
section Abstract
variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable {V : Type} [AddCommGroup V] [Module ℚ V]
end Abstract
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
noncomputable def traceFormOf (G : Matrix (Fin r) (Fin r) E) : LinearMap.BilinForm ℚ (Fin r → E) :=
  LinearMap.mk₂ ℚ (fun x y => Algebra.trace ℚ E (herm G x y))
    (fun x x' y => by rw [HermitianTraceFormVanishing.herm_add_left, map_add])
    (fun c x y => by
      rw [← map_smul, ← algebraMap_smul E c x, HermitianTraceFormVanishing.herm_smul_left, Algebra.smul_def])
    (fun x y y' => by simp [herm, cc, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      rw [← map_smul, ← algebraMap_smul E c y, HermitianTraceFormVanishing.herm_smul_right, Algebra.smul_def]
      simp [cc])
noncomputable def majForm (X : Data E r) (x : Frame X.Ψ r) (hx : x ∈ X.dom) :
    LinearMap.BilinForm ℝ (X.Ψ → Fin r → ℂ) :=
  LinearMap.mk₂ ℝ (MajorantOperators.gI x) (MajorantOperators.gI_add_left x)
    (fun c u v => MajorantOperators.gI_smul_left x c u v)
    (fun u v v' => by
      rw [MajorantOperators.gI_comm hx, MajorantOperators.gI_add_left, MajorantOperators.gI_comm hx v,
        MajorantOperators.gI_comm hx v'])
    (fun c u v => by
      rw [MajorantOperators.gI_comm hx, MajorantOperators.gI_smul_left, MajorantOperators.gI_comm hx v, smul_eq_mul])
noncomputable def embHom (X : Data E r) : (Fin r → E) →+ (X.Ψ → Fin r → ℂ) :=
  AddMonoidHom.mk' X.embV fun u v => by
    funext τ a
    simp [Data.embV, Data.emb]
noncomputable def reflHom (X : Data E r) (x : Frame X.Ψ r) : (Fin r → E) →+ (X.Ψ → Fin r → ℂ) :=
  AddMonoidHom.mk' (fun v τ => (2 : ℂ) • X.jp x τ (embHom X v τ)) fun u v => by
    funext τ
    simp only [map_add, Pi.add_apply, Data.jp_add, smul_add]
end ThickPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory


