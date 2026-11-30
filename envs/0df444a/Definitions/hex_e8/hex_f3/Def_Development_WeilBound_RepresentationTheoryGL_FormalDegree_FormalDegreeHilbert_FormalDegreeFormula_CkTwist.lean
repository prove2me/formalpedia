-- Prove2me | Definitions.hex_e8.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkTwist
-- name    : Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CkTwist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:01:03.883132+00:00
-- url     : https://prove2.me/theorems/e8f3a52d-c2b4-58b2-8e83-9049525f85c0
-- title:
--   Ck Twist
-- statement:
--   Definitions and structural lemmas for Ck Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/FormalDegreeFormula/CkTwist.lean

import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_28.hex_43.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTwist
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_c0.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_HW_twist_det_ne
import Theorems.hex_6b.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_twist_hasDerivAt_det_exp
import Theorems.hex_ba.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_HW_twist_smul_mem_unitary
import Theorems.hex_ab.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_HW_twist_toMK_inj
import Theorems.hex_19.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_twist_zpow_star
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
namespace PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
def twChi {ε : Fin n → Bool} (c : ℤ) (k : KG ε) : ℂ := (toMK k).det ^ c
theorem twChi_one {ε : Fin n → Bool} (c : ℤ) : twChi (ε := ε) c 1 = 1 := by
  show (toMK (1 : KG ε)).det ^ c = 1
  rw [show toMK (1 : KG ε) = 1 from rfl, Matrix.det_one, _root_.one_zpow]
theorem twChi_mul {ε : Fin n → Bool} (c : ℤ) (x y : KG ε) : twChi c (x * y) = twChi c x * twChi c y := by
  show (toMK (x * y)).det ^ c = (toMK x).det ^ c * (toMK y).det ^ c
  rw [show toMK (x * y) = toMK x * toMK y from rfl, Matrix.det_mul, mul_zpow]
theorem twChi_ne {ε : Fin n → Bool} (c : ℤ) (k : KG ε) : twChi c k ≠ 0 := zpow_ne_zero _ (twist_det_ne k)
theorem kop_one {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) : T.op 1 = 1 := by
  show ((T.τ 1 : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V) = 1
  rw [map_one]; rfl
theorem kop_mul {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (x y : KG ε) : T.op (x * y) = T.op x * T.op y := by
  show ((T.τ (x * y) : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V) = _
  rw [map_mul]; rfl
def twTau {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) : KG ε →* unitary (T.V →L[ℂ] T.V) where
  toFun k := ⟨twChi c k • T.op k, twist_smul_mem_unitary (twist_zpow_star k c) (T.τ k).2⟩
  map_one' := by
    apply Subtype.ext
    show twChi c 1 • T.op 1 = 1
    rw [twChi_one, one_smul, kop_one]
  map_mul' := by
    intro x y
    apply Subtype.ext
    show twChi c (x * y) • T.op (x * y) = (twChi c x • T.op x) * (twChi c y • T.op y)
    rw [twChi_mul, smul_mul_smul_comm, kop_mul]
theorem twTau_apply {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) (k : KG ε) :
    ((twTau T c k : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V) = twChi c k • T.op k := rfl
theorem twTau_cont {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) : Continuous (twTau T c) := by
  have hK : Continuous (fun k : KG ε => toMK k) := (continuous_toM _).comp continuous_subtype_val
  have hχc : Continuous (twChi (ε := ε) c) := (hK.matrix_det).zpow₀ c (fun k => Or.inl (twist_det_ne k))
  have hop : Continuous (fun k : KG ε => T.op k) := continuous_subtype_val.comp T.cont
  exact Continuous.subtype_mk (hχc.smul hop) _
def twD {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (T.V →L[ℂ] T.V) :=
  T.dτ + LinearMap.smulRight (Matrix.traceLinearMap (Fin n) ℂ ℂ) ((c : ℂ) • (1 : T.V →L[ℂ] T.V))
theorem twTau_irred {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) (W : Submodule ℂ T.V)
    (hW : ∀ k : KG ε, ∀ v ∈ W, ((twTau T c k : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V) v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  apply T.irred W
  intro k v hv
  have h := W.smul_mem (twChi c k)⁻¹ (hW k v hv)
  convert h using 1
  rw [twTau_apply, ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (twChi_ne c k), one_smul]
theorem twTau_hasDeriv {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : inK ε X) (γ : ℝ → KG ε) (hγ : ∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) :
    HasDerivAt (fun t => ((twTau T c (γ t) : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V)) (twD T c X) 0 := by
  have hT := T.hasDeriv X hX γ hγ
  have h0 : γ 0 = 1 := twist_toMK_inj (by
    rw [hγ 0, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]; rfl)
  have hD := twist_hasDerivAt_det_exp X
  have hD0 : (NormedSpace.exp (((0 : ℝ) : ℂ) • X)).det = 1 := by
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.det_one]
  have hZ : HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)).det ^ c) ((c : ℂ) * X.trace) 0 := by
    have h := (hasDerivAt_zpow c _ (Or.inl (by rw [hD0]; exact one_ne_zero))).comp (0 : ℝ) hD
    rw [hD0, _root_.one_zpow, mul_one] at h
    exact h
  have hP := hZ.smul hT
  have e : (fun t => ((twTau T c (γ t) : unitary (T.V →L[ℂ] T.V)) : T.V →L[ℂ] T.V)) =
      (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)).det ^ c • T.op (γ t)) := by
    funext t
    rw [twTau_apply]
    show (toMK (γ t)).det ^ c • T.op (γ t) = _
    rw [hγ t]
  rw [e]
  refine HasDerivAt.congr_deriv hP ?_
  rw [hD0, _root_.one_zpow, one_smul, h0, map_one]
  show T.dτ X + ((c : ℂ) * X.trace) • (1 : T.V →L[ℂ] T.V) = T.dτ X + X.trace • ((c : ℂ) • (1 : T.V →L[ℂ] T.V))
  rw [smul_smul, mul_comm]
theorem twD_wt {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) (a : Fin n) :
    twD T c (Matrix.single a a 1) T.w = (((Λ a + (c : ℝ) : ℝ)) : ℂ) • T.w := by
  show (T.dτ (Matrix.single a a 1) + Matrix.trace (Matrix.single a a (1 : ℂ)) •
    ((c : ℂ) • (1 : T.V →L[ℂ] T.V))) T.w = (((Λ a + (c : ℝ) : ℝ)) : ℂ) • T.w
  rw [ContinuousLinearMap.add_apply, T.w_wt, Matrix.trace_single_eq_same, one_smul,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  push_cast
  rw [add_smul]
theorem twD_hw {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) (a b : Fin n) (hab : a < b)
    (he : ε a = ε b) : twD T c (Matrix.single a b 1) T.w = 0 := by
  show (T.dτ (Matrix.single a b 1) + Matrix.trace (Matrix.single a b (1 : ℂ)) •
    ((c : ℂ) • (1 : T.V →L[ℂ] T.V))) T.w = 0
  rw [ContinuousLinearMap.add_apply, T.w_hw a b hab he, Matrix.trace_single_eq_of_ne (h := ne_of_lt hab),
    zero_smul, ContinuousLinearMap.zero_apply, add_zero]
def twistKType {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (c : ℤ) : KType ε (fun a => Λ a + (c : ℝ)) where
  V := T.V
  τ := twTau T c
  cont := twTau_cont T c
  irred := twTau_irred T c
  dτ := twD T c
  hasDeriv := twTau_hasDeriv T c
  w := T.w
  w_norm := T.w_norm
  w_wt := twD_wt T c
  w_hw := twD_hw T c
end PositivityTheory.RgFd


