-- Prove2me | Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
-- name    : GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:57.484539+00:00
-- url     : https://prove2.me/theorems/62bd4b8a-e882-5904-90c2-5a3335cfdd51
-- title:
--   To Untilt Field Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for To Untilt Field Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_5f.hex_27.Thm_GroundTheory_PAdicHodge_TeichLift_exists_factor_annulus
import Theorems.hex_42.hex_74.Thm_GroundTheory_PAdicHodge_TeichLift_mult_mul
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
import Theorems.hex_c7.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_mult_ptExt
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
import Theorems.hex_4e.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_eq_zero_iff
import Theorems.hex_16.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_ptExt_ne_zero
import Theorems.hex_a3.hex_06.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_cons
import Theorems.hex_97.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_ne_zero
import Theorems.hex_d6.hex_66.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_nil
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
theorem ptEval_ξExt_eq (Q : T.Pt) (hQ : T.ptRad Q.1 ≤ ρ0) (X : T.int) :
    T.ptEval Q.2 hQ (T.ξExt X ρ0) = T.toUntiltField Q.2 (T.toUntilt Q.1 X) := by
  rw [ξExt, ptEval_coe]
  show T.ptEvalB Q.2 (algebraMap Γ T.B X) = _
  rw [ptEvalB_algebraMap, T.ptE_int Q.2 X.2]
theorem toUntiltField_eq_zero_iff (Q : T.Pt) (q : T.Untilt Q.1) :
    T.toUntiltField Q.2 q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have := congrArg norm h
    rw [norm_zero, T.norm_toUntiltField] at this
    exact (T.untiltNorm_eq_zero_iff Q.2).1 this
  · rintro rfl; exact map_zero _
theorem ξExt_mul_of_eq (P Q : T.Pt) {B : Γ} (hB : B ∈ T.int) (h : (P.1 : Γ) = Q.1 * B) :
    T.ξExt P.1 ρ0 = T.ξExt Q.1 ρ0 *
      ((⟨algebraMap Γ T.B B, T.algebraMap_int_mem_Econ hB ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0) := by
  rw [ξExt, ξExt, ← Completion.coe_mul]
  congr 1
  apply Subtype.ext
  show algebraMap Γ T.B P.1 = algebraMap Γ T.B Q.1 * algebraMap Γ T.B B
  rw [h, map_mul]
theorem ptEval_iff_of_ptEval_ξExt (P Q : T.Pt) (hP : T.ptRad P.1 < ρ0) (hQ : T.ptRad Q.1 < ρ0)
    (h : T.ptEval Q.2 hQ.le (T.ξExt P.1 ρ0) = 0) :
    T.ptRad P.1 = T.ptRad Q.1 ∧
      ∀ z : T.RobbaExt ρ0, T.ptEval P.2 hP.le z = 0 ↔ T.ptEval Q.2 hQ.le z = 0 := by
  rw [T.ptEval_ξExt_eq Q hQ.le, T.toUntiltField_eq_zero_iff] at h
  obtain ⟨B, hB, hPB⟩ := (T.toUntilt_eq_zero_iff (ξ := Q.1)).1 h
  have hPQB := T.ξExt_mul_of_eq (ρ0 := ρ0) P Q hB hPB
  set cB : T.RobbaExt ρ0 := ((⟨algebraMap Γ T.B B, T.algebraMap_int_mem_Econ hB ρ0⟩ : T.Econ ρ0) :
    T.RobbaExt ρ0) with hcB
  have hcB0 : cB ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPQB
    exact T.ptExt_ne_zero P.2 hPQB
  have hQr : 0 < T.ptRad Q.1 ∧ T.ptRad Q.1 < ρ0 := ⟨T.ptRad_pos' Q.2, hQ⟩
  have hm := T.mult_mul (T.ptExt_ne_zero Q.2) hcB0 hQr
  rw [← hPQB, T.mult_ptExt P.2 hQr, T.mult_ptExt Q.2 hQr, if_pos rfl] at hm
  have hr : T.ptRad Q.1 = T.ptRad P.1 := by
    by_contra hne
    rw [if_neg hne] at hm
    have := T.mult_nonneg cB (T.ptRad Q.1)
    omega
  refine ⟨hr.symm, ?_⟩

  have hredB : ‖T.red B‖ = 1 := by
    have e := congrArg T.red hPB
    rw [map_mul] at e
    have e2 := congrArg norm e
    rw [norm_mul, ← coeff_zero, ← coeff_zero] at e2
    have hQ0 : 0 < ‖T.coeff (Q.1 : Γ) 0‖ := T.ptRad_pos' Q.2
    have : ‖T.coeff (P.1 : Γ) 0‖ = ‖T.coeff (Q.1 : Γ) 0‖ := hr.symm
    rw [this] at e2
    field_simp at e2
    linarith [e2]
  have hBu : IsUnit (⟨B, hB⟩ : T.int) := T.isUnit_int_iff.2 hredB
  obtain ⟨Binv, hBinv⟩ := hBu.exists_right_inv
  set cBi : T.RobbaExt ρ0 :=
    ((⟨algebraMap Γ T.B Binv, T.algebraMap_int_mem_Econ Binv.2 ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0)
    with hcBi
  have hQP : T.ξExt Q.1 ρ0 = T.ξExt P.1 ρ0 * cBi := by
    refine T.ξExt_mul_of_eq (ρ0 := ρ0) Q P Binv.2 ?_
    have e := congrArg Subtype.val hBinv
    simp only [Subring.coe_mul, Subring.coe_one] at e
    rw [hPB, mul_assoc, e, mul_one]
  intro z
  rw [T.ptEval_eq_zero_iff P.2 hP.le, T.ptEval_eq_zero_iff Q.2 hQ.le]
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨cB * y, by rw [hPQB, mul_assoc]⟩
  · rintro ⟨y, rfl⟩; exact ⟨cBi * y, by rw [hQP, mul_assoc]⟩
theorem ptEval_ptProd_eq_zero {l : List T.Pt} (Q : T.Pt) (hQ : T.ptRad Q.1 ≤ ρ0)
    (h : T.ptEval Q.2 hQ (T.ptProd ρ0 l) = 0) : ∃ P ∈ l, T.ptEval Q.2 hQ (T.ξExt P.1 ρ0) = 0 := by
  rw [ptProd, map_list_prod, List.prod_eq_zero_iff, List.map_map] at h
  obtain ⟨P, hP, hP0⟩ := List.mem_map.1 h
  exact ⟨P, hP, hP0⟩
theorem exists_greedy (l : List T.Pt) (hl : ∀ P ∈ l, T.ptRad P.1 < ρ0) (y : T.RobbaExt ρ0) :
    ∃ (R K : List T.Pt) (y'' : T.RobbaExt ρ0),
      y = T.ptProd ρ0 R * y'' ∧ T.ptProd ρ0 l = T.ptProd ρ0 R * T.ptProd ρ0 K ∧
      (∀ P ∈ R, P ∈ l) ∧ (∀ P ∈ K, P ∈ l) ∧
      ∀ P ∈ K, ∀ hr : T.ptRad P.1 ≤ ρ0, T.ptEval P.2 hr y'' ≠ 0 := by
  induction l generalizing y with
  | nil => exact ⟨[], [], y, by rw [ptProd_nil, one_mul], by simp [ptProd], by simp, by simp, by simp⟩
  | cons P l ih =>
    have hPr := hl P List.mem_cons_self
    have hl' : ∀ Q ∈ l, T.ptRad Q.1 < ρ0 := fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)
    by_cases h0 : T.ptEval P.2 hPr.le y = 0
    · obtain ⟨y1, hy1⟩ := (T.ptEval_eq_zero_iff P.2 hPr.le y).1 h0
      obtain ⟨R, K, y'', hy, hlRK, hR, hK, hKev⟩ := ih hl' y1
      refine ⟨P :: R, K, y'', ?_, ?_, ?_, fun Q hQ => List.mem_cons_of_mem _ (hK Q hQ), hKev⟩
      · rw [hy1, hy, ptProd_cons, mul_assoc]
      · rw [ptProd_cons, ptProd_cons, hlRK, mul_assoc]
      · intro Q hQ
        rcases List.mem_cons.1 hQ with rfl | hQ
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hR Q hQ)
    · obtain ⟨R, K, y'', hy, hlRK, hR, hK, hKev⟩ := ih hl' y
      refine ⟨R, P :: K, y'', hy, ?_, fun Q hQ => List.mem_cons_of_mem _ (hR Q hQ), ?_, ?_⟩
      · rw [ptProd_cons, ptProd_cons, hlRK]; ring
      · intro Q hQ
        rcases List.mem_cons.1 hQ with rfl | hQ
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hK Q hQ)
      · intro Q hQ hr
        rcases List.mem_cons.1 hQ with rfl | hQ
        · intro hQ0
          apply h0
          rw [hy, map_mul, hQ0, mul_zero]
        · exact hKev Q hQ hr
theorem exists_stage (hRE : T.RootExists) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < ρ0)
    {x y : T.RobbaExt ρ0} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (R : List T.Pt) (x' y' : T.RobbaExt ρ0), x = T.ptProd ρ0 R * x' ∧ y = T.ptProd ρ0 R * y' ∧
      (∀ P ∈ R, a ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ b) ∧ x' ≠ 0 ∧ y' ≠ 0 ∧
      ∀ Q : T.Pt, ∀ hQ : a ≤ T.ptRad Q.1 ∧ T.ptRad Q.1 ≤ b,
        ¬ (T.ptEval Q.2 (hQ.2.trans hb.le) x' = 0 ∧ T.ptEval Q.2 (hQ.2.trans hb.le) y' = 0) := by
  obtain ⟨l, w, hlrad, hxl, hw0, hwm⟩ := T.exists_factor_annulus hRE ha hab hb hx
  obtain ⟨R, K, y'', hy'', hlRK, hR, hK, hKev⟩ :=
    T.exists_greedy l (fun P hP => (hlrad P hP).2.trans_lt hb) y
  refine ⟨R, T.ptProd ρ0 K * w, y'', ?_, hy'', fun P hP => hlrad P (hR P hP),
    mul_ne_zero (T.ptProd_ne_zero K) hw0, ?_, ?_⟩
  · rw [hxl, hlRK, mul_assoc]
  · rintro rfl; rw [mul_zero] at hy''; exact hy hy''
  · rintro Q hQ ⟨hQx, hQy⟩
    have hs : 0 < T.ptRad Q.1 ∧ T.ptRad Q.1 < ρ0 := ⟨ha.trans_le hQ.1, hQ.2.trans_lt hb⟩
    rw [map_mul, mul_eq_zero] at hQx
    rcases hQx with hK0 | hw
    · obtain ⟨P, hP, hP0⟩ := T.ptEval_ptProd_eq_zero Q _ hK0
      have hPr : T.ptRad P.1 < ρ0 := (hlrad P (hK P hP)).2.trans_lt hb
      obtain ⟨-, hiff⟩ := T.ptEval_iff_of_ptEval_ξExt P Q hPr hs.2 hP0
      exact hKev P hP hPr.le ((hiff y'').2 hQy)
    · obtain ⟨w', hw'⟩ := (T.ptEval_eq_zero_iff Q.2 _ w).1 hw
      have hw'0 : w' ≠ 0 := by rintro rfl; rw [mul_zero] at hw'; exact hw0 hw'
      have hm := T.mult_mul (T.ptExt_ne_zero Q.2) hw'0 hs
      rw [← hw', hwm _ hQ.1 hQ.2, T.mult_ptExt Q.2 hs, if_pos rfl] at hm
      have := T.mult_nonneg w' (T.ptRad Q.1)
      omega
structure GcdSt (ρ0 : Set.Ioo (0 : ℝ) 1) where
  x : T.RobbaExt ρ0
  y : T.RobbaExt ρ0
  hx : x ≠ 0
  hy : y ≠ 0
def annLo (ρ0 : Set.Ioo (0 : ℝ) 1) (k : ℕ) : ℝ := (ρ0 : ℝ) / 2 ^ (k + 2)
def annHi (ρ0 : Set.Ioo (0 : ℝ) 1) (k : ℕ) : ℝ := (ρ0 : ℝ) / 2 ^ (k + 1)
theorem annLo_pos (k : ℕ) : 0 < annLo ρ0 k := by unfold annLo; have := ρ0.2.1; positivity
theorem annLo_le (k : ℕ) : annLo ρ0 k ≤ annHi ρ0 k := by
  unfold annLo annHi
  exact div_le_div_of_nonneg_left ρ0.2.1.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
theorem annHi_lt (k : ℕ) : annHi ρ0 k < ρ0 := by
  unfold annHi
  rw [div_lt_iff₀ (by positivity)]
  have := ρ0.2.1
  have : (1 : ℝ) < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
  nlinarith
variable (hRE : T.RootExists)
include hRE
def gcdStep (k : ℕ) (S : T.GcdSt ρ0) : List T.Pt × T.GcdSt ρ0 :=
  let h := T.exists_stage hRE (annLo_pos (ρ0 := ρ0) k) (annLo_le k) (annHi_lt k) S.hx S.hy
  (Classical.choose h, ⟨Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.1,
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2.1⟩)
def gcdStates (S0 : T.GcdSt ρ0) : ℕ → T.GcdSt ρ0
  | 0 => S0
  | k + 1 => (T.gcdStep hRE k (gcdStates S0 k)).2
def gcdRemoved (S0 : T.GcdSt ρ0) (k : ℕ) : List T.Pt := (T.gcdStep hRE k (T.gcdStates hRE S0 k)).1
end TeichLift
end GroundTheory.PAdicHodge


