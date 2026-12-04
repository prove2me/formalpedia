-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.xEx_yl_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:49:52.590644+00:00
-- url     : https://prove2.me/submissions/86f9c26e-836f-4d2b-b171-0f1024ccfb0e

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_62.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFSS
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val


section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
section gen
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)
private theorem lo_le_rho_and_rho_le_hi (hP : P.OK) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ P.k - 1) (ρ : M.Ty P) :
    P.lo m ≤ M.rho P ρ m ∧ M.rho P ρ m ≤ P.hi m := by
  have hg := hP.gap m (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have h3 : ((ρ ⟨m - 1, by omega⟩ : Fin _) : ℕ) ≤ P.wid m := by
    have h4 := (ρ ⟨m - 1, by omega⟩).isLt
    have e : m - 1 + 1 = m := by omega
    simp only [Fin.val_mk, e] at h4
    omega
  have hw : (((ρ ⟨m - 1, by omega⟩ : Fin _) : ℕ) : ℝ) ≤ P.hi m - P.lo m := by
    calc (((ρ ⟨m - 1, by omega⟩ : Fin _) : ℕ) : ℝ) ≤ (P.wid m : ℝ) := by exact_mod_cast h3
      _ ≤ P.hi m - P.lo m := Nat.floor_le (by linarith)
  have h0 : (0 : ℝ) ≤ (((ρ ⟨m - 1, by omega⟩ : Fin _) : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold M.rho
  rw [dif_pos ⟨h1, h2⟩]
  constructor <;> linarith
private theorem hi_succ_lt_lo (m : ℕ) : P.hi (m + 1) < P.lo m := by
  unfold M.Par.hi M.Par.lo
  have h1 := min_le_left (P.u (m + 1)) (P.u' (m + 1))
  have h2 := le_max_left (P.u (m + 1)) (P.u' (m + 1))
  linarith
private theorem hi_le_hi_of_le (hP : P.OK) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ P.k - 1) :
    P.hi b ≤ P.hi a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih =>
    have hg := hP.gap n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h1 := hi_succ_lt_lo (P := P) n
    have h2 := ih (by omega)
    linarith
private theorem rho_lt_rho_of_lt (hP : P.OK) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ P.k - 1) (ρ : M.Ty P) :
    M.rho P ρ b < M.rho P ρ a := by
  have h1 := (lo_le_rho_and_rho_le_hi hP (by omega) hb ρ).2
  have h2 := hi_le_hi_of_le hP (a := a + 1) (b := b) (by omega) (by omega) hb
  have h3 := hi_succ_lt_lo (P := P) a
  have h4 := (lo_le_rho_and_rho_le_hi hP ha (by omega) ρ).1
  linarith
private theorem rho_ne_rho_of_ne (hP : P.OK) {l i : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1))
    (hi : i ∈ Finset.Icc 1 (P.k - 1)) (hil : i ≠ l) (ρ : M.Ty P) : M.rho P ρ i ≠ M.rho P ρ l := by
  rw [Finset.mem_Icc] at hl hi
  rcases Nat.lt_or_gt_of_ne hil with h | h
  · exact ne_of_gt (rho_lt_rho_of_lt hP hi.1 h hl.2 ρ)
  · exact ne_of_lt (rho_lt_rho_of_lt hP hl.1 h hi.2 ρ)
end gen
section intw
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
  {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
  (hsm : ∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') ρ,
      Gauge.rawR P Bs.μsec e (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ ∈ MA.smSub P.r P.TT)
include hsm
end intw
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
end

set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
theorem _root_.solution (hP : P.OK) {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) (ρ : M.Ty P) :
    M.xEx P {l} ρ ((yl l ρ : ℝ) : ℂ) ≠ 0 := by
  unfold M.xEx yl
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  have hne := rho_ne_rho_of_ne hP hl hi.1 hi.2 ρ
  intro h
  apply hne
  have h' : ((-(M.rho P ρ l) + M.rho P ρ i : ℝ) : ℂ) = 0 := by exact_mod_cast h
  have h'' := Complex.ofReal_eq_zero.mp h'
  linarith
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
