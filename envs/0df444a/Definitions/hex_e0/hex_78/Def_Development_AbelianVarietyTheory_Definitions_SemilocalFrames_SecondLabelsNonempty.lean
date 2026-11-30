-- Prove2me | Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:18.105031+00:00
-- url     : https://prove2.me/theorems/e0787d5a-2f33-570b-9edb-b5f4b2869974
-- title:
--   Second Labels Nonempty
-- statement:
--   Definitions and structural lemmas for Second Labels Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_49.hex_0b.Thm_Formalism_HC_Frame_n0_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Diag.PG
open Formalism.BasicNotions
def bx (x eps : ℝ) : ℝ := Real.exp (x ^ eps)
def aC (x eps : ℝ) : ℝ := x ^ ((11 : ℝ) / 2) * bx x eps
def bpC (x eps : ℝ) : ℝ := aC x eps / Real.exp (x ^ (eps / 3))
variable (D : D7)
def Top (τ : D.what₂.Tau) : Prop :=
  ∃ t : D.host.TT, (D.eTau τ : D.R.GG) = D.R.tau1 t
def uFirst (τ : D.what₂.Tau) : ℝ := (((D.hc τ).u ⟨0, by have := D.R.m_add_three_le_k; omega⟩ : ℚ) : ℝ)
def uLast (τ : D.what₂.Tau) : ℝ := (((D.hc τ).u ⟨D.R.k - 1, by have := D.R.m_add_three_le_k; omega⟩ : ℚ) : ℝ)
def vFirst (τ : D.what₂.Tau) : ℝ := (((D.hc τ).v ⟨0, by have := D.R.m_add_three_le_k; omega⟩ : ℚ) : ℝ)
def vLast (τ : D.what₂.Tau) : ℝ := (((D.hc τ).v ⟨D.R.k - 2, by have := D.R.m_add_three_le_k; omega⟩ : ℚ) : ℝ)
def bFirst (τ : D.what₂.Tau) : ℝ := (((D.hc τ).b ⟨0, by have := D.R.two_le_m; omega⟩ : ℚ) : ℝ)
def bLast (τ : D.what₂.Tau) : ℝ := (((D.hc τ).b ⟨D.R.m - 1, by have := D.R.two_le_m; omega⟩ : ℚ) : ℝ)
structure RankNums (x eps CD m f k lrd Del : ℝ) : Prop where
  m_lo : x ^ ((1 : ℝ) / 4) ≤ m
  mf : m ^ 4 ≤ f
  fk : f ≤ k
  k_lo : x ^ (eps / 2) * (m ^ 5 * f * x ^ eps) ≤ k
  k_hi : k ≤ x ^ (5 : ℝ)
  lrd_lo : Real.log 2 ≤ lrd
  lrd_hi : lrd ≤ x ^ (eps / 2)
  Del_lo : (k * f * x ^ eps) ^ CD ≤ Del
  Del_hi : Real.log Del ≤ x ^ (eps / 2)
structure Glob (x eps CD Cg CT : ℝ) : Prop where
  nums : RankNums x eps CD D.R.m D.R.f D.R.k (Real.log D.host.rdE) (D.s.Del : ℝ)
  rd_lo : 2 ≤ D.host.rdE
  g_win : ∀ i, ((D.R.k : ℝ) * bx x eps) ^ 8 ≤ (D.host.g i : ℝ) ∧ (D.host.g i : ℝ) ≤ bx x eps ^ Cg
  T_win : ∀ u, bx x eps ^ ((1 / 2 : ℝ) * (D.R.m : ℝ)) ≤ ((D.mem u).A.T : ℝ) ∧
    ((D.mem u).A.T : ℝ) ≤ bx x eps ^ (CT * (D.R.m : ℝ))
  gap : ∀ τ (j : ℕ) (h : j + 1 < D.R.m), x ^ (eps / 100) * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * x ^ eps ≤
    (((D.hc τ).b ⟨j + 1, h⟩ - (D.hc τ).b ⟨j, by omega⟩ : ℚ) : ℝ)
  cloud : ∀ τ (i : Fin (D.R.k - 1)), 0 ≤ (((D.hc τ).v i : ℚ) : ℝ) ∧
    (((D.hc τ).v i : ℚ) : ℝ) ≤ 4 * (D.R.k : ℝ) * (D.s.Del : ℝ)
  off : ∀ τ, ¬ Top D τ → 4 * (D.R.k : ℝ) * (D.s.Del : ℝ) ≤ uFirst D τ - vFirst D τ ∧
    uFirst D τ - vFirst D τ ≤ 8 * (D.R.k : ℝ) * (D.s.Del : ℝ) ∧ uLast D τ = vLast D τ - 1 / 2
structure Nodes (x eps : ℝ) : Prop where
  b_win : ∀ τ j, Real.sqrt (bx x eps) ≤ (((D.hc τ).b j : ℚ) : ℝ) ∧ (((D.hc τ).b j : ℚ) : ℝ) ≤ bx x eps ^ 2
  bm : ∀ τ, bLast D τ ≤ 2 * bFirst D τ
  top : ∀ τ, Top D τ → Real.sqrt (bx x eps) ≤ uFirst D τ ∧ uFirst D τ ≤ bx x eps ^ 2 ∧
    3 ≤ bFirst D τ + uLast D τ ∧ bFirst D τ / 2 ≤ -uLast D τ
structure OneScale (x eps eta : ℝ) : Prop where
  eta_pos : 0 < eta
  eta_hi : Real.log eta ≤ x ^ (eps / 4)
  top : ∀ τ, Top D τ → uFirst D τ = (⌈aC x eps⌉ : ℝ) + ((D.R.k : ℝ) - 1) / 2 ∧
    uLast D τ = -(⌈bpC x eps⌉ : ℝ) - ((D.R.k : ℝ) - 1) / 2 ∧
    bFirst D τ = (⌈bpC x eps⌉ : ℝ) + (⌊bpC x eps / x⌋ : ℝ) ∧
    ∀ j, (((D.hc τ).e j : ℚ) : ℝ) ≤ (⌈bpC x eps⌉ : ℝ) + bpC x eps / x + eta
  off : ∀ τ, ¬ Top D τ → ∀ j, bx x eps ≤ (((D.hc τ).b j : ℚ) : ℝ) ∧ (((D.hc τ).e j : ℚ) : ℝ) ≤ bx x eps + eta + 1
def SplitLab {R : Ranks} (H : Host R) (x eps : ℝ) : Prop :=
  (∃ J : ℝ, 1 ≤ J ∧ ⌊x ^ (eps / J / 5)⌋₊ ≤ H.splitBound) ∧ (R.o : ℝ) ≤ x ^ (eps / 100) ∧
    (H.QS : ℝ) ≤ 4 * R.n * x ^ (eps / 100)
structure Labels (x eps CG : ℝ) : Prop where
  secondLabelsNonempty : D.host.T2.Nonempty
  j0 : ∃ j0 : ℕ, Real.logb 5 ((D.R.n : ℝ) * D.R.N D.R.m / D.R.m) ≤ j0 ∧ 10 * j0 + 20 ≤ D.host.Lw
  split : SplitLab D.host x eps
  CG_pos : 0 < CG
  Gam : ∀ u, Real.log (D.mem u).A.GamP = CG * (D.R.m : ℝ) ^ 5 * D.R.f * x ^ eps
def DelInt : Prop := ∃ n : ℕ, D.s.Del = n
structure LiveLabels (x eps CG : ℝ) : Prop where
  split : SplitLab D.host x eps
  CG_pos : 0 < CG
  Gam : ∀ u, Real.log (D.mem u).A.GamP = CG * (D.R.m : ℝ) ^ 5 * D.R.f * x ^ eps
structure DeadLabels {R : Ranks} (H : Host R) : Prop where
  secondLabelsNonempty : H.T2.Nonempty
  j0 : ∃ j0 : ℕ, Real.logb 5 ((R.n : ℝ) * R.N R.m / R.m) ≤ j0 ∧ 10 * j0 + 20 ≤ H.Lw
def relabel {R : Ranks} (H : Host R) (Lw : ℕ) (h : 2 ≤ Lw) : Host R :=
  { H with
    T2 := {0}
    Lw := Lw
    two_le_Lw := h
    second_set_range := fun s hs => by rw [Finset.mem_singleton.1 hs, mul_zero]; exact R.n0_pos
    second_set_no_relation := fun s₁ h₁ s₂ h₂ _ _ h12 =>
      absurd ((Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm) h12 }
def RefUntwisted : Prop :=
  ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → D.what₂.Aj j w = 0
structure TopsCoset {R : Ranks} (H : Host R) (J : ℕ) : Prop where
  lo : R.m < 2 * 2 ^ J
  hi : 2 ^ J ≤ R.m
  coset : ∃ c : R.A, ∀ t, t ∈ H.TT ↔ ∃ s : R.A, R.h t = R.h (c + 2 ^ J • s)
open Classical in

def withTops {R : Ranks} (H : Host R) (J : ℕ) (c : R.A) : Host R :=
  { H with TT := Finset.univ.filter (fun t => ∃ s : R.A, R.h t = R.h (c + 2 ^ J • s)) }
def EvenCentres : Prop := ∀ j, ∃ z : ℤ, ∑ τ, (D.hc τ).e j = 2 * z
structure ThreshNums (x eps f k N S eta v d : ℝ) : Prop where
  one_lt : 1 < x
  a_le : aC x eps ≤ bx x eps ^ 2
  av_le : aC x eps * v ≤ bx x eps ^ 2
  mul_mul_rpow_le_exp : k * N * x ^ ((11 : ℝ) / 2) ≤ Real.exp (x ^ (eps / 3))
  SY : (S + eta + f * N ^ 2) ^ 2 * (x ^ ((11 : ℝ) / 2)) ^ 3 ≤ bx x eps
  dY : 2 * x ^ ((11 : ℝ) / 2) < d
  NS : (N + 4 * S + 1) * x * Real.exp (x ^ (eps / 3)) ≤ bx x eps
def Thresholds (x eps eta : ℝ) : Prop :=
  ThreshNums x eps D.R.f D.R.k (D.R.N D.R.m) (4 * (D.R.k : ℝ) * (D.s.Del : ℝ)) eta D.host.v D.host.d
structure OneScaleDatum (x eps eta : ℝ) (J : ℕ) : Prop where
  sizes : OneScale D x eps eta
  tops : TopsCoset D.host J
  even : EvenCentres D
  thresh : Thresholds D x eps eta
  del : DelInt D
example : aC 4 0 = 2048 * Real.exp 1 := by
  unfold aC bx
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), Real.rpow_zero]
  norm_num
example : bpC 1 1 = 1 := by simp [bpC, aC, bx]
end GlobalTheory.Diag.PG
end


