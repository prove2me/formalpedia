-- Prove2me | Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
-- name    : GroundTheory_PAdicHodge_CauchySeqOfIncrements
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:41.337268+00:00
-- url     : https://prove2.me/theorems/72a3c8f1-b6fb-5715-9add-c42d095aec37
-- title:
--   Cauchy Seq Of Increments
-- statement:
--   Definitions and structural lemmas for Cauchy Seq Of Increments, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CauchySeqOfIncrements.lean

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_77.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_mono
import Theorems.hex_0d.hex_d7.Thm_GroundTheory_PAdicHodge_TeichLift_cauchySeq_of_extNorm
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_e2.hex_bb.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_normPtExt
import Theorems.hex_66.hex_ac.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_normPtExt_sub_one
import Theorems.hex_87.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_sub_comm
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
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
def RootExists : Prop :=
  ∀ (ρ0 : Set.Ioo (0 : ℝ) 1) (x : T.RobbaExt ρ0), x ≠ 0 → ∀ r : ℝ, 0 < r → r < ρ0 →
    1 ≤ T.mult x r → ∃ (ξ : T.int) (hξ : T.IsPrimOne ξ), T.ptRad ξ = r ∧ ∃ y, x = T.ξExt ξ ρ0 * y
abbrev Pt := {ξ : T.int // T.IsPrimOne ξ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
def ptProd (ρ0 : Set.Ioo (0 : ℝ) 1) (l : List T.Pt) : T.RobbaExt ρ0 :=
  (l.map fun P => T.ξExt P.1 ρ0).prod
theorem cauchySeq_of_increments {z : ℕ → T.RobbaExt ρ0}
    (h : ∀ ρ, Tendsto (fun n => T.extNorm ρ0 ρ (z (n + 1) - z n)) atTop (𝓝 0)) :
    CauchySeq z := by
  refine T.cauchySeq_of_extNorm fun ρ ε hε => ?_
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 (h ρ)) ε hε
  have hinc : ∀ n ≥ J, T.extNorm ρ0 ρ (z (n + 1) - z n) < ε := fun n hn => by
    have := hJ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (T.extNorm_nonneg _ _)] at this
  have key : ∀ k ≥ J, ∀ j, T.extNorm ρ0 ρ (z (k + j) - z k) < ε := by
    intro k hk j
    induction j with
    | zero => rw [add_zero, sub_self, extNorm_zero]; exact hε
    | succ j ih =>
      have := T.extNorm_add_le ρ (z (k + j + 1) - z (k + j)) (z (k + j) - z k)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt (hinc _ (by omega)) ih)
  refine ⟨J, fun j hj k hk => ?_⟩
  rcases le_total k j with hkj | hjk
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact key k hk i
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
    rw [extNorm_sub_comm]
    exact key j hj i
structure InfProd (ρ0 : Set.Ioo (0 : ℝ) 1) where

  g : ℕ → T.RobbaExt ρ0
  one_le_norm : ∀ n ρ, 1 ≤ T.extNorm ρ0 ρ (g n)
  tendsto_sub_one : ∀ ρ, Tendsto (fun n => T.extNorm ρ0 ρ (g n - 1)) atTop (𝓝 0)
namespace InfProd
variable {T} (F : T.InfProd ρ0)
def part (n : ℕ) : T.RobbaExt ρ0 := ∏ i ∈ Finset.range n, F.g i
theorem part_succ (n : ℕ) : F.part (n + 1) = F.part n * F.g n := by
  simp [part, Finset.prod_range_succ]
theorem eventually_norm_eq_one (ρ : Set.Ioc (0 : ℝ) ρ0) :
    ∀ᶠ n in atTop, T.extNorm ρ0 ρ (F.g n) = 1 := by
  filter_upwards [(F.tendsto_sub_one ρ).eventually (gt_mem_nhds one_pos)] with n hn
  refine le_antisymm ?_ (F.one_le_norm n ρ)
  have := T.extNorm_add_le ρ (F.g n - 1) 1
  rw [sub_add_cancel, extNorm_one] at this
  exact this.trans (max_le hn.le le_rfl)
theorem exists_bound (ρ : Set.Ioc (0 : ℝ) ρ0) : ∃ B, ∀ n, T.extNorm ρ0 ρ (F.part n) ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (F.eventually_norm_eq_one ρ)
  refine ⟨T.extNorm ρ0 ρ (F.part N), fun n => ?_⟩
  have mono : ∀ k, T.extNorm ρ0 ρ (F.part k) ≤ T.extNorm ρ0 ρ (F.part (k + 1)) := fun k => by
    rw [part_succ, extNorm_mul]
    exact le_mul_of_one_le_right (T.extNorm_nonneg _ _) (F.one_le_norm k ρ)
  have stab : ∀ j, T.extNorm ρ0 ρ (F.part (N + j)) = T.extNorm ρ0 ρ (F.part N) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc, part_succ, extNorm_mul, hN (N + j) (by omega), mul_one, ih]
  have monoLe : ∀ a b, a ≤ b → T.extNorm ρ0 ρ (F.part a) ≤ T.extNorm ρ0 ρ (F.part b) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (mono b)
  rcases le_total n N with h | h
  · exact monoLe n N h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [stab]
theorem cauchySeq_part : CauchySeq F.part := by
  refine T.cauchySeq_of_increments fun ρ => ?_
  obtain ⟨B, hB⟩ := F.exists_bound ρ
  have hB0 : 0 ≤ B := (T.extNorm_nonneg _ _).trans (hB 0)
  have hmul := (F.tendsto_sub_one ρ).const_mul B
  rw [mul_zero] at hmul
  refine squeeze_zero (fun n => T.extNorm_nonneg _ _) (fun n => ?_) hmul
  rw [part_succ, show F.part n * F.g n - F.part n = F.part n * (F.g n - 1) by ring, extNorm_mul]
  exact mul_le_mul_of_nonneg_right (hB n) (T.extNorm_nonneg _ _)
def prod : T.RobbaExt ρ0 := Classical.choose (cauchySeq_tendsto_of_complete F.cauchySeq_part)
def shift (k : ℕ) : T.InfProd ρ0 where
  g n := F.g (k + n)
  one_le_norm n ρ := F.one_le_norm (k + n) ρ
  tendsto_sub_one ρ := (F.tendsto_sub_one ρ).comp (tendsto_atTop_atTop_of_monotone
    (fun _ _ h => by omega) fun n => ⟨n, by omega⟩)
end InfProd
def normProd (ρ0 : Set.Ioo (0 : ℝ) 1) (l : List T.Pt) : T.RobbaExt ρ0 :=
  (l.map fun P => T.normPtExt P.2 ρ0).prod
theorem normProd_nil : T.normProd ρ0 [] = 1 := rfl
theorem normProd_cons (P : T.Pt) (l : List T.Pt) :
    T.normProd ρ0 (P :: l) = T.normPtExt P.2 ρ0 * T.normProd ρ0 l := by
  simp [normProd]
theorem one_le_norm_normPtExt (P : T.Pt) (ρ : Set.Ioc (0 : ℝ) ρ0) :
    1 ≤ T.extNorm ρ0 ρ (T.normPtExt P.2 ρ0) := by
  rw [T.extNorm_normPtExt P.2]; exact le_max_left _ _
theorem one_le_norm_normProd (l : List T.Pt) (ρ : Set.Ioc (0 : ℝ) ρ0) :
    1 ≤ T.extNorm ρ0 ρ (T.normProd ρ0 l) := by
  induction l with
  | nil => rw [normProd_nil, extNorm_one]
  | cons P l ih =>
    rw [normProd_cons, extNorm_mul]
    exact one_le_mul_of_one_le_of_one_le (T.one_le_norm_normPtExt P ρ) ih
theorem norm_normProd_of_le {l : List T.Pt} {s : ℝ} (hs : 0 ≤ s) (hl : ∀ P ∈ l, T.ptRad P.1 ≤ s)
    (ρ : Set.Ioc (0 : ℝ) ρ0) (hsρ : s ≤ ρ) :
    T.extNorm ρ0 ρ (T.normProd ρ0 l) = 1 ∧ T.extNorm ρ0 ρ (T.normProd ρ0 l - 1) ≤ s / ρ := by
  have hρ := rad_pos ρ0 ρ
  induction l with
  | nil =>
    rw [normProd_nil, extNorm_one, sub_self, extNorm_zero]
    exact ⟨rfl, div_nonneg hs hρ.le⟩
  | cons P l ih =>
    obtain ⟨h1, h2⟩ := ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)
    have hP := hl P List.mem_cons_self
    have hPr : T.ptRad P.1 / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
    have hfP : T.extNorm ρ0 ρ (T.normPtExt P.2 ρ0) = 1 := by
      rw [T.extNorm_normPtExt P.2, max_eq_left hPr]
    refine ⟨by rw [normProd_cons, extNorm_mul, hfP, h1, one_mul], ?_⟩
    rw [normProd_cons, show T.normPtExt P.2 ρ0 * T.normProd ρ0 l - 1 =
      (T.normPtExt P.2 ρ0 - 1) * T.normProd ρ0 l + (T.normProd ρ0 l - 1) by ring]
    refine (T.extNorm_add_le ρ _ _).trans (max_le ?_ h2)
    rw [extNorm_mul, h1, mul_one, T.extNorm_normPtExt_sub_one P.2]
    exact div_le_div_of_nonneg_right hP hρ.le
def unitProd (ρ0 : Set.Ioo (0 : ℝ) 1) (l : List T.Pt) : T.RobbaExt ρ0 :=
  (l.map fun P => T.normUnit P.2 ρ0).prod
def unitProdInv (ρ0 : Set.Ioo (0 : ℝ) 1) (l : List T.Pt) : T.RobbaExt ρ0 :=
  (l.map fun P => T.normUnitInv (ξ := P.1) ρ0).prod
def InfProd.ofLists (ρ0 : Set.Ioo (0 : ℝ) 1) (ls : ℕ → List T.Pt) (s : ℕ → ℝ)
    (hs0 : ∀ n, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 0)) (hl : ∀ n, ∀ P ∈ ls n, T.ptRad P.1 ≤ s n) :
    T.InfProd ρ0 where
  g n := T.normProd ρ0 (ls n)
  one_le_norm n ρ := T.one_le_norm_normProd _ ρ
  tendsto_sub_one ρ := by
    have hρ := rad_pos ρ0 ρ
    have hlim : Tendsto (fun n => s n / ρ) atTop (𝓝 0) := by
      simpa using hs.div_const (ρ : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n => T.extNorm_nonneg _ _) ?_ hlim
    filter_upwards [hs.eventually (ge_mem_nhds hρ)] with n hn
    exact (T.norm_normProd_of_le (hs0 n) (hl n) ρ hn).2
end TeichLift
end GroundTheory.PAdicHodge


