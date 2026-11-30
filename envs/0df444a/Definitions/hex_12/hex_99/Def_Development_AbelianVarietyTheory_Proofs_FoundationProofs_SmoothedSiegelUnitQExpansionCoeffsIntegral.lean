-- Prove2me | Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:28:18.904823+00:00
-- url     : https://prove2.me/theorems/12998ca3-d4f3-4d21-83a5-815f1187dfd3
-- title:
--   Smoothed Siegel Unit QExpansion Coeffs Integral
-- statement:
--   Definitions and structural lemmas for Smoothed Siegel Unit QExpansion Coeffs Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_e6.hex_04.Thm_GlobalTheory_QFam_HasQ_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
namespace GlobalTheory.SiegQ
def tc (F : ℂ → ℂ) (n : ℕ) : ℂ := ((n.factorial : ℂ))⁻¹ * iteratedDeriv n F 0
def qv (M : ℕ) (τ : ℍ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ / M)
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
theorem _root_.GlobalTheory.SiegQ.tc_mul {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) :
    _root_.GlobalTheory.SiegQ.tc (fun z => F z * G z) =
      _root_.GlobalTheory.QFam.conv (_root_.GlobalTheory.SiegQ.tc F) (_root_.GlobalTheory.SiegQ.tc G) := by
  funext n
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds 0 one_pos
  have hF' : ContDiffAt ℂ n F 0 := (hF.contDiffOn Metric.isOpen_ball).contDiffAt h0
  have hG' : ContDiffAt ℂ n G 0 := (hG.contDiffOn Metric.isOpen_ball).contDiffAt h0
  simp only [_root_.GlobalTheory.SiegQ.tc, _root_.GlobalTheory.QFam.conv,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (fun z => F z * G z) = F * G from rfl, iteratedDeriv_mul hF' hG', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℂ hi']
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
theorem _root_.GlobalTheory.SiegQ.tc_const (c : ℂ) :
    _root_.GlobalTheory.SiegQ.tc (fun _ => c) = fun n => if n = 0 then c else 0 := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [_root_.GlobalTheory.SiegQ.tc]
  · simp [_root_.GlobalTheory.SiegQ.tc, iteratedDeriv_const, hn.ne']
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
theorem _root_.GlobalTheory.SiegQ.tc_lin (w : ℂ) (e : ℕ) :
    _root_.GlobalTheory.SiegQ.tc (fun z => 1 - w * z ^ e) =
      fun n => (if n = 0 then 1 else 0) - if n = e then w else 0 := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [_root_.GlobalTheory.SiegQ.tc]
    · simp [_root_.GlobalTheory.SiegQ.tc, he.ne', (Ne.symm he.ne')]
  · have h1 : iteratedDeriv n (fun z : ℂ => 1 - w * z ^ e) 0 =
        -(w * ((e.descFactorial n : ℂ) * 0 ^ (e - n))) := by
      rw [iteratedDeriv_const_sub hn, iteratedDeriv_neg, iteratedDeriv_const_mul_field,
        iteratedDeriv_pow]
    rw [_root_.GlobalTheory.SiegQ.tc, h1, if_neg hn.ne']
    rcases lt_trichotomy n e with h | rfl | h
    · simp [h.ne, Nat.sub_ne_zero_of_lt h]
    · have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      simp [Nat.descFactorial_self]
      field_simp
    · simp [h.ne', Nat.descFactorial_eq_zero_iff_lt.mpr h]
def Good (R : Subring ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ n, tc F n ∈ R
variable {R : Subring ℂ}
theorem Good.mul {F G : ℂ → ℂ} (hF : Good R F) (hG : Good R G) : Good R fun z => F z * G z :=
  ⟨hF.1.mul hG.1, fun n => by
    rw [tc_mul hF.1 hG.1]
    exact R.sum_mem fun p _ => R.mul_mem (hF.2 _) (hG.2 _)⟩
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem _root_.GlobalTheory.SiegQ.tendsto_iteratedDeriv {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (n : ℕ)
    (h : TendstoLocallyUniformlyOn F G atTop (Metric.ball 0 1))
    (hd : ∀ N, DifferentiableOn ℂ (F N) (Metric.ball 0 1)) :
    Tendsto (fun N => iteratedDeriv n (F N) 0) atTop (𝓝 (iteratedDeriv n G 0)) := by
  induction n generalizing F G with
  | zero => simpa using h.tendsto_at (Metric.mem_ball_self one_pos)
  | succ n ih =>
    simp only [iteratedDeriv_succ']
    exact ih (h.deriv (Eventually.of_forall hd) Metric.isOpen_ball)
      (fun N => (hd N).deriv Metric.isOpen_ball)
def ep (M : ℕ) (w : ℂ) (e : ℕ) (z : ℂ) : ℂ := ∏' m : ℕ, (1 - w * z ^ (e + m * M))
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem _root_.GlobalTheory.SiegQ.norm_term_le {M : ℕ} (hM : 0 < M) {w : ℂ} (hw : ‖w‖ ≤ 1) {e : ℕ}
    (he : 0 < e) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r < 1) (m : ℕ) : ‖-(w * z ^ (e + m * M))‖ ≤ r ^ (m + 1) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hm : m + 1 ≤ e + m * M := by
    have := Nat.le_mul_of_pos_right m hM
    omega
  rw [norm_neg, norm_mul, norm_pow]
  calc ‖w‖ * ‖z‖ ^ (e + m * M) ≤ 1 * r ^ (e + m * M) := by gcongr
    _ ≤ r ^ (m + 1) := by rw [one_mul]; exact pow_le_pow_of_le_one hr0 hr.le hm
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem _root_.GlobalTheory.SiegQ.ep_locUnif {M : ℕ} (hM : 0 < M) {w : ℂ}
    (hw : ‖w‖ ≤ 1) {e : ℕ} (he : 0 < e) :
    HasProdLocallyUniformlyOn (fun (m : ℕ) (z : ℂ) => 1 - w * z ^ (e + m * M))
      (_root_.GlobalTheory.SiegQ.ep M w e) (Metric.ball 0 1) := by
  apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
  intro K hK hKc
  obtain ⟨r', hr', hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  have hr1 : max r' 0 < 1 := max_lt hr' one_pos
  have hsum : Summable (fun m : ℕ => max r' 0 ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (le_max_right _ _) hr1)
  have h := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun (m : ℕ) (z : ℂ) => -(w * z ^ (e + m * M))) hKc hsum
    (Eventually.of_forall fun m z hz => _root_.GlobalTheory.SiegQ.norm_term_le hM hw he
      ((mem_ball_zero_iff.mp (hKr hz)).le.trans (le_max_left _ _)) hr1 m)
    (fun m => by fun_prop)
  convert h using 1
  · funext m z
    ring
  · funext z
    simp [_root_.GlobalTheory.SiegQ.ep, sub_eq_add_neg]
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem good_const_foundation {c : ℂ} (hc : c ∈ R) : _root_.GlobalTheory.SiegQ.Good R (fun _ => c) := by
  refine ⟨differentiableOn_const c, fun n => ?_⟩
  rw [_root_.GlobalTheory.SiegQ.tc_const]
  dsimp only
  split_ifs
  · exact hc
  · exact R.zero_mem
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem good_mul' {F G : ℂ → ℂ} (hF : _root_.GlobalTheory.SiegQ.Good R F)
    (hG : _root_.GlobalTheory.SiegQ.Good R G) : _root_.GlobalTheory.SiegQ.Good R (fun z => F z * G z) := by
  refine ⟨hF.1.mul hG.1, fun n => ?_⟩
  rw [_root_.GlobalTheory.SiegQ.tc_mul hF.1 hG.1]
  unfold _root_.GlobalTheory.QFam.conv
  exact R.sum_mem fun p _ => R.mul_mem (hF.2 _) (hG.2 _)
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem good_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, _root_.GlobalTheory.SiegQ.Good R (f i)) :
    _root_.GlobalTheory.SiegQ.Good R (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const_foundation (R := R) R.one_mem
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact good_mul' (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem good_one_sub_mul_pow {w : ℂ} (hw : w ∈ R) (e : ℕ) :
    _root_.GlobalTheory.SiegQ.Good R (fun z => 1 - w * z ^ e) := by
  refine ⟨Differentiable.differentiableOn (by fun_prop), fun n => ?_⟩
  rw [_root_.GlobalTheory.SiegQ.tc_lin]
  dsimp only
  refine R.sub_mem ?_ ?_
  · split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · split_ifs
    · exact hw
    · exact R.zero_mem
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem conv_one_sub_monomial_of_lt (b : ℕ → ℂ) (w : ℂ) {k n : ℕ} (hk : n < k) :
    _root_.GlobalTheory.QFam.conv b (fun j => (if j = 0 then 1 else 0) - if j = k then w else 0) n =
      b n := by
  unfold _root_.GlobalTheory.QFam.conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single n]
  · simp [show (0 : ℕ) ≠ k by omega]
  · intro i hi hin
    have hi' := Finset.mem_range.mp hi
    have h1 : n - i ≠ 0 := by omega
    have h2 : n - i ≠ k := by omega
    simp [h1, h2]
  · intro h
    simp at h
open scoped UpperHalfPlane MatrixGroups Manifold Topology in
open Filter in
variable {R : Subring ℂ} in
theorem _root_.GlobalTheory.SiegQ.Good.ep {M : ℕ}
    (hM : 0 < M) {w : ℂ} (hw : ‖w‖ ≤ 1) (hR : w ∈ R) {e : ℕ} (he : 0 < e) :
    _root_.GlobalTheory.SiegQ.Good R (_root_.GlobalTheory.SiegQ.ep M w e) := by
  have hloc := (_root_.GlobalTheory.SiegQ.ep_locUnif hM hw he
    ).tendstoLocallyUniformlyOn_finsetRange
  have hpart : ∀ N, _root_.GlobalTheory.SiegQ.Good R
      (fun z => ∏ i ∈ Finset.range N, (1 - w * z ^ (e + i * M))) :=
    fun N => good_finset_prod _ fun i _ => good_one_sub_mul_pow hR _
  refine ⟨hloc.differentiableOn (Eventually.of_forall fun N => (hpart N).1) Metric.isOpen_ball,
    fun n => ?_⟩
  have hstab : ∀ N, n + 1 ≤ N →
      _root_.GlobalTheory.SiegQ.tc (fun z => ∏ i ∈ Finset.range N, (1 - w * z ^ (e + i * M))) n =
        _root_.GlobalTheory.SiegQ.tc
          (fun z => ∏ i ∈ Finset.range (n + 1), (1 - w * z ^ (e + i * M))) n := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [← ih]
      simp only [Finset.prod_range_succ]
      rw [_root_.GlobalTheory.SiegQ.tc_mul (hpart N).1 (good_one_sub_mul_pow hR _).1,
        _root_.GlobalTheory.SiegQ.tc_lin]
      have := Nat.le_mul_of_pos_right N hM
      exact conv_one_sub_monomial_of_lt _ w (by omega)
  have ht := _root_.GlobalTheory.SiegQ.tendsto_iteratedDeriv n hloc (fun N => (hpart N).1)
  have hlim : _root_.GlobalTheory.SiegQ.tc (_root_.GlobalTheory.SiegQ.ep M w e) n =
      _root_.GlobalTheory.SiegQ.tc
        (fun z => ∏ i ∈ Finset.range (n + 1), (1 - w * z ^ (e + i * M))) n := by
    unfold _root_.GlobalTheory.SiegQ.tc at hstab ⊢
    refine tendsto_nhds_unique (ht.const_mul ((n.factorial : ℂ)⁻¹))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (n + 1)] with N hN
    exact (hstab N hN).symm
  rw [hlim]
  exact (hpart _).2 n
def kk (c : ℕ) : ℤ := ((c : ℤ) - (c : ℤ) ^ 2) / 2
def expo (c M a : ℕ) : ℤ :=
  (M * ((c ^ 2 - 1) / 12) : ℕ) + a * kk c + (∑ m ∈ Finset.range (c * a / M), (c * a - (m + 1) * M) : ℕ)
def unitPart (c M a : ℕ) (v z : ℂ) : ℂ :=
  (-v) ^ kk c * ((1 - v * z ^ a) ^ (c ^ 2) * (1 - v ^ c * z ^ (c * a))⁻¹) *
    (ep M v (M + a) z ^ (c ^ 2) * ep M v⁻¹ (M - a) z ^ (c ^ 2) * (ep M (v ^ c) (M + c * a) z)⁻¹ *
      ((∏ m ∈ Finset.range (c * a / M), -v ^ c * (1 - v ^ c * z ^ (c * a - (m + 1) * M))⁻¹) *
        (ep M (v ^ c)⁻¹ ((c * a / M + 1) * M - c * a) z)⁻¹))
end GlobalTheory.SiegQ


