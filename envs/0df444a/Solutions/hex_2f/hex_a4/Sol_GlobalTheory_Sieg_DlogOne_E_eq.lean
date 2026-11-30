-- Prove2me | solution 1 for GlobalTheory.Sieg.DlogOne.E_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:48.971576+00:00
-- url     : https://prove2.me/submissions/89904c99-4269-452c-87b9-af4e1d72e2b6

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Theorems.hex_44.hex_fd.Thm_GlobalTheory_Sieg_DlogOne_LD_zpow_neg
import Theorems.hex_cf.hex_3d.Thm_GlobalTheory_Sieg_DlogOne_ee_int_mul
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_Sieg_Model_ee_add
import Theorems.hex_47.hex_57.Thm_GlobalTheory_Sieg_Model_ee_nat_mul
import Theorems.hex_bb.hex_54.Thm_GlobalTheory_Sieg_Model_ee_ne_zero
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_Sieg_Model_ne_one_of_not_int
import Theorems.hex_14.hex_50.Thm_GlobalTheory_Sieg_Model_norm_ee
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_Sieg_Model_norm_ee_lt_one
import Theorems.hex_4b.hex_0e.Thm_GlobalTheory_Sieg_Model_summable_fTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model Filter Topology
namespace GlobalTheory.Sieg.DlogOne
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma u_eq_ee_zpow_mul_ee_pt (x : Fin 2 → ℚ) (τ : ℍ) (n : ℤ) :
    _root_.GlobalTheory.Sieg.DlogOne.u x τ n =
      _root_.GlobalTheory.Sieg.ee τ ^ n * _root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt x τ) := by
  rw [← _root_.GlobalTheory.Sieg.DlogOne.ee_int_mul, ← _root_.GlobalTheory.Sieg.Model.ee_add]
  unfold _root_.GlobalTheory.Sieg.DlogOne.u _root_.GlobalTheory.Sieg.pt
  congr 1
  push_cast
  ring
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma im_shifted_lattice_point (x : Fin 2 → ℚ) (τ : ℍ) (p : ℤ) :
    (((x 0 + p : ℚ) : ℂ) * (τ : ℂ) + ((x 1 : ℚ) : ℂ)).im = ((x 0 + p : ℚ) : ℝ) * τ.im := by
  simp
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma norm_u_lt_one_of_pos {x : Fin 2 → ℚ} {τ : ℍ} {p : ℤ}
    (h : 0 < x 0 + p) : ‖_root_.GlobalTheory.Sieg.DlogOne.u x τ p‖ < 1 := by
  rw [_root_.GlobalTheory.Sieg.DlogOne.u, _root_.GlobalTheory.Sieg.Model.norm_ee, Real.exp_lt_one_iff, neg_lt_zero,
    im_shifted_lattice_point]
  have ha : (0 : ℝ) < ((x 0 + p : ℚ) : ℝ) := by exact_mod_cast h
  exact mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos ha τ.im_pos)
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma hasSum_fTerm_fiber_of_pos {x : Fin 2 → ℚ} {τ : ℍ} {p : ℤ} (h : 0 < x 0 + p) :
    HasSum (fun n : ℤ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, n))
      (_root_.GlobalTheory.Sieg.DlogOne.u x τ p / (1 - _root_.GlobalTheory.Sieg.DlogOne.u x τ p)) := by
  have hu := norm_u_lt_one_of_pos (τ := τ) h
  have hgeo : HasSum (fun n : ℕ => _root_.GlobalTheory.Sieg.DlogOne.u x τ p ^ (n + 1))
      (_root_.GlobalTheory.Sieg.DlogOne.u x τ p / (1 - _root_.GlobalTheory.Sieg.DlogOne.u x τ p)) := by
    simpa only [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hu).mul_left (_root_.GlobalTheory.Sieg.DlogOne.u x τ p)
  have hnat : HasSum (fun n : ℕ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, (n : ℤ)))
      (_root_.GlobalTheory.Sieg.DlogOne.u x τ p / (1 - _root_.GlobalTheory.Sieg.DlogOne.u x τ p)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have h0 : _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, ((0 : ℕ) : ℤ)) = 0 := by
      simp [_root_.GlobalTheory.Sieg.fTerm]
    simp only [Finset.range_one, Finset.sum_singleton, h0, sub_zero]
    refine hgeo.congr_fun fun n => ?_
    have hn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
    simp only [_root_.GlobalTheory.Sieg.fTerm]
    split_ifs with hc
    · rw [Int.sign_eq_one_of_pos hn, mul_assoc _ (_root_.GlobalTheory.Sieg.ee _),
        ← _root_.GlobalTheory.Sieg.Model.ee_add, _root_.GlobalTheory.Sieg.DlogOne.u, ← _root_.GlobalTheory.Sieg.Model.ee_nat_mul]
      simp only [Int.cast_one, one_mul, Nat.sub_self, pow_zero]
      congr 1
      push_cast
      ring
    · exfalso
      apply hc
      have : (0 : ℚ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hn
      exact mul_pos h this
  have hneg : HasSum (fun n : ℕ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, -((n : ℤ) + 1))) 0 := by
    refine hasSum_zero.congr_fun fun n => ?_
    simp only [_root_.GlobalTheory.Sieg.fTerm]
    split_ifs with hc
    · exfalso
      push_cast at hc
      nlinarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
    · rfl
  simpa only [add_zero] using
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, n)) hnat hneg
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma ee_neg' (z : ℂ) :
    _root_.GlobalTheory.Sieg.ee (-z) = (_root_.GlobalTheory.Sieg.ee z)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← _root_.GlobalTheory.Sieg.Model.ee_add, neg_add_cancel]
  simp [_root_.GlobalTheory.Sieg.ee]
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma norm_inv_u_lt_one_of_neg {x : Fin 2 → ℚ} {τ : ℍ} {p : ℤ}
    (h : x 0 + p < 0) : ‖(_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹‖ < 1 := by
  rw [_root_.GlobalTheory.Sieg.DlogOne.u, ← ee_neg', _root_.GlobalTheory.Sieg.Model.norm_ee,
    Real.exp_lt_one_iff, neg_lt_zero, Complex.neg_im, im_shifted_lattice_point]
  have ha : ((x 0 + p : ℚ) : ℝ) < 0 := by exact_mod_cast h
  nlinarith [Real.pi_pos, τ.im_pos, mul_neg_of_neg_of_pos ha τ.im_pos]
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma hasSum_fTerm_fiber_of_neg {x : Fin 2 → ℚ} {τ : ℍ} {p : ℤ} (h : x 0 + p < 0) :
    HasSum (fun n : ℤ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, n))
      (-((_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹ / (1 - (_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹))) := by
  have hw := norm_inv_u_lt_one_of_neg (τ := τ) h
  have hgeo : HasSum (fun n : ℕ => -((_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹ ^ (n + 1)))
      (-((_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹ / (1 - (_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹))) := by
    simpa only [pow_succ', div_eq_mul_inv] using
      ((hasSum_geometric_of_norm_lt_one hw).mul_left (_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹).neg
  have hnat : HasSum (fun n : ℕ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, (n : ℤ))) 0 := by
    refine hasSum_zero.congr_fun fun n => ?_
    simp only [_root_.GlobalTheory.Sieg.fTerm]
    split_ifs with hc
    · exfalso
      push_cast at hc
      nlinarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
    · rfl
  have hneg : HasSum (fun n : ℕ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, -((n : ℤ) + 1)))
      (-((_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹ / (1 - (_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹))) := by
    refine hgeo.congr_fun fun n => ?_
    have hn : -((n : ℤ) + 1) < 0 := by omega
    simp only [_root_.GlobalTheory.Sieg.fTerm]
    split_ifs with hc
    · rw [Int.sign_eq_neg_one_of_neg hn, mul_assoc _ (_root_.GlobalTheory.Sieg.ee _),
        ← _root_.GlobalTheory.Sieg.Model.ee_add, _root_.GlobalTheory.Sieg.DlogOne.u, ← ee_neg',
        ← _root_.GlobalTheory.Sieg.Model.ee_nat_mul]
      simp only [Nat.sub_self, pow_zero, mul_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      congr 2
      push_cast
      ring
    · exfalso
      apply hc
      push_cast
      nlinarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
  simpa only [zero_add] using
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, n)) hnat hneg
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma summable_lambert_term {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    Summable fun m : ℕ => q ^ (m + 1) * a / (1 - q ^ (m + 1) * a) :=
  ((_root_.GlobalTheory.Sieg.DlogOne.summable_lambert hq a).mul_left a).congr fun m => by ring
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma hasSum_lambert_gS {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    HasSum (fun m : ℕ => q ^ (m + 1) * a / (1 - q ^ (m + 1) * a)) (_root_.GlobalTheory.Sieg.DlogOne.gS q a) :=
  (summable_lambert_term hq a).hasSum
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma E_ee_pt_eq_neg_F_of_mem_Ico {x : Fin 2 → ℚ}
    (hx : ¬ (x 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ x 1 ∈ Set.range ((↑) : ℤ → ℚ)))
    (h0 : 0 ≤ x 0) (h1 : x 0 < 1) (τ : ℍ) :
    _root_.GlobalTheory.Sieg.DlogOne.E (_root_.GlobalTheory.Sieg.ee τ)
        (_root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt x τ)) =
      -(_root_.GlobalTheory.Sieg.F 1 x τ - 1 / 2 + x 0) := by
  have hq : ‖_root_.GlobalTheory.Sieg.ee τ‖ < 1 := _root_.GlobalTheory.Sieg.Model.norm_ee_lt_one τ
  have hne := _root_.GlobalTheory.Sieg.Model.ne_one_of_not_int hx τ
  set q := _root_.GlobalTheory.Sieg.ee τ with hq_def
  set t := _root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt x τ) with ht_def
  have hu : ∀ n : ℤ, _root_.GlobalTheory.Sieg.DlogOne.u x τ n = q ^ n * t :=
    fun n => u_eq_ee_zpow_mul_ee_pt x τ n
  let g : ℤ → ℂ := fun p => if 0 < x 0 + p then
      _root_.GlobalTheory.Sieg.DlogOne.u x τ p / (1 - _root_.GlobalTheory.Sieg.DlogOne.u x τ p)
    else if x 0 + p < 0 then
      -((_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹ / (1 - (_root_.GlobalTheory.Sieg.DlogOne.u x τ p)⁻¹))
    else 0
  have hfib : ∀ p : ℤ, HasSum (fun n : ℤ => _root_.GlobalTheory.Sieg.fTerm 1 x τ (p, n)) (g p) := by
    intro p
    simp only [g]
    split_ifs with hp hp'
    · exact hasSum_fTerm_fiber_of_pos hp
    · exact hasSum_fTerm_fiber_of_neg hp'
    · have hz : x 0 + p = 0 := by linarith [not_lt.mp hp, not_lt.mp hp']
      refine hasSum_zero.congr_fun fun n => ?_
      simp [_root_.GlobalTheory.Sieg.fTerm, hz]
  have hg := (_root_.GlobalTheory.Sieg.Model.summable_fTerm 1 x τ).hasSum.prod_fiberwise hfib
  have hgpos : ∀ n : ℕ, g ((n + 1 : ℕ) : ℤ) = q ^ (n + 1) * t / (1 - q ^ (n + 1) * t) := by
    intro n
    have hc : 0 < x 0 + (((n + 1 : ℕ) : ℤ) : ℚ) := by
      push_cast
      linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
    simp only [g, if_pos hc, hu, zpow_natCast]
  have hgneg : ∀ n : ℕ, g (-((n : ℤ) + 1)) = -(q ^ (n + 1) * t⁻¹ / (1 - q ^ (n + 1) * t⁻¹)) := by
    intro n
    have h2 : x 0 + ((-((n : ℤ) + 1) : ℤ) : ℚ) < 0 := by
      push_cast
      linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
    have h3 : ¬ 0 < x 0 + ((-((n : ℤ) + 1) : ℤ) : ℚ) := not_lt.mpr h2.le
    have h4 : (_root_.GlobalTheory.Sieg.DlogOne.u x τ (-((n : ℤ) + 1)))⁻¹ = q ^ (n + 1) * t⁻¹ := by
      rw [hu, mul_inv, zpow_neg, inv_inv]
      norm_cast
    simp only [g, if_neg h3, if_pos h2, h4]
  have hnat : HasSum (fun n : ℕ => g n) (g 0 + _root_.GlobalTheory.Sieg.DlogOne.gS q t) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_sub_cancel_left]
    exact (hasSum_lambert_gS hq t).congr_fun fun n => hgpos n
  have hneg : HasSum (fun n : ℕ => g (-((n : ℤ) + 1))) (-_root_.GlobalTheory.Sieg.DlogOne.gS q t⁻¹) := by
    exact (hasSum_lambert_gS hq t⁻¹).neg.congr_fun fun n => hgneg n
  have hsum : ∑' p, _root_.GlobalTheory.Sieg.fTerm 1 x τ p =
      g 0 + _root_.GlobalTheory.Sieg.DlogOne.gS q t + -_root_.GlobalTheory.Sieg.DlogOne.gS q t⁻¹ :=
    hg.unique (HasSum.of_nat_of_neg_add_one (f := g) hnat hneg)
  have hg0 : g 0 = if x 0 = 0 then 0 else t / (1 - t) := by
    rcases h0.eq_or_lt with h | h
    · simp [g, ← h]
    · simp [g, h, h.ne', hu]
  have hfr : Int.fract (x 0) = x 0 := Int.fract_eq_self.mpr ⟨h0, h1⟩
  rw [_root_.GlobalTheory.Sieg.F, hsum, hg0]
  simp only [_root_.GlobalTheory.Sieg.DlogOne.E, _root_.GlobalTheory.Sieg.f0, ↓reduceIte, hfr]
  rcases h0.eq_or_lt with h | h
  · have hx0 : x 0 = 0 := h.symm
    have hte : t = _root_.GlobalTheory.Sieg.ee (x 1) := by
      rw [ht_def, _root_.GlobalTheory.Sieg.pt, hx0]
      simp
    have h1t : 1 - t ≠ 0 := by simpa using (hne 0).1
    rw [if_pos hx0, if_pos hx0, ← hte, hx0]
    field_simp
    ring
  · rw [if_neg h.ne', if_neg h.ne']
    ring
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma E_mul_left_eq_sub_one {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {t : ℂ}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    _root_.GlobalTheory.Sieg.DlogOne.E q (q * t) = _root_.GlobalTheory.Sieg.DlogOne.E q t - 1 := by
  have h1 : _root_.GlobalTheory.Sieg.DlogOne.gS q t = q * t / (1 - q * t) + _root_.GlobalTheory.Sieg.DlogOne.gS q (q * t) := by
    unfold _root_.GlobalTheory.Sieg.DlogOne.gS
    rw [(summable_lambert_term hq t).tsum_eq_zero_add]
    congr 1
    · simp
    · exact tsum_congr fun m => by ring
  have hterm : ∀ m : ℕ, q ^ (m + 1) * (q * t)⁻¹ = q ^ m * t⁻¹ := fun m => by
    rw [pow_succ, mul_inv]
    field_simp
  have hsum : Summable fun m : ℕ => q ^ m * t⁻¹ / (1 - q ^ m * t⁻¹) :=
    (summable_nat_add_iff 1).mp (summable_lambert_term hq t⁻¹)
  have h2 : _root_.GlobalTheory.Sieg.DlogOne.gS q (q * t)⁻¹ = t⁻¹ / (1 - t⁻¹) + _root_.GlobalTheory.Sieg.DlogOne.gS q t⁻¹ := by
    unfold _root_.GlobalTheory.Sieg.DlogOne.gS
    simp_rw [hterm]
    rw [hsum.tsum_eq_zero_add]
    simp only [pow_zero, one_mul]
  have key : t⁻¹ / (1 - t⁻¹) = -(t / (1 - t)) - 1 := by
    have h3 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have h4 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    field_simp
    ring
  simp only [_root_.GlobalTheory.Sieg.DlogOne.E]
  rw [h1, h2, key]
  ring
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
private lemma E_zpow_mul_eq_sub {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {t : ℂ}
    (ht0 : t ≠ 0) (ht : ∀ k : ℤ, q ^ k * t ≠ 1) (k : ℤ) :
    _root_.GlobalTheory.Sieg.DlogOne.E q (q ^ k * t) = _root_.GlobalTheory.Sieg.DlogOne.E q t - k := by
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro n ih
    rw [zpow_add_one₀ hq0, mul_comm (q ^ (n : ℤ)) q, mul_assoc,
      E_mul_left_eq_sub_one hq hq0 (mul_ne_zero (zpow_ne_zero _ hq0) ht0) (ht n), ih]
    push_cast
    ring
  · intro n ih
    have h := E_mul_left_eq_sub_one hq hq0
      (mul_ne_zero (zpow_ne_zero (-(n : ℤ) - 1) hq0) ht0) (ht (-(n : ℤ) - 1))
    rw [← mul_assoc, ← zpow_one_add₀ hq0, show 1 + (-(n : ℤ) - 1) = -n by ring, ih] at h
    push_cast at h ⊢
    linear_combination -h
end GlobalTheory.Sieg.DlogOne
namespace GlobalTheory.Sieg
open DlogOne
end GlobalTheory.Sieg
end
end

set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model Filter Topology
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.DlogOne
open scoped UpperHalfPlane MatrixGroups Manifold
open Filter Topology
namespace GlobalTheory.Sieg.DlogOne
namespace _root_.GlobalTheory.Sieg.DlogOne
theorem _root_.solution {x : Fin 2 → ℚ}
    (hx : ¬ (x 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ x 1 ∈ Set.range ((↑) : ℤ → ℚ))) (τ : ℍ) :
    _root_.GlobalTheory.Sieg.DlogOne.E (_root_.GlobalTheory.Sieg.ee τ) (_root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt x τ)) =
      -(_root_.GlobalTheory.Sieg.F 1 x τ - 1 / 2 + x 0) := by
  let y : Fin 2 → ℚ := ![Int.fract (x 0), x 1]
  have hy0 : y 0 = Int.fract (x 0) := rfl
  have hy1 : y 1 = x 1 := rfl
  have hy : ¬ (y 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ y 1 ∈ Set.range ((↑) : ℤ → ℚ)) := by
    rintro ⟨⟨m, hm⟩, h1⟩
    rw [hy1] at h1
    refine hx ⟨⟨m + ⌊x 0⌋, ?_⟩, h1⟩
    rw [hy0] at hm
    push_cast
    rw [hm, Int.fract_add_floor]
  have hq0 := _root_.GlobalTheory.Sieg.Model.ee_ne_zero (τ : ℂ)
  have hq := _root_.GlobalTheory.Sieg.Model.norm_ee_lt_one τ
  have hne := _root_.GlobalTheory.Sieg.Model.ne_one_of_not_int hy τ
  have ht0 := _root_.GlobalTheory.Sieg.Model.ee_ne_zero (_root_.GlobalTheory.Sieg.pt y τ)
  have hpt : _root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt x τ) =
      _root_.GlobalTheory.Sieg.ee τ ^ ⌊x 0⌋ * _root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt y τ) := by
    rw [← _root_.GlobalTheory.Sieg.DlogOne.ee_int_mul, ← _root_.GlobalTheory.Sieg.Model.ee_add]
    congr 1
    simp only [_root_.GlobalTheory.Sieg.pt, hy0, hy1, Int.fract]
    push_cast
    ring
  have hzt : ∀ j : ℤ, _root_.GlobalTheory.Sieg.ee τ ^ j *
      _root_.GlobalTheory.Sieg.ee (_root_.GlobalTheory.Sieg.pt y τ) ≠ 1 := by
    intro j hj
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · rw [zpow_natCast] at hj
      exact (hne m).1 (by rw [hj, sub_self])
    · rw [zpow_neg, zpow_natCast, inv_mul_eq_one₀ (pow_ne_zero _ hq0)] at hj
      exact (hne m).2 (by rw [← hj, mul_inv_cancel₀ (pow_ne_zero _ hq0), sub_self])
  have hF : _root_.GlobalTheory.Sieg.F 1 x τ = _root_.GlobalTheory.Sieg.F 1 y τ := by
    simp only [_root_.GlobalTheory.Sieg.F]
    congr 1
    · simp only [_root_.GlobalTheory.Sieg.f0, hy0, hy1, Int.fract_fract]
    · refine (tsum_congr fun p => ?_).trans
        (Equiv.tsum_eq (Equiv.prodCongr (Equiv.addRight ⌊x 0⌋) (Equiv.refl ℤ))
          (_root_.GlobalTheory.Sieg.fTerm 1 y τ))
      have key : x 0 + (p.1 : ℚ) = y 0 + ((p.1 + ⌊x 0⌋ : ℤ) : ℚ) := by
        rw [hy0, Int.fract]
        push_cast
        ring
      simp only [_root_.GlobalTheory.Sieg.fTerm, Equiv.prodCongr_apply, Equiv.coe_addRight,
        Equiv.coe_refl, Prod.map_apply, id_eq, hy1]
      rw [key]
      rfl
  have hbase := E_ee_pt_eq_neg_F_of_mem_Ico hy (Int.fract_nonneg _)
    (Int.fract_lt_one _) τ
  rw [hpt, E_zpow_mul_eq_sub hq hq0 ht0 hzt, hbase, hF, hy0]
  have hx0 : ((x 0 : ℚ) : ℂ) = ((Int.fract (x 0) : ℚ) : ℂ) + ((⌊x 0⌋ : ℤ) : ℂ) := by
    exact_mod_cast (Int.fract_add_floor (x 0)).symm
  rw [hx0]
  ring
end _root_.GlobalTheory.Sieg.DlogOne
end GlobalTheory.Sieg.DlogOne
