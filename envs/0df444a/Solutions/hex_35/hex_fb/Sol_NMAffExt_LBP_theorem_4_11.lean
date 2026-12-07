-- Prove2me | solution 1 for NMAffExt.LBP.theorem_4_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:13:49.001098+00:00
-- url     : https://prove2.me/submissions/cdaf3118-d4e3-4624-8301-05f0bb36aa05
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_90.hex_ef.Def_NMAffExt_LBP_Basic
import Definitions.hex_50.hex_ae.Def_NMAffExt_LBP_NonMalleable
import Definitions.hex_b9.hex_f9.Def_NMAffExt_LBP_SectionDecorrelation
import Definitions.hex_cf.hex_73.Def_NMAffExt_LBP_Program
import Theorems.hex_2d.hex_b5.Thm_NMAffExt_LBP_theorem_4_8

set_option autoImplicit false

namespace NM44Lib
open NMAffExt.LBP

variable {α β : Type} [Fintype α] [Fintype β]

lemma bind_toReal (P : PMF α) (K : α → PMF β) (b : β) :
    ((P.bind K) b).toReal = ∑ a, (P a).toReal * (K a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
    ENNReal.mul_ne_top (P.apply_ne_top a) ((K a).apply_ne_top b))]
  simp [ENNReal.toReal_mul]

lemma map_toReal [DecidableEq β] (P : PMF α) (f : α → β) (b : β) :
    ((P.map f) b).toReal = ∑ a, (P a).toReal * (if f a = b then 1 else 0) := by
  rw [← PMF.bind_pure_comp, bind_toReal]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  simp only [Function.comp_apply, PMF.pure_apply]
  by_cases h : f a = b
  · rw [if_pos h.symm, if_pos h]; simp
  · rw [if_neg (fun h' => h h'.symm), if_neg h]; simp

lemma exp_map [DecidableEq β] (P : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b, ((P.map f) b).toReal * g b = ∑ a, (P a).toReal * g (f a) := by
  simp only [map_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb h.symm)]; simp
  · simp

lemma tv_test (μ ν : PMF β) (g : β → ℝ) (hg : ∀ b, |g b| ≤ 1) :
    |∑ b, (μ b).toReal * g b - ∑ b, (ν b).toReal * g b| ≤ 2 * SSNonExt.TV μ ν := by
  unfold SSNonExt.TV IsingLTL.BeliefProp.tvDist
  rw [← Finset.sum_sub_distrib]
  calc |∑ b, ((μ b).toReal * g b - (ν b).toReal * g b)|
      ≤ ∑ b, |(μ b).toReal * g b - (ν b).toReal * g b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, |(μ b).toReal - (ν b).toReal| := by
        apply Finset.sum_le_sum; intro b _
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg b)
    _ = 2 * ((∑ b, |(μ b).toReal - (ν b).toReal|) / 2) := by ring

lemma sgn_add_one (z : ZMod 2) : sgn (z + 1) = - sgn z := by
  fin_cases z
  · show sgn (0 + 1) = - sgn 0
    simp [sgn]
  · show sgn (1 + 1) = - sgn 1
    rw [show (1 : ZMod 2) + 1 = 0 from rfl]; simp [sgn]

lemma abs_sgn (z : ZMod 2) : |sgn z| = 1 := by
  unfold sgn; split_ifs <;> simp

lemma sum_sgn_zero {m : ℕ} (u : Fin m → ZMod 2) (hu : u ≠ 0) (c : ZMod 2) :
    ∑ y : Fin m → ZMod 2, sgn (ip u y + c) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have hi1 : u i = 1 := by
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this _ hi
  let e : Fin m → ZMod 2 := Pi.single i 1
  have hip : ∀ y, ip u (y + e) = ip u y + 1 := by
    intro y
    simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib, e]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [hi1]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have hS : ∑ y : Fin m → ZMod 2, sgn (ip u y + c)
      = - ∑ y : Fin m → ZMod 2, sgn (ip u y + c) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addRight e) _ _ ?_
    intro y
    simp only [Equiv.coe_addRight, hip]
    rw [add_right_comm, sgn_add_one, neg_neg]
  linarith

lemma two_eq_zero {n : ℕ} (d : Fin n → ZMod 2) : d + d = 0 := by
  funext i
  have : ∀ z : ZMod 2, z + z = 0 := by decide
  exact this _

end NM44Lib

open NMAffExt.LBP NM44Lib in
theorem NM44Lib.l44 (n m k : ℕ) (ε : ℝ) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hk : 1 ≤ k) (hkn : k < n) (hF : IsNMAffExtInv k ε F)
    (u : Fin m → ZMod 2) (hu : u ≠ 0) :
    HasSectionDecorrelation k (2 * ε) (parity F u) := by
  classical
  intro Q _hQ σ τ hσ hτ hQσ hQτ hdisj
  obtain ⟨Lσ, bσ, hσe⟩ := hσ
  obtain ⟨Lτ, bτ, hτe⟩ := hτ
  set T : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => x + (τ (Q x) - σ (Q x)) with hTdef
  have hTaff : QuadExt.Main.IsAffineMap T :=
    ⟨LinearMap.id + (Lτ - Lσ) ∘ₗ Q, bτ - bσ, fun x => by
      simp only [hTdef, hσe, hτe, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.sub_apply]
      abel⟩
  have hQT : ∀ x, Q (T x) = Q x := by
    intro x; simp only [hTdef, map_add, map_sub, hQσ, hQτ]; abel
  have hTT : ∀ x, T (T x) = x := by
    intro x
    show T x + (τ (Q (T x)) - σ (Q (T x))) = x
    rw [hQT]; simp only [hTdef]; rw [add_assoc, two_eq_zero, add_zero]
  have hTfix : ∀ x, T x ≠ x := by
    intro x h
    have h1 : τ (Q x) - σ (Q x) = 0 := by
      have := congrArg (fun y => y - x) h; simpa [hTdef] using this
    have h2 : τ (Q x) = σ (Q x) := sub_eq_zero.1 h1
    exact Set.disjoint_left.1 hdisj ⟨Q x, rfl⟩ ⟨Q x, h2⟩
  have hTσ : ∀ a, T (σ a) = τ a := by
    intro a; simp only [hTdef, hQσ]; abel
  have hσinj : Function.Injective σ := fun a b h => by
    have := congrArg Q h; rwa [hQσ, hQσ] at this
  -- the source X = σ(U_k)
  set P : PMF (Fin n → ZMod 2) := QuadExt.Main.source σ with hPdef
  have hPaff : QuadExt.Main.IsAffineSource P := ⟨k, σ, ⟨Lσ, bσ, hσe⟩, rfl⟩
  have hunif : ∀ a, ((QuadExt.Main.unif (Fin k)) a).toReal = ((2 : ℝ) ^ k)⁻¹ := by
    intro a
    simp [QuadExt.Main.unif, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hPle : ∀ x, (P x).toReal ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro x
    rw [hPdef, QuadExt.Main.source, map_toReal]
    simp only [hunif, ← Finset.mul_sum]
    have hc : ∑ a : Fin k → ZMod 2, (if σ a = x then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      have : (Finset.univ.filter fun a : Fin k → ZMod 2 => σ a = x).card ≤ 1 :=
        Finset.card_le_one.2 (fun a ha b hb => by
          simp only [Finset.mem_filter] at ha hb; exact hσinj (ha.2.trans hb.2.symm))
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
    nlinarith
  have hPpos : 0 < (P (σ 0)).toReal := by
    rw [hPdef, QuadExt.Main.source, map_toReal]
    simp only [hunif]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun a : Fin k → ZMod 2 =>
      ((2 : ℝ) ^ k)⁻¹ * (if σ a = σ 0 then 1 else 0)) (fun a _ => by positivity)
      (Finset.mem_univ 0))
    simp
  have hPent : (k : ℝ) ≤ SSNonExt.minEntropy P := by
    unfold SSNonExt.minEntropy
    set M := Finset.univ.sup' Finset.univ_nonempty fun x => (P x).toReal with hM
    have hMle : M ≤ ((2 : ℝ) ^ k)⁻¹ := Finset.sup'_le _ _ (fun x _ => hPle x)
    have hMpos : 0 < M := lt_of_lt_of_le hPpos (Finset.le_sup' (fun x => (P x).toReal)
      (Finset.mem_univ (σ 0)))
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hMpos hMle
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hnm := hF P hPaff hPent T hTaff hTfix hTT
  -- the test function
  let g : (Fin m → ZMod 2) × (Fin m → ZMod 2) → ℝ := fun yz => sgn (ip u yz.1 + ip u yz.2)
  have hg : ∀ yz, |g yz| ≤ 1 := fun yz => (abs_sgn _).le
  have key := tv_test (P.map fun x => (F x, F (T x)))
    (prodLaw (QuadExt.Main.unif (Fin m)) (P.map fun x => F (T x))) g hg
  have hreal : ∑ yz, ((P.map fun x => (F x, F (T x))) yz).toReal * g yz
      = avg (fun a : Fin k → ZMod 2 => sgn (parity F u (σ a) + parity F u (τ a))) := by
    rw [exp_map, hPdef, QuadExt.Main.source, exp_map]
    simp only [hunif, hTσ, avg, ← Finset.mul_sum, g, parity]
    simp [ZMod.card]
    ring
  have hideal : ∑ yz, ((prodLaw (QuadExt.Main.unif (Fin m)) (P.map fun x => F (T x))) yz).toReal
      * g yz = 0 := by
    unfold prodLaw
    simp only [bind_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y : Fin m → ZMod 2, ∑ yz : (Fin m → ZMod 2) × (Fin m → ZMod 2),
        ((QuadExt.Main.unif (Fin m)) y).toReal *
          (((P.map fun x => F (T x)).map fun b => (y, b)) yz).toReal * g yz
        = ((QuadExt.Main.unif (Fin m)) y).toReal *
          ∑ z, ((P.map fun x => F (T x)) z).toReal * sgn (ip u y + ip u z) := by
      intro y
      simp only [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [exp_map]
    rw [Finset.sum_congr rfl (fun y _ => this y)]
    have hu' : ∀ y, ((QuadExt.Main.unif (Fin m)) y).toReal = ((2 : ℝ) ^ m)⁻¹ := by
      intro y; simp [QuadExt.Main.unif, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    simp only [hu', ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h0 : ∀ y : Fin m → ZMod 2, ∑ x : Fin m → ZMod 2, sgn (ip u x + ip u y) = 0 :=
      fun y => sum_sgn_zero u hu _
    simp [h0]
  rw [hreal, hideal, sub_zero] at key
  unfold nmError at hnm
  linarith

open NMAffExt.LBP in
theorem solution (n m k : ℕ) (ε : ℝ) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hk : 1 ≤ k) (hkn : k < n) (hF : IsNMAffExtInv k ε F)
    (u : Fin m → ZMod 2) (hu : u ≠ 0) (s : ℕ) (P : Program n s) (hP : P.IsWeaklyReadOnce) :
    corr (parity F u) P.eval ≤ Real.sqrt (2 * s * (2 * ε + (2 : ℝ) ^ (-((n : ℤ) - k)))) :=
  theorem_4_8 n k (2 * ε) (parity F u) hk hkn (NM44Lib.l44 n m k ε F hk hkn hF u hu) s P hP
