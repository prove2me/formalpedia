-- Prove2me | solution 2 for PlugInRisk.vdvw_2_7_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:35:46.951644+00:00
-- url     : https://prove2.me/submissions/884debc1-b230-4fad-8fb1-38422425b67e

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace PlugInRisk

/-- **Entropy of bounded 1-Lipschitz functions on [−1, 1]** ([50] = van der Vaart and Wellner,
Theorem 2.7.1, as used in Bartl & Tangpi, arXiv:2003.10479v2, proof of Lemma 4.7, step (c),
p.23): "R(L) consists of 1-Lipschitz functions which are bounded by 1 and [50, Theorem 2.7.1]
implies that there exists a set R′_ε with cardinality at most exp(C/((ε/a_ε)∧1)) such that, for
every ϕ ∈ R(L) there is ϕ′ ∈ R′_ε with sup_{t∈[−1,1]} |ϕ(t) − ϕ′(t)| ≤ ε/(6C₀a_ε)."

There is an absolute constant `C > 0` such that for every scale `δ > 0` a finite family of at
most `exp(C/(δ ∧ 1))` functions `δ`-approximates, in the supremum norm on `[−1, 1]`, every
1-Lipschitz function on `[−1, 1]` bounded by 1.

**Formalization Note** Functions on `[−1, 1]` are functions `ℝ → ℝ` whose Lipschitz and bound
conditions and approximation are required on `Set.Icc (-1) 1` only. The paper's scale
`δ = ε/(6C₀a_ε)` gives `(ε/a_ε) ∧ 1 = (6C₀δ) ∧ 1`, so its bound `exp(C/((ε/a_ε) ∧ 1))` is
`exp(C′/(δ ∧ 1))` with a renamed constant. The approximating functions need not be Lipschitz
(an external cover, as in the quote). -/
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ T : Finset (ℝ → ℝ), (T.card : ℝ) ≤ Real.exp (C / min δ 1) ∧
        ∀ φ : ℝ → ℝ, LipschitzOnWith 1 φ (Set.Icc (-1) 1) →
          (∀ t ∈ Set.Icc (-1 : ℝ) 1, |φ t| ≤ 1) →
          ∃ φ' ∈ T, ∀ t ∈ Set.Icc (-1 : ℝ) 1, |φ t - φ' t| ≤ δ  := by
  classical
  refine ⟨100, by norm_num, fun δ hδ => ?_⟩
  set d := min δ 1 with hd
  have d0 : 0 < d := lt_min hδ one_pos
  have d1 : d ≤ 1 := min_le_right _ _
  set N : ℕ := ⌈8 / d⌉₊ with hN
  set M : ℕ := ⌈4 / d⌉₊ with hM
  set h : ℝ := 2 / N with hh
  set e : ℝ := d / 4 with he
  have N0 : 0 < N := Nat.ceil_pos.2 (div_pos (by norm_num) d0)
  have NR : (0:ℝ) < N := by exact_mod_cast N0
  have h0 : 0 < h := div_pos two_pos NR
  have he' : h ≤ e := by
    have c : 8 / d ≤ N := Nat.le_ceil _
    rw [hh, div_le_iff₀ NR, he]
    rw [div_le_iff₀ d0] at c
    linarith
  have e0 : 0 < e := div_pos d0 (by norm_num)
  set pt : ℕ → ℝ := fun i => -1 + i * h with hpt
  set cell : ℝ → ℕ := fun t => min ⌊(t+1)/h⌋₊ N with hcell
  -- decode a start value and a sequence of steps in {-1,0,1}
  set val : (Fin (2*M+1) × (Fin N → Fin 3)) → ℕ → ℤ := fun c i =>
    ((c.1 : ℕ) : ℤ) - M + ∑ j ∈ Finset.range i, (if hj : j < N then (((c.2 ⟨j, hj⟩ : ℕ) : ℤ) - 1) else 0) with hval
  set dec : (Fin (2*M+1) × (Fin N → Fin 3)) → ℝ → ℝ := fun c t => (val c (cell t) : ℝ) * e with hdec
  refine ⟨Finset.univ.image dec, ?_, fun φ hφ hb => ?_⟩
  · have c1 : (Finset.univ.image dec).card ≤ (2*M+1) * 3^N := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have c2 : (((2*M+1) * 3^N : ℕ) : ℝ) ≤ Real.exp (2*M + 2*N) := by
      push_cast
      rw [Real.exp_add]
      refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le
      · exact Real.add_one_le_exp _
      · have t : (3:ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2:ℝ); linarith
        have : Real.exp (2 * N) = (Real.exp 2)^N := by
          rw [← Real.exp_nat_mul, mul_comm]
        rw [this]
        exact pow_le_pow_left₀ (by norm_num) t N
    refine (le_trans (by exact_mod_cast c1) c2).trans (Real.exp_le_exp.2 ?_)
    have a : (N:ℝ) < 8/d + 1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) d0.le)
    have b : (M:ℝ) < 4/d + 1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) d0.le)
    have od : 1 ≤ 1/d := by rw [le_div_iff₀ d0]; linarith
    have e1 : 8/d = 8 * (1/d) := by ring
    have e2 : 4/d = 4 * (1/d) := by ring
    have e3 : 100/d = 100 * (1/d) := by ring
    rw [e3]; rw [e1] at a; rw [e2] at b
    linarith
  · have ptmem : ∀ i, i ≤ N → pt i ∈ Set.Icc (-1:ℝ) 1 := by
      intro i hi
      have : (i:ℝ) * h ≤ 2 := by
        have : (i:ℝ) ≤ N := by exact_mod_cast hi
        refine (mul_le_mul_of_nonneg_right this h0.le).trans (le_of_eq ?_)
        rw [hh]; field_simp
      have : 0 ≤ (i:ℝ) * h := mul_nonneg (Nat.cast_nonneg _) h0.le
      constructor <;> simp only [hpt] <;> linarith
    have lip : ∀ s ∈ Set.Icc (-1:ℝ) 1, ∀ t ∈ Set.Icc (-1:ℝ) 1, |φ s - φ t| ≤ |s - t| := by
      intro s hs t ht
      have := hφ.dist_le_mul s hs t ht
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
    set k : ℕ → ℤ := fun i => ⌊φ (pt i) / e⌋ with hk
    have kstep : ∀ j, j < N → -1 ≤ k (j+1) - k j ∧ k (j+1) - k j ≤ 1 := by
      intro j hj
      have l := lip (pt (j+1)) (ptmem _ hj) (pt j) (ptmem _ hj.le)
      have dp : pt (j+1) - pt j = h := by simp only [hpt]; push_cast; ring
      rw [dp, abs_of_pos h0] at l
      have l' : |φ (pt (j+1)) / e - φ (pt j) / e| ≤ 1 := by
        rw [← sub_div, abs_div, abs_of_pos e0, div_le_one e0]
        exact l.trans he'
      rw [abs_le] at l'
      constructor
      · have : k j - 1 ≤ k (j+1) := by
          rw [hk]; dsimp only
          rw [← Int.floor_sub_one]
          exact Int.floor_le_floor (by linarith [l'.1])
        omega
      · have : k (j+1) ≤ k j + 1 := by
          rw [hk]; dsimp only
          rw [← Int.floor_add_one]
          exact Int.floor_le_floor (by linarith [l'.2])
        omega
    have k0 : -(M:ℤ) ≤ k 0 ∧ k 0 ≤ M := by
      have b0 := abs_le.1 (hb (pt 0) (ptmem 0 (Nat.zero_le _)))
      have Mc : 4/d ≤ M := Nat.le_ceil _
      have oe : 1/e = 4/d := by rw [he]; field_simp
      have ub : φ (pt 0) / e ≤ M := by
        refine (div_le_div_of_nonneg_right b0.2 e0.le).trans ?_
        rw [oe]; exact Mc
      have lb : -(M:ℝ) ≤ φ (pt 0) / e := by
        have : -1/e ≤ φ (pt 0) / e := div_le_div_of_nonneg_right b0.1 e0.le
        rw [neg_div, oe] at this
        linarith
      constructor
      · rw [hk]; dsimp only
        exact Int.le_floor.2 (by push_cast; exact lb)
      · rw [hk]; dsimp only
        have := (Int.floor_le (φ (pt 0) / e)).trans ub
        exact_mod_cast this
    set c : Fin (2*M+1) × (Fin N → Fin 3) :=
      (⟨(k 0 + M).toNat, by omega⟩, fun j => ⟨(k (j.1+1) - k j.1 + 1).toNat, by have := kstep j.1 j.2; omega⟩) with hc
    have vk : ∀ i, i ≤ N → val c i = k i := by
      intro i
      induction i with
      | zero =>
        intro _
        have : (((c.1 : ℕ)) : ℤ) = k 0 + M := by
          show (((k 0 + M).toNat : ℕ) : ℤ) = _
          exact Int.toNat_of_nonneg (by omega)
        simp only [hval, Finset.range_zero, Finset.sum_empty, add_zero]
        omega
      | succ i ih =>
        intro hi
        have hi' : i < N := hi
        have prev := ih hi'.le
        have stepv : ((c.2 ⟨i, hi'⟩ : ℕ) : ℤ) = k (i+1) - k i + 1 := by
          show (((k (i+1) - k i + 1).toNat : ℕ) : ℤ) = _
          exact Int.toNat_of_nonneg (by have := kstep i hi'; omega)
        simp only [hval] at prev ⊢
        rw [Finset.sum_range_succ, dif_pos hi', stepv]
        omega
    refine ⟨dec c, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun t ht => ?_⟩
    set i := cell t with hi
    have iN : i ≤ N := min_le_right _ _
    have q0 : 0 ≤ (t+1)/h := div_nonneg (by linarith [ht.1]) h0.le
    have qN : (t+1)/h ≤ N := by
      rw [div_le_iff₀ h0]
      have : (N:ℝ) * h = 2 := by rw [hh]; field_simp
      linarith [ht.2]
    have ifl : i = ⌊(t+1)/h⌋₊ := by
      rw [hi]
      refine min_eq_left ?_
      have := Nat.floor_le_floor qN
      rwa [Nat.floor_natCast] at this
    have lo : (i:ℝ) ≤ (t+1)/h := by rw [ifl]; exact Nat.floor_le q0
    have up : (t+1)/h < i + 1 := by rw [ifl]; exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ h0] at lo
    rw [div_lt_iff₀ h0] at up
    have close : |t - pt i| ≤ h := by
      rw [abs_le]; simp only [hpt]; constructor <;> linarith
    have a := (lip t ht (pt i) (ptmem i iN)).trans (close.trans he')
    have b : |φ (pt i) - (k i : ℝ) * e| ≤ e := by
      have f1 := Int.floor_le (φ (pt i) / e)
      have f2 := Int.lt_floor_add_one (φ (pt i) / e)
      rw [le_div_iff₀ e0] at f1
      rw [div_lt_iff₀ e0] at f2
      rw [abs_le]
      simp only [hk]
      constructor <;> linarith
    have dv : dec c t = (k i : ℝ) * e := by
      show (val c (cell t) : ℝ) * e = _
      rw [← hi, vk i iN]
    rw [dv]
    have tri := abs_sub_le (φ t) (φ (pt i)) ((k i : ℝ) * e)
    have dd : d ≤ δ := min_le_left _ _
    have : e + e ≤ δ := by rw [he]; linarith
    linarith


end PlugInRisk

