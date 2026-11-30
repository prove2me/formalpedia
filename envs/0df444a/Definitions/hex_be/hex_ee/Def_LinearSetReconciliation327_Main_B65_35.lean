-- Prove2me | Definitions.hex_be.hex_ee.Def_LinearSetReconciliation327_Main_B65_35
-- name    : LinearSetReconciliation327_Main_B65_35
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T08:37:36.556046+00:00
-- url     : https://prove2.me/theorems/beee2c00-ecc3-5a7d-bb64-54681f9fdeb8
-- title:
--   Theorem 6.5 supporting machine proof B65_35
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_ca.hex_13.Def_LinearSetReconciliation327_Main_B65_35Part1
set_option autoImplicit false

section S_Upstream636520261123
set_option autoImplicit false

open scoped ENNReal
open Finset

noncomputable section

namespace LinearSetReconciliation327.Main.Upstream6365

set_option maxHeartbeats 4000000

/-! ### §2.2 The concentration estimate `2^{-λ_*}` -/

/-- With `Δ = η(d+1)` and the row-column regime, `exp(-(2Δ²/(5d))) ≤ 2^{-λ_*}`: this is the last
step of the paper's "capacities are sufficient" argument. -/
lemma exp_bound_lamStar (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) {Δ : ℝ} (hΔ : Δ = P.eta * ((P.d : ℝ) + 1)) :
    Real.exp (-(2 * Δ ^ 2 / (5 * (P.d : ℝ)))) ≤ ((2 : ℝ) ^ P.lamStar)⁻¹ := by
  rw [two_pow_inv_eq_exp]
  apply Real.exp_le_exp.mpr
  have hd2 : (2 : ℝ) ≤ (P.d : ℝ) := by exact_mod_cast hargs.1
  have hd0 : (0 : ℝ) < (P.d : ℝ) := by linarith
  have hC10 : (10 : ℝ) ≤ (P.C' : ℝ) := by exact_mod_cast hC
  have hL2 : (2 : ℝ) ≤ P.lgn := two_le_lgn P hA hC hargs hreg
  have hη0 : 0 < P.eta := eta_pos P hA hC hargs hreg
  have hη2 : (0 : ℝ) ≤ P.eta ^ 2 := by positivity
  have hlam1 : (1 : ℝ) ≤ (P.lamStar : ℝ) := one_le_lamStar P hA hC hargs hreg
  have hregk := regime_key P hA hC hargs hreg
  have hC3 : (1000 : ℝ) ≤ (P.C' : ℝ) ^ 3 := by
    have h : (10 : ℝ) ^ 3 ≤ (P.C' : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hC10 3
    norm_num at h
    linarith
  have hL6 : (64 : ℝ) ≤ P.lgn ^ 6 := by
    have h : (2 : ℝ) ^ 6 ≤ P.lgn ^ 6 := pow_le_pow_left₀ (by norm_num) hL2 6
    norm_num at h
    linarith
  have hCL : (64000 : ℝ) ≤ (P.C' : ℝ) ^ 3 * P.lgn ^ 6 := by nlinarith [hC3, hL6]
  have hstep1 : (64000 : ℝ) * (P.lamStar : ℝ) ≤
      (P.C' : ℝ) ^ 3 * (P.lamStar : ℝ) * P.lgn ^ 6 := by nlinarith [hCL, hlam1]
  have hstep2 : (64000 : ℝ) * (P.lamStar : ℝ) < (P.d : ℝ) * P.eta ^ 2 :=
    lt_of_le_of_lt hstep1 hregk
  have hbig : (64000 : ℝ) * (P.d : ℝ) * (P.lamStar : ℝ) < (P.d : ℝ) ^ 2 * P.eta ^ 2 := by
    nlinarith [hstep2, hd0]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h5 : 5 * ((P.d : ℝ) * (P.lamStar : ℝ) * Real.log 2) ≤
      5 * ((P.d : ℝ) * (P.lamStar : ℝ)) := by
    have h1 : (P.d : ℝ) * (P.lamStar : ℝ) * Real.log 2 ≤ (P.d : ℝ) * (P.lamStar : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith
  have h6 : 5 * ((P.d : ℝ) * (P.lamStar : ℝ)) ≤ 2 * ((P.d : ℝ) ^ 2 * P.eta ^ 2) := by
    nlinarith [hbig]
  have hsq : (P.d : ℝ) ^ 2 ≤ ((P.d : ℝ) + 1) ^ 2 := by nlinarith
  have h7 : 2 * ((P.d : ℝ) ^ 2 * P.eta ^ 2) ≤ 2 * (P.eta * ((P.d : ℝ) + 1)) ^ 2 := by
    nlinarith [hsq, hη2, hd0]
  have hpos : (0 : ℝ) < 5 * (P.d : ℝ) := by positivity
  have hkey : (P.lamStar : ℝ) * Real.log 2 ≤
      2 * (P.eta * ((P.d : ℝ) + 1)) ^ 2 / (5 * (P.d : ℝ)) := by
    rw [le_div_iff₀ hpos]
    nlinarith [h5, h6, h7]
  rw [hΔ]
  linarith [hkey]

/-! ### §2.3 The two capacity-failure tails -/

/-- **Lemma 6.3, part 1 (X).** The event `U_{a,k} > X_{a,k}` has probability at most `2^{-λ_*}`:
Lemma 6.1 gives `E U_{a,k} ≤ q_a`, the capacity `X_{a,k} = min{d, ⌈q_a + η(d+1)⌉}` adds the margin
`η(d+1)`, and Lemma 4.8 concentrates `U` with `Δ = η(d+1)`. -/
lemma tail_X (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (x : Finset ℕ) (hx : x ⊆ range P.n) (hxd : x.card ≤ P.d) (s : Fin P.ell) :
    prU (fun lr : (P.scheme b ι).LocalSeed =>
        P.capX (P.wordIdx s).val < (P.scheme b ι).U lr x ∅ s) ≤
      ((2 : ℝ) ^ P.lamStar)⁻¹ := by
  have hne : Nonempty (P.scheme b ι).LocalSeed :=
    ⟨(Equiv.refl _, fun _ => Classical.arbitrary _)⟩
  haveI := hne
  have hΔpos : 0 < P.eta * ((P.d : ℝ) + 1) := by
    have h1 := eta_pos P hA hC hargs hreg
    have h2 : (0 : ℝ) ≤ (P.d : ℝ) := by positivity
    nlinarith
  have hm1 : 1 ≤ (P.scheme b ι).m := by
    simp only [TopParams.scheme]
    have h := hargs.1
    omega
  have hD : (P.scheme b ι).m ≤ P.d := by simp [TopParams.scheme]
  have hDJ : (∅ ∪ x).card ≤ P.d := by simpa using hxd
  have hK : 1 ≤ P.n := by
    have h1 := hargs.1
    have h2 := hargs.2.1
    omega
  have h48 := (HintUpstream48.lemma_4_8 (P.scheme b ι) x ∅ hx (Finset.empty_subset _) hm1 P.d hD hDJ P.n hK
    (exactRowEst_card_le P F b ι x ∅) (P.eta * ((P.d : ℝ) + 1)) hΔpos).1 s
  refine le_trans (prU_mono ?_) (le_trans h48 ?_)
  · intro lr hlt
    have hU := U_le_m P F b ι x ∅ s lr
    have hexp := (Upstream6165.lemma_6_1 P hargs F b ι hι x hx hxd).1 s
    have hcap : P.capX (P.wordIdx s).val
        = min P.d ⌈P.q ((P.wordIdx s).val + 1) + P.eta * ((P.d : ℝ) + 1)⌉₊ := rfl
    have hkey : P.q ((P.wordIdx s).val + 1) + P.eta * ((P.d : ℝ) + 1) <
        ((P.scheme b ι).U lr x ∅ s : ℝ) := by
      rcases le_total ⌈P.q ((P.wordIdx s).val + 1) + P.eta * ((P.d : ℝ) + 1)⌉₊ P.d with h | h
      · rw [hcap, min_eq_right h] at hlt
        have h1 : P.q ((P.wordIdx s).val + 1) + P.eta * ((P.d : ℝ) + 1)
            ≤ (⌈P.q ((P.wordIdx s).val + 1) + P.eta * ((P.d : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈P.q ((P.wordIdx s).val + 1) + P.eta * ((P.d : ℝ) + 1)⌉₊ : ℝ)
            < ((P.scheme b ι).U lr x ∅ s : ℝ) := by exact_mod_cast hlt
        linarith
      · rw [hcap, min_eq_left h] at hlt
        omega
    linarith
  · exact exp_bound_lamStar P hA hC hargs hreg rfl

/-- **Lemma 6.3, part 1 (Y).** The event `V_{a,k} > Y_{a,k}` has probability at most `2^{-λ_*}`:
Lemma 6.2 gives `E V_{a,k} ≤ q_a p_k`, and the same concentration argument applies. -/
lemma tail_Y (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (x : Finset ℕ) (hx : x ⊆ range P.n) (hxd : x.card ≤ P.d) (s : Fin P.ell) :
    prU (fun lr : (P.scheme b ι).LocalSeed =>
        P.capY (P.wordIdx s).val (P.bitIdx s).val < (P.scheme b ι).V lr x ∅ s) ≤
      ((2 : ℝ) ^ P.lamStar)⁻¹ := by
  have hne : Nonempty (P.scheme b ι).LocalSeed :=
    ⟨(Equiv.refl _, fun _ => Classical.arbitrary _)⟩
  haveI := hne
  have hΔpos : 0 < P.eta * ((P.d : ℝ) + 1) := by
    have h1 := eta_pos P hA hC hargs hreg
    have h2 : (0 : ℝ) ≤ (P.d : ℝ) := by positivity
    nlinarith
  have hm1 : 1 ≤ (P.scheme b ι).m := by
    simp only [TopParams.scheme]
    have h := hargs.1
    omega
  have hD : (P.scheme b ι).m ≤ P.d := by simp [TopParams.scheme]
  have hDJ : (∅ ∪ x).card ≤ P.d := by simpa using hxd
  have hK : 1 ≤ P.n := by
    have h1 := hargs.1
    have h2 := hargs.2.1
    omega
  have h48 := (HintUpstream48.lemma_4_8 (P.scheme b ι) x ∅ hx (Finset.empty_subset _) hm1 P.d hD hDJ P.n hK
    (exactRowEst_card_le P F b ι x ∅) (P.eta * ((P.d : ℝ) + 1)) hΔpos).2.1 s
  refine le_trans (prU_mono ?_) (le_trans h48 ?_)
  · intro lr hlt
    have hV := (Upstream6265.lemma_6_2 P hargs F b ι hι x hx hxd).2.2.2 s
    have hVm := V_le_m P F b ι x ∅ s lr
    have hcap : P.capY (P.wordIdx s).val (P.bitIdx s).val
        = min P.d ⌈P.q ((P.wordIdx s).val + 1) * P.p (P.bitIdx s).val +
            P.eta * ((P.d : ℝ) + 1)⌉₊ := rfl
    have hkey : P.q ((P.wordIdx s).val + 1) * P.p (P.bitIdx s).val +
        P.eta * ((P.d : ℝ) + 1) < ((P.scheme b ι).V lr x ∅ s : ℝ) := by
      rcases le_total (⌈P.q ((P.wordIdx s).val + 1) * P.p (P.bitIdx s).val +
          P.eta * ((P.d : ℝ) + 1)⌉₊) P.d with h | h
      · rw [hcap, min_eq_right h] at hlt
        have h1 : P.q ((P.wordIdx s).val + 1) * P.p (P.bitIdx s).val +
            P.eta * ((P.d : ℝ) + 1)
            ≤ (⌈P.q ((P.wordIdx s).val + 1) * P.p (P.bitIdx s).val +
                P.eta * ((P.d : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈P.q ((P.wordIdx s).val + 1) * P.p (P.bitIdx s).val +
            P.eta * ((P.d : ℝ) + 1)⌉₊ : ℝ) < ((P.scheme b ι).V lr x ∅ s : ℝ) := by
          exact_mod_cast hlt
        linarith
      · rw [hcap, min_eq_left h] at hlt
        omega
    linarith
  · exact exp_bound_lamStar P hA hC hargs hreg rfl

/-! ### §2.4 The `X`-budget (`eq:top-initial-budget`, first line) -/

/-- **Lemma 6.3, part 2.** `∑_{a,k} X_{a,k} ≤ d w + O(C' d / log n)`, with explicit constant
`100`: the paper's `∑_{a,k} X_{a,k} ≤ w ∑_a q_a + ℓ b ≤ dw + ℓ b`. -/
lemma budget_X (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (x : Finset ℕ) (hx : x ⊆ range P.n) (hxd : x.card ≤ P.d) :
    (∑ a ∈ range P.B, ∑ _k ∈ range P.w, (P.capX a : ℝ)) ≤
      (P.d : ℝ) * P.w + 250 * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by
  have hL0 := lgn_pos P hA hC hargs hreg
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by
    exact_mod_cast (by have := hargs.1; omega : 0 < P.d)
  have hw0 : (0 : ℝ) ≤ (P.w : ℝ) := Nat.cast_nonneg _
  have hXp : (0 : ℝ) ≤ (P.C' : ℝ) * (P.d : ℝ) / P.lgn :=
    div_nonneg (by positivity) (le_of_lt hL0)
  have hcap : ∀ a, (P.capX a : ℝ) ≤ P.q (a + 1) + (P.eta * ((P.d : ℝ) + 1) + 1) := by
    intro a
    have h1 : (P.capX a : ℝ) ≤ ((⌈P.q (a + 1) + P.eta * ((P.d : ℝ) + 1)⌉₊ : ℕ) : ℝ) := by
      have h0 : P.capX a ≤ ⌈P.q (a + 1) + P.eta * ((P.d : ℝ) + 1)⌉₊ :=
        min_le_right P.d ⌈P.q (a + 1) + P.eta * ((P.d : ℝ) + 1)⌉₊
      exact_mod_cast h0
    have hb0 : (0 : ℝ) ≤ P.q (a + 1) + P.eta * ((P.d : ℝ) + 1) := by
      have hq := q_nonneg P (a + 1)
      have hη := eta_pos P hA hC hargs hreg
      have h2 : (0 : ℝ) ≤ (P.d : ℝ) := by positivity
      nlinarith
    have h2 := Nat.ceil_lt_add_one hb0
    linarith
  have hinner : ∀ a : ℕ, (∑ _k ∈ range P.w, (P.capX a : ℝ)) = (P.w : ℝ) * (P.capX a : ℝ) := by
    intro a
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hstep : (∑ a ∈ range P.B, ∑ _k ∈ range P.w, (P.capX a : ℝ))
      = (P.w : ℝ) * ∑ a ∈ range P.B, (P.capX a : ℝ) := by
    simp only [hinner]
    rw [Finset.mul_sum]
  have hmass : ∑ a ∈ range P.B, P.q (a + 1) ≤ (P.d : ℝ) :=
    sum_q_le_B P hA hC hargs hreg F b ι hι x hx hxd
  have hsum : ∑ a ∈ range P.B, (P.capX a : ℝ) ≤
      (P.d : ℝ) + (P.B : ℝ) * (P.eta * ((P.d : ℝ) + 1) + 1) := by
    have h1 : ∑ a ∈ range P.B, (P.capX a : ℝ)
        ≤ ∑ a ∈ range P.B, (P.q (a + 1) + (P.eta * ((P.d : ℝ) + 1) + 1)) :=
      Finset.sum_le_sum fun a _ => hcap a
    have h2 : ∑ a ∈ range P.B, (P.q (a + 1) + (P.eta * ((P.d : ℝ) + 1) + 1))
        = (∑ a ∈ range P.B, P.q (a + 1)) + (P.B : ℝ) * (P.eta * ((P.d : ℝ) + 1) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    linarith
  have hell : (P.ell : ℝ) ≤ 40 * (P.C' : ℝ) * P.lgn ^ 2 := ell_le P hA hC hargs hreg
  have hm3 : P.eta * ((P.d : ℝ) + 1) + 1 ≤ 3 * P.eta * (P.d : ℝ) :=
    b_le_three_eta P hA hC hargs hreg
  have hm0 : (0 : ℝ) ≤ P.eta * ((P.d : ℝ) + 1) + 1 := by
    linarith [one_le_b P hA hC hargs hreg]
  have hEL : (P.ell : ℝ) * (P.eta * ((P.d : ℝ) + 1) + 1)
      ≤ (40 * (P.C' : ℝ) * P.lgn ^ 2) * (3 * P.eta * (P.d : ℝ)) :=
    mul_le_mul hell hm3 hm0 (by positivity)
  have heta : P.eta * P.lgn ^ 2 ≤ 1 / P.lgn :=
    eta_mul_lgn_pow_le P hA hC hargs hreg (k := 2) (by omega)
  have hEL2 : (40 * (P.C' : ℝ) * P.lgn ^ 2) * (3 * P.eta * (P.d : ℝ)) ≤
      250 * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by
    have h1 : (40 * (P.C' : ℝ) * P.lgn ^ 2) * (3 * P.eta * (P.d : ℝ))
        = 120 * (P.C' : ℝ) * (P.d : ℝ) * (P.eta * P.lgn ^ 2) := by ring
    rw [h1]
    have h2 : 120 * (P.C' : ℝ) * (P.d : ℝ) * (P.eta * P.lgn ^ 2)
        ≤ 120 * (P.C' : ℝ) * (P.d : ℝ) * (1 / P.lgn) :=
      mul_le_mul_of_nonneg_left heta (by positivity)
    have h3 : 120 * (P.C' : ℝ) * (P.d : ℝ) * (1 / P.lgn)
        = 120 * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by ring
    linarith [h2, h3]
  have hmain : (P.w : ℝ) * ∑ a ∈ range P.B, (P.capX a : ℝ) ≤
      (P.w : ℝ) * ((P.d : ℝ) + (P.B : ℝ) * (P.eta * ((P.d : ℝ) + 1) + 1)) :=
    mul_le_mul_of_nonneg_left hsum hw0
  have hexpand : (P.w : ℝ) * ((P.d : ℝ) + (P.B : ℝ) * (P.eta * ((P.d : ℝ) + 1) + 1))
      = (P.d : ℝ) * P.w + (P.ell : ℝ) * (P.eta * ((P.d : ℝ) + 1) + 1) := by
    have h1 : (P.ell : ℝ) = (P.B : ℝ) * (P.w : ℝ) := by
      rw [TopParams.ell]; push_cast; ring
    rw [h1]; ring
  rw [hstep]
  linarith [hmain, hexpand, hEL, hEL2, hXp]

/-! ### §2.5 The `h_N(Y)`-budget (`eq:top-initial-budget`, second line) -/

/-- `∑_{a,k} q_a p_k ≤ d`: `∑_k p_k = 1` and `∑_a q_a ≤ d`. -/
lemma sum_qp_le (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (x : Finset ℕ) (hx : x ⊆ range P.n) (hxd : x.card ≤ P.d) :
    ∑ a ∈ range P.B, ∑ k ∈ range P.w, P.q (a + 1) * P.p k ≤ (P.d : ℝ) := by
  have h1 : ∑ a ∈ range P.B, ∑ k ∈ range P.w, P.q (a + 1) * P.p k
      = (∑ a ∈ range P.B, P.q (a + 1)) * (∑ k ∈ range P.w, P.p k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [h1, sum_p_eq_one P hargs F b ι hι x hx hxd, mul_one]
  exact sum_q_le_B P hA hC hargs hreg F b ι hι x hx hxd

/-- `∑_{k ∈ s} (if p k then c else 0) = (∑_{k ∈ s} (if p k then 1 else 0)) * c`. -/
lemma sum_ite_mul_const (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (c : ℝ) :
    ∑ k ∈ s, (if p k then c else 0) = (∑ k ∈ s, (if p k then (1 : ℝ) else 0)) * c := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by by_cases h : p k <;> simp [h]

/-- The pointwise reduction of `eq:top-ideal-entropy`: `h_d(Y_{a,k})` is at most the ideal term
`h_d(q_a p_k)` plus the margin `h_d(b)`, plus a full `h_d(d) = log e · d` in the single place where
the ideal value overflows `d`. -/
lemma hN_capY_le (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (a k : ℕ) (hk : k < P.w) (m : ℝ)
    (hm : m = P.eta * ((P.d : ℝ) + 1) + 1) :
    hN P.d (P.capY a k : ℝ) ≤ hN P.d (P.q (a + 1) * P.p k) + hN P.d m +
      (if P.q (a + 1) * P.p k + m ≤ (P.d : ℝ) then 0 else lg (Real.exp 1) * (P.d : ℝ)) := by
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by
    exact_mod_cast (by have := hargs.1; omega : 0 < P.d)
  have hdne : ((P.d : ℝ)) ≠ 0 := ne_of_gt hdpos
  have hmpos : 0 < m := by
    rw [hm]
    have h1 := eta_pos P hA hC hargs hreg
    have h2 : (0 : ℝ) ≤ (P.d : ℝ) := by positivity
    nlinarith
  have hmd : m ≤ (P.d : ℝ) := by
    rw [hm]
    have h := b_le_tenth P hA hC hargs hreg
    linarith
  have hz0 : (0 : ℝ) ≤ P.q (a + 1) * P.p k :=
    mul_nonneg (q_nonneg P (a + 1)) (p_pos P hargs hk).le
  have hzle : P.q (a + 1) * P.p k ≤ (P.d : ℝ) := by
    have h1 : P.q (a + 1) ≤ (P.d : ℝ) := q_le_d P (a + 1)
    have h2 : P.p k ≤ 1 := p_le_one P hargs hk
    calc P.q (a + 1) * P.p k ≤ (P.d : ℝ) * 1 :=
          mul_le_mul h1 h2 (p_pos P hargs hk).le hdpos.le
      _ = (P.d : ℝ) := by ring
  have hcap : (P.capY a k : ℝ) ≤ P.q (a + 1) * P.p k + m := by
    have h1 : (P.capY a k : ℝ) ≤
        ((⌈P.q (a + 1) * P.p k + P.eta * ((P.d : ℝ) + 1)⌉₊ : ℕ) : ℝ) := by
      have h0 : P.capY a k ≤ ⌈P.q (a + 1) * P.p k + P.eta * ((P.d : ℝ) + 1)⌉₊ :=
        min_le_right P.d ⌈P.q (a + 1) * P.p k + P.eta * ((P.d : ℝ) + 1)⌉₊
      exact_mod_cast h0
    have hb0 : (0 : ℝ) ≤ P.q (a + 1) * P.p k + P.eta * ((P.d : ℝ) + 1) := by
      have hη := eta_pos P hA hC hargs hreg
      have h2 : (0 : ℝ) ≤ (P.d : ℝ) := by positivity
      nlinarith
    have h2 := Nat.ceil_lt_add_one hb0
    rw [hm]
    linarith
  have hcapd : (P.capY a k : ℝ) ≤ (P.d : ℝ) := by
    have h0 : P.capY a k ≤ P.d := min_le_left _ _
    exact_mod_cast h0
  by_cases hcase : P.q (a + 1) * P.p k + m ≤ (P.d : ℝ)
  · rw [if_pos hcase]
    have hsub : hN P.d (P.q (a + 1) * P.p k + m) ≤
        hN P.d (P.q (a + 1) * P.p k) + hN P.d m :=
      (HintUpstream44.lemma_4_4 P.d).2 _ _ hz0 hmpos.le hcase
    have hmono : hN P.d (P.capY a k : ℝ) ≤ hN P.d (P.q (a + 1) * P.p k + m) :=
      hN_mono (Nat.cast_nonneg _) hcap hcase
    linarith
  · rw [if_neg hcase]
    have hle : hN P.d (P.capY a k : ℝ) ≤ lg (Real.exp 1) * (P.d : ℝ) := by
      have h1 : hN P.d ((P.capY a k : ℕ) : ℝ) ≤ hN P.d ((P.d : ℕ) : ℝ) :=
        hN_mono (Nat.cast_nonneg _) hcapd (le_refl _)
      have h2 : hN P.d ((P.d : ℕ) : ℝ) = lg (Real.exp 1) * (P.d : ℝ) := hN_self hdne
      linarith
    have hz : (0 : ℝ) ≤ hN P.d (P.q (a + 1) * P.p k) := hN_nonneg hz0 hzle
    have hzm : (0 : ℝ) ≤ hN P.d m := hN_nonneg hmpos.le hmd
    linarith

/-- `∑_{a,k} h_d(q_a p_k) ≤ d (log e + log 2e + 2)`: the termwise entropy expansion of
`eq:top-ideal-entropy`, using Lemmas 6.1 and 6.2. -/
lemma budget_hN_ideal (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (x : Finset ℕ) (hx : x ⊆ range P.n) (hxd : x.card ≤ P.d) :
    ∑ a ∈ range P.B, ∑ k ∈ range P.w, hN P.d (P.q (a + 1) * P.p k) ≤
      (P.d : ℝ) * (lg (Real.exp 1) + lg (2 * Real.exp 1) + 2) := by
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by
    exact_mod_cast (by have := hargs.1; omega : 0 < P.d)
  have hdne : ((P.d : ℝ)) ≠ 0 := ne_of_gt hdpos
  have hstep1 : ∑ a ∈ range P.B, ∑ k ∈ range P.w, hN P.d (P.q (a + 1) * P.p k) ≤
      ∑ a ∈ range P.B, ∑ k ∈ range P.w, (P.q (a + 1) * (P.p k * lg (Real.exp 1))
        + (P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1))) * P.p k
        + P.q (a + 1) * (P.p k * lg (1 / P.p k))) := by
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun k hk => ?_
    have h1 := hN_mul_le (N := P.d) hdne (q_nonneg P (a + 1))
      (p_pos P hargs (Finset.mem_range.mp hk))
    have h2 : P.q (a + 1) * P.p k * (lg (Real.exp 1) + lg ((P.d : ℝ) / P.q (a + 1)) +
        lg (1 / P.p k)) = P.q (a + 1) * (P.p k * lg (Real.exp 1)) +
        (P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1))) * P.p k +
        P.q (a + 1) * (P.p k * lg (1 / P.p k)) := by ring
    linarith
  have hsplit : (∑ a ∈ range P.B, ∑ k ∈ range P.w, (P.q (a + 1) * (P.p k * lg (Real.exp 1))
        + (P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1))) * P.p k
        + P.q (a + 1) * (P.p k * lg (1 / P.p k))))
      = (∑ a ∈ range P.B, ∑ k ∈ range P.w, P.q (a + 1) * (P.p k * lg (Real.exp 1)))
        + (∑ a ∈ range P.B, ∑ k ∈ range P.w,
            (P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1))) * P.p k)
        + (∑ a ∈ range P.B, ∑ k ∈ range P.w, P.q (a + 1) * (P.p k * lg (1 / P.p k))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    try ring
  have hA1 : (∑ a ∈ range P.B, ∑ k ∈ range P.w, P.q (a + 1) * (P.p k * lg (Real.exp 1)))
      = (∑ a ∈ range P.B, P.q (a + 1)) * (∑ k ∈ range P.w, P.p k * lg (Real.exp 1)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hA2 : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
        (P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1))) * P.p k)
      = (∑ a ∈ range P.B, P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1))) *
          (∑ k ∈ range P.w, P.p k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hA3 : (∑ a ∈ range P.B, ∑ k ∈ range P.w, P.q (a + 1) * (P.p k * lg (1 / P.p k)))
      = (∑ a ∈ range P.B, P.q (a + 1)) * (∑ k ∈ range P.w, P.p k * lg (1 / P.p k)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hsp : ∑ k ∈ range P.w, P.p k = 1 := sum_p_eq_one P hargs F b ι hι x hx hxd
  have hsq : ∑ a ∈ range P.B, P.q (a + 1) ≤ (P.d : ℝ) :=
    sum_q_le_B P hA hC hargs hreg F b ι hι x hx hxd
  have hse : ∑ a ∈ range P.B, P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1)) ≤
      (P.d : ℝ) * lg (2 * Real.exp 1) :=
    sum_q_entropy_le_B P hA hC hargs hreg F b ι hι x hx hxd
  have hpe : ∑ k ∈ range P.w, P.p k * lg (1 / P.p k) ≤ 2 :=
    sum_p_entropy_le P hargs F b ι hι x hx hxd
  have hpe0 : (0 : ℝ) ≤ ∑ k ∈ range P.w, P.p k * lg (1 / P.p k) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk' : k < P.w := Finset.mem_range.mp hk
    exact entropy_term_nonneg (p_pos P hargs hk').le (p_le_one P hargs hk')
  have hlg1 : (0 : ℝ) ≤ lg (Real.exp 1) := by linarith [one_le_lg_exp]
  have hb1 : (∑ a ∈ range P.B, P.q (a + 1)) * (∑ k ∈ range P.w, P.p k * lg (Real.exp 1))
      ≤ (P.d : ℝ) * lg (Real.exp 1) := by
    have hsp' : ∑ k ∈ range P.w, P.p k * lg (Real.exp 1) = lg (Real.exp 1) := by
      rw [← Finset.sum_mul, hsp, one_mul]
    rw [hsp']
    calc (∑ a ∈ range P.B, P.q (a + 1)) * lg (Real.exp 1) ≤ (P.d : ℝ) * lg (Real.exp 1) :=
          mul_le_mul_of_nonneg_right hsq hlg1
      _ = (P.d : ℝ) * lg (Real.exp 1) := by ring
  have hb2 : (∑ a ∈ range P.B, P.q (a + 1) * lg ((P.d : ℝ) / P.q (a + 1))) *
        (∑ k ∈ range P.w, P.p k) ≤ (P.d : ℝ) * lg (2 * Real.exp 1) := by
    rw [hsp, mul_one]
    exact hse
  have hb3 : (∑ a ∈ range P.B, P.q (a + 1)) * (∑ k ∈ range P.w, P.p k * lg (1 / P.p k))
      ≤ (P.d : ℝ) * 2 := by
    have h2 := mul_le_mul hsq hpe hpe0 hdpos.le
    linarith
  refine le_trans hstep1 ?_
  rw [hsplit]
  linarith [hA1, hA2, hA3, hb1, hb2, hb3]

/-- `ℓ h_d(b) ≤ 180 A C' d / log n`: the paper's `ℓ b log(ed/b) = O(C' A η d log³n)` step. -/
lemma budget_hN_margin (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) :
    (P.ell : ℝ) * hN P.d (P.eta * ((P.d : ℝ) + 1) + 1) ≤
      360 * (P.A : ℝ) * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by
  have hL0 := lgn_pos P hA hC hargs hreg
  have hL1 := one_le_lgn P hA hC hargs hreg
  have hA10 : (10 : ℝ) ≤ (P.A : ℝ) := by exact_mod_cast hA
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by
    exact_mod_cast (by have := hargs.1; omega : 0 < P.d)
  have hm_ge : P.eta * (P.d : ℝ) ≤ P.eta * ((P.d : ℝ) + 1) + 1 := by
    have h1 := eta_pos P hA hC hargs hreg
    have h2 : (0 : ℝ) ≤ (P.d : ℝ) := by positivity
    nlinarith
  have hm_gt : 0 < P.eta * ((P.d : ℝ) + 1) + 1 := by
    linarith [one_le_b P hA hC hargs hreg]
  have hmd : P.eta * ((P.d : ℝ) + 1) + 1 ≤ (P.d : ℝ) := by
    have h := b_le_tenth P hA hC hargs hreg
    linarith
  have hm3 : P.eta * ((P.d : ℝ) + 1) + 1 ≤ 3 * P.eta * (P.d : ℝ) :=
    b_le_three_eta P hA hC hargs hreg
  have hratio : (P.d : ℝ) / (P.eta * ((P.d : ℝ) + 1) + 1) ≤ 1 / P.eta := by
    rw [div_le_iff₀ hm_gt]
    have hηne : P.eta ≠ 0 := ne_of_gt (eta_pos P hA hC hargs hreg)
    have h2 : (1 / P.eta) * (P.eta * (P.d : ℝ)) = (P.d : ℝ) := by
      rw [← mul_assoc, one_div, inv_mul_cancel₀ hηne, one_mul]
    nlinarith [hm_ge, h2]
  have harg : Real.exp 1 * (P.d : ℝ) / (P.eta * ((P.d : ℝ) + 1) + 1) ≤
      Real.exp 1 * (1 / P.eta) := by
    have heq : Real.exp 1 * (P.d : ℝ) / (P.eta * ((P.d : ℝ) + 1) + 1)
        = Real.exp 1 * ((P.d : ℝ) / (P.eta * ((P.d : ℝ) + 1) + 1)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hratio (le_of_lt (Real.exp_pos 1))
  have hargpos : (0 : ℝ) < Real.exp 1 * (P.d : ℝ) / (P.eta * ((P.d : ℝ) + 1) + 1) := by
    have h1 : (0 : ℝ) < Real.exp 1 * (P.d : ℝ) := by positivity
    exact div_pos h1 hm_gt
  have hval : lg (Real.exp 1 * (1 / P.eta)) = lg (Real.exp 1) + (P.A : ℝ) * lg P.lgn := by
    have heta : (1 : ℝ) / P.eta = P.lgn ^ P.A := by
      rw [TopParams.eta]
      field_simp
    rw [heta, lg_mul (Real.exp_ne_zero 1) (ne_of_gt (pow_pos hL0 P.A)), lg_pow']
  have hmono := lg_mono hargpos harg
  rw [hval] at hmono
  have hlog : lg (Real.exp 1 * (P.d : ℝ) / (P.eta * ((P.d : ℝ) + 1) + 1)) ≤
      3 * (P.A : ℝ) * P.lgn := by
    have h1 : lg (Real.exp 1) ≤ 2 := lg_exp_one_le_two
    have h2 : (P.A : ℝ) * lg P.lgn ≤ (P.A : ℝ) * (2 * P.lgn) :=
      mul_le_mul_of_nonneg_left (lg_le_two_mul hL1) (by positivity)
    have h3 : (2 : ℝ) ≤ (P.A : ℝ) * P.lgn := by nlinarith [hA10, hL1]
    linarith [hmono, h1, h2, h3]
  have hNm : hN P.d (P.eta * ((P.d : ℝ) + 1) + 1) ≤
      (P.eta * ((P.d : ℝ) + 1) + 1) * (3 * (P.A : ℝ) * P.lgn) := by
    rw [hN, if_neg (ne_of_gt hm_gt)]
    exact mul_le_mul_of_nonneg_left hlog hm_gt.le
  have hell : (P.ell : ℝ) ≤ 40 * (P.C' : ℝ) * P.lgn ^ 2 := ell_le P hA hC hargs hreg
  have hN0 : (0 : ℝ) ≤ hN P.d (P.eta * ((P.d : ℝ) + 1) + 1) :=
    hN_nonneg hm_gt.le hmd
  have hcomb : (P.ell : ℝ) * hN P.d (P.eta * ((P.d : ℝ) + 1) + 1) ≤
      (40 * (P.C' : ℝ) * P.lgn ^ 2) *
        ((3 * P.eta * (P.d : ℝ)) * (3 * (P.A : ℝ) * P.lgn)) := by
    have h2 : (0 : ℝ) ≤ 40 * (P.C' : ℝ) * P.lgn ^ 2 := by positivity
    have h3 : hN P.d (P.eta * ((P.d : ℝ) + 1) + 1) ≤
        (3 * P.eta * (P.d : ℝ)) * (3 * (P.A : ℝ) * P.lgn) := by
      refine le_trans hNm ?_
      exact mul_le_mul_of_nonneg_right hm3 (by positivity)
    exact mul_le_mul hell h3 hN0 h2
  have heta2 : P.eta * P.lgn ^ 3 ≤ 1 / P.lgn :=
    eta_mul_lgn_pow_le P hA hC hargs hreg (k := 3) (by omega)
  have hfin : (40 * (P.C' : ℝ) * P.lgn ^ 2) *
        ((3 * P.eta * (P.d : ℝ)) * (3 * (P.A : ℝ) * P.lgn))
      ≤ 360 * (P.A : ℝ) * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by
    have h1 : (40 * (P.C' : ℝ) * P.lgn ^ 2) *
        ((3 * P.eta * (P.d : ℝ)) * (3 * (P.A : ℝ) * P.lgn))
        = 360 * (P.A : ℝ) * (P.C' : ℝ) * (P.d : ℝ) * (P.eta * P.lgn ^ 3) := by ring
    rw [h1]
    have h2 : 360 * (P.A : ℝ) * (P.C' : ℝ) * (P.d : ℝ) * (P.eta * P.lgn ^ 3)
        ≤ 360 * (P.A : ℝ) * (P.C' : ℝ) * (P.d : ℝ) * (1 / P.lgn) :=
      mul_le_mul_of_nonneg_left heta2 (by positivity)
    have h3 : 360 * (P.A : ℝ) * (P.C' : ℝ) * (P.d : ℝ) * (1 / P.lgn)
        = 360 * (P.A : ℝ) * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by ring
    linarith [h2, h3]
  linarith [hcomb, hfin]

/-- **Lemma 6.3, part 3.** `∑_{a,k} h_d(Y_{a,k}) ≤ K d + K C' d / log n` with `K = 300(A+1)`. -/
lemma budget_Y (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (x : Finset ℕ) (hx : x ⊆ range P.n) (hxd : x.card ≤ P.d) :
    (∑ a ∈ range P.B, ∑ k ∈ range P.w, hN P.d (P.capY a k)) ≤
      500 * ((P.A : ℝ) + 1) * (P.d : ℝ) +
        500 * ((P.A : ℝ) + 1) * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by
    exact_mod_cast (by have := hargs.1; omega : 0 < P.d)
  set m0 : ℝ := P.eta * ((P.d : ℝ) + 1) + 1 with hm0
  -- the paper's pointwise step, with the overflow written as `if … then 0 else log e · d`
  have hstep1 : ∑ a ∈ range P.B, ∑ k ∈ range P.w, hN P.d (P.capY a k) ≤
      ∑ a ∈ range P.B, ∑ k ∈ range P.w, (hN P.d (P.q (a + 1) * P.p k) + hN P.d m0 +
        (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then 0 else lg (Real.exp 1) * (P.d : ℝ))) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k hk => ?_
    exact hN_capY_le P hA hC hargs hreg a k (Finset.mem_range.mp hk) m0 hm0
  have hsplit : (∑ a ∈ range P.B, ∑ k ∈ range P.w, (hN P.d (P.q (a + 1) * P.p k) +
        hN P.d m0 +
        (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then 0 else lg (Real.exp 1) * (P.d : ℝ))))
      = (∑ a ∈ range P.B, ∑ k ∈ range P.w, hN P.d (P.q (a + 1) * P.p k))
        + (∑ a ∈ range P.B, ∑ _k ∈ range P.w, hN P.d m0)
        + (∑ a ∈ range P.B, ∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then 0
              else lg (Real.exp 1) * (P.d : ℝ))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    try ring
  have hell_eq : (∑ a ∈ range P.B, ∑ _k ∈ range P.w, hN P.d m0)
      = (P.ell : ℝ) * hN P.d m0 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Finset.sum_const, nsmul_eq_mul,
      Finset.card_range, TopParams.ell]
    push_cast
    ring
  -- at most two columns overflow, each contributing `log e · d`
  have hover : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
      (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then 0 else lg (Real.exp 1) * (P.d : ℝ)))
      ≤ 2 * (lg (Real.exp 1) * (P.d : ℝ)) := by
    have hfac : ∀ a, (∑ k ∈ range P.w,
          (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then 0 else lg (Real.exp 1) * (P.d : ℝ)))
        = (∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else 1)) *
            (lg (Real.exp 1) * (P.d : ℝ)) := by
      intro a
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by
        by_cases h : P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) <;> simp [h]
    have h1 : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
          (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then 0 else lg (Real.exp 1) * (P.d : ℝ)))
        = (∑ a ∈ range P.B, ∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else 1)) *
            (lg (Real.exp 1) * (P.d : ℝ)) := by
      simp only [hfac]
      rw [Finset.sum_mul]
    have hK2 : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
        (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else 1)) ≤ 2 := by
      have hfac1 : ∀ a, (∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else 1)) *
            ((P.d : ℝ) - m0)
          = ∑ k ∈ range P.w,
              (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else ((P.d : ℝ) - m0)) := by
        intro a
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by
          by_cases h : P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) <;> simp [h]
      have h1 : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else 1)) * ((P.d : ℝ) - m0)
          = ∑ a ∈ range P.B, ∑ k ∈ range P.w,
              (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else ((P.d : ℝ) - m0)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => hfac1 a
      have hpoint : ∀ a ∈ range P.B, ∀ k ∈ range P.w,
          (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else ((P.d : ℝ) - m0))
            ≤ (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ)
                else P.q (a + 1) * P.p k) := by
        intro a _ k _
        by_cases h : P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ)
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]
          have hlt : (P.d : ℝ) < P.q (a + 1) * P.p k + m0 := lt_of_not_ge h
          linarith
      have h2 : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else ((P.d : ℝ) - m0)))
          ≤ ∑ a ∈ range P.B, ∑ k ∈ range P.w,
              (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ)
                else P.q (a + 1) * P.p k) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun k hk => hpoint a ha k hk
      have h3 : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ)
              else P.q (a + 1) * P.p k))
          ≤ ∑ a ∈ range P.B, ∑ k ∈ range P.w, P.q (a + 1) * P.p k := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k hk => ?_
        by_cases h : P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ)
        · rw [if_pos h]
          exact mul_nonneg (q_nonneg P (a + 1)) (p_pos P hargs (Finset.mem_range.mp hk)).le
        · rw [if_neg h]
      have h4 : (∑ a ∈ range P.B, ∑ k ∈ range P.w,
            (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else 1)) * ((P.d : ℝ) - m0)
          ≤ (P.d : ℝ) := by
        rw [h1]
        exact le_trans h2 (le_trans h3 (sum_qp_le P hA hC hargs hreg F b ι hι x hx hxd))
      have hK0 : (0 : ℝ) ≤ ∑ a ∈ range P.B, ∑ k ∈ range P.w,
          (if P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) then (0 : ℝ) else 1) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => by
          by_cases h : P.q (a + 1) * P.p k + m0 ≤ (P.d : ℝ) <;> simp [h]
      have hdm : (P.d : ℝ) / 2 ≤ (P.d : ℝ) - m0 := by
        have hb : m0 ≤ (P.d : ℝ) / 10 := by
          rw [hm0]
          exact b_le_tenth P hA hC hargs hreg
        linarith
      nlinarith [h4, hdm, hdpos, hK0]
    rw [h1]
    have hc : (0 : ℝ) ≤ lg (Real.exp 1) * (P.d : ℝ) := by
      have h := one_le_lg_exp
      have h2 : (0 : ℝ) ≤ (P.d : ℝ) := Nat.cast_nonneg _
      nlinarith
    nlinarith [hK2, hc]
  have hideal := budget_hN_ideal P hA hC hargs hreg F b ι hι x hx hxd
  have hmargin : (P.ell : ℝ) * hN P.d m0 ≤
      360 * (P.A : ℝ) * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by
    rw [hm0]
    exact budget_hN_margin P hA hC hargs hreg
  have hloge1 : lg (Real.exp 1) ≤ 2 := lg_exp_one_le_two
  have hloge2 : lg (2 * Real.exp 1) ≤ 3 := by
    rw [lg_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero 1), lg_two]
    linarith [lg_exp_one_le_two]
  have hAp : (10 : ℝ) ≤ (P.A : ℝ) := by exact_mod_cast hA
  have hXp : (0 : ℝ) ≤ (P.C' : ℝ) * (P.d : ℝ) / P.lgn :=
    div_nonneg (by positivity) (le_of_lt (lgn_pos P hA hC hargs hreg))
  refine le_trans hstep1 ?_
  rw [hsplit]
  nlinarith [hideal, hmargin, hell_eq, hover, hloge1, hloge2, hAp, hdpos, hXp]

/-! ### §2.6 The mixed budget -/

/-- **Lemma 6.3, part 4.** `∑_{a,k} (X_{a,k} + α h_d(Y_{a,k})) ≤ dw + Kd + K C'd/log n`: the
paper's last display, obtained by adding the `X`-budget to `α` times the `h_N(Y)`-budget. -/
lemma budget_mixed (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (hargs : P.Args)
    (hreg : P.RowColumnRegime) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (x : Finset ℕ) (hx : x ⊆ range P.n) (hxd : x.card ≤ P.d) (α : ℝ) (hα : 0 ≤ α) :
    (∑ a ∈ range P.B, ∑ k ∈ range P.w, ((P.capX a : ℝ) + α * hN P.d (P.capY a k))) ≤
      (P.d : ℝ) * P.w + 1000 * ((P.A : ℝ) + 2) * (α + 2) * (P.d : ℝ) +
        1000 * ((P.A : ℝ) + 2) * (α + 2) * ((P.C' : ℝ) * (P.d : ℝ) / P.lgn) := by
  have hsplit : (∑ a ∈ range P.B, ∑ k ∈ range P.w, ((P.capX a : ℝ) + α * hN P.d (P.capY a k)))
      = (∑ a ∈ range P.B, ∑ k ∈ range P.w, (P.capX a : ℝ))
        + α * (∑ a ∈ range P.B, ∑ k ∈ range P.w, hN P.d (P.capY a k)) := by
    have h1 : ∀ a ∈ range P.B, (∑ k ∈ range P.w, ((P.capX a : ℝ) + α * hN P.d (P.capY a k)))
        = (∑ k ∈ range P.w, (P.capX a : ℝ)) + α * (∑ k ∈ range P.w, hN P.d (P.capY a k)) := by
      intro a _
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit]
  have hX := budget_X P hA hC hargs hreg F b ι hι x hx hxd
  have hY := budget_Y P hA hC hargs hreg F b ι hι x hx hxd
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by
    exact_mod_cast (by have := hargs.1; omega : 0 < P.d)
  have hXp : (0 : ℝ) ≤ (P.C' : ℝ) * (P.d : ℝ) / P.lgn :=
    div_nonneg (by positivity) (le_of_lt (lgn_pos P hA hC hargs hreg))
  have hw0 : (0 : ℝ) ≤ (P.d : ℝ) * P.w := by positivity
  have hAp : (10 : ℝ) ≤ (P.A : ℝ) := by exact_mod_cast hA
  have hK1 : (250 : ℝ) ≤ 1000 * ((P.A : ℝ) + 2) * (α + 2) := by nlinarith
  have hK2 : 500 * ((P.A : ℝ) + 1) ≤ 1000 * ((P.A : ℝ) + 2) * (α + 2) := by nlinarith
  have hK3 : α * (500 * ((P.A : ℝ) + 1)) ≤ 1000 * ((P.A : ℝ) + 2) * (α + 2) := by nlinarith
  have hY' := mul_le_mul_of_nonneg_left hY hα
  nlinarith [hX, hY', hK1, hK2, hK3, hXp, hdpos, hw0]

/-! ### §2.7 Lemma 6.3 and the submission wrapper -/

/-- **Lemma 6.3 (Top-layer child capacities)**, for a fixed parameter tuple `P`. This is the
four-part statement of `lem:top-initial-budget` with the hidden constant `K = 1000(A+2)(α+2)`. -/
lemma lemma_6_3_core (P : TopParams) (hA : 10 ≤ P.A) (hC : 10 ≤ P.C') (α : ℝ) (hα : 0 ≤ α)
    (hargs : P.Args) (hreg : P.RowColumnRegime) :
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
      (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F), P.IsAddress ι →
    (∀ x : Finset ℕ, x ⊆ range P.n → x.card ≤ P.d →
      let sch := P.scheme b ι
      ∀ s : Fin P.ell,
        prU (fun lr : sch.LocalSeed => P.capX (P.wordIdx s).val < sch.U lr x ∅ s) ≤
          ((2 : ℝ) ^ P.lamStar)⁻¹ ∧
        prU (fun lr : sch.LocalSeed =>
            P.capY (P.wordIdx s).val (P.bitIdx s).val < sch.V lr x ∅ s) ≤
          ((2 : ℝ) ^ P.lamStar)⁻¹) ∧
    (∑ a ∈ range P.B, ∑ _k ∈ range P.w, (P.capX a : ℝ) ≤
      (P.d : ℝ) * P.w + 1000 * ((P.A : ℝ) + 2) * (α + 2) * ((P.C' : ℝ) * P.d / P.lgn)) ∧
    (∑ a ∈ range P.B, ∑ k ∈ range P.w, hN P.d (P.capY a k) ≤
      1000 * ((P.A : ℝ) + 2) * (α + 2) * (P.d : ℝ) +
        1000 * ((P.A : ℝ) + 2) * (α + 2) * ((P.C' : ℝ) * P.d / P.lgn)) ∧
    (∑ a ∈ range P.B, ∑ k ∈ range P.w, ((P.capX a : ℝ) + α * hN P.d (P.capY a k)) ≤
      (P.d : ℝ) * P.w + 1000 * ((P.A : ℝ) + 2) * (α + 2) * (P.d : ℝ) +
        1000 * ((P.A : ℝ) + 2) * (α + 2) * ((P.C' : ℝ) * P.d / P.lgn)) := by
  intro F _ _ _ b ι hι
  have hXp : (0 : ℝ) ≤ (P.C' : ℝ) * (P.d : ℝ) / P.lgn :=
    div_nonneg (by positivity) (le_of_lt (lgn_pos P hA hC hargs hreg))
  have hdpos : (0 : ℝ) < (P.d : ℝ) := by
    exact_mod_cast (by have := hargs.1; omega : 0 < P.d)
  have hAp : (10 : ℝ) ≤ (P.A : ℝ) := by exact_mod_cast hA
  have hK1 : (250 : ℝ) ≤ 1000 * ((P.A : ℝ) + 2) * (α + 2) := by nlinarith
  have hK2 : 500 * ((P.A : ℝ) + 1) ≤ 1000 * ((P.A : ℝ) + 2) * (α + 2) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hxd
    exact fun s => ⟨tail_X P hA hC hargs hreg F b ι hι x hx hxd s,
      tail_Y P hA hC hargs hreg F b ι hι x hx hxd s⟩
  · refine le_trans (budget_X P hA hC hargs hreg F b ι hι ∅ (Finset.empty_subset _)
      (by simp)) ?_
    nlinarith [hK1, hXp]
  · refine le_trans (budget_Y P hA hC hargs hreg F b ι hι ∅ (Finset.empty_subset _)
      (by simp)) ?_
    nlinarith [hK2, hXp, hdpos]
  · exact budget_mixed P hA hC hargs hreg F b ι hι ∅ (Finset.empty_subset _) (by simp) α hα

/-- **Lemma 6.3 (Top-layer child capacities)**, PDF p.30 (printed p.29). `A` and `α` are the fixed
constants of §5; the hidden constant `K` precedes `C'`, which is sufficiently large. -/
theorem lemma_6_3 (A : ℕ) (hA : 10 ≤ A) (α : ℝ) (hα : 0 ≤ α) :
    ∃ K : ℝ, 0 < K ∧ ∃ C₀ : ℕ, ∀ C' ≥ C₀, ∀ (n d lam : ℕ),
      let P : TopParams := ⟨A, C', n, d, lam⟩
      P.Args → P.RowColumnRegime →
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F]
        (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F), P.IsAddress ι →
      (∀ x : Finset ℕ, x ⊆ range P.n → x.card ≤ P.d →
        let sch := P.scheme b ι
        ∀ s : Fin P.ell,
          prU (fun lr : sch.LocalSeed => P.capX (P.wordIdx s).val < sch.U lr x ∅ s) ≤
            ((2 : ℝ) ^ P.lamStar)⁻¹ ∧
          prU (fun lr : sch.LocalSeed =>
              P.capY (P.wordIdx s).val (P.bitIdx s).val < sch.V lr x ∅ s) ≤
            ((2 : ℝ) ^ P.lamStar)⁻¹) ∧
      (∑ a ∈ range P.B, ∑ _k ∈ range P.w, (P.capX a : ℝ) ≤
        (d : ℝ) * P.w + K * ((C' : ℝ) * d / P.lgn)) ∧
      (∑ a ∈ range P.B, ∑ k ∈ range P.w, hN d (P.capY a k) ≤
        K * d + K * ((C' : ℝ) * d / P.lgn)) ∧
      (∑ a ∈ range P.B, ∑ k ∈ range P.w, ((P.capX a : ℝ) + α * hN d (P.capY a k)) ≤
        (d : ℝ) * P.w + K * d + K * ((C' : ℝ) * d / P.lgn)) := by
  refine ⟨1000 * ((A : ℝ) + 2) * (α + 2), ?_, 10, ?_⟩
  · have h1 : (0 : ℝ) < (A : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < α + 2 := by linarith
    positivity
  · intro C' hC' n d lam
    exact lemma_6_3_core ⟨A, C', n, d, lam⟩ hA hC' α hα

end LinearSetReconciliation327.Main.Upstream6365
#print axioms LinearSetReconciliation327.Main.Upstream6365.lemma_6_3
end
end S_Upstream636520261123


