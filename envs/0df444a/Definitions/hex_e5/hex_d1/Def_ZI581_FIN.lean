-- Prove2me | Definitions.hex_e5.hex_d1.Def_ZI581_FIN
-- name    : ZI581_FIN
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:51:08.962237+00:00
-- url     : https://prove2.me/theorems/e5d1535a-438d-40b9-a603-8d717e38ad7e
-- title:
--   Zamir reduction library: FIN
-- statement:
--   Library chunk: final cost arithmetic and assembly of the machine programs for Proposition 2.1 and Theorem 1.1.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Mathlib
import Definitions.hex_c4.hex_e5.Def_ZI581_PT
import Definitions.hex_46.hex_b9.Def_ZI581_AMPL
import Definitions.hex_87.hex_6f.Def_ZI581_OUTA2

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem mult_out (I J : InversionOracle F) (ly : Lay) (hn : 1 ≤ ly.n) (args : List ℕ)
    (hl : args.length ≤ 10) (B C : Matrix (Fin ly.n) (Fin ly.n) F) (k : ℕ) (T : ℕ → ℝ)
    (inv : ℕ → ℕ → ℕ → Stmt F) (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) :
    (evalA I (topB inv) (setC ly (cfgSt (multInput ly.n args B C)) k).toAS).map
        (fun a => readMat ly.n a.mem (a.ireg (rB gOut))) =
      topDist J ly.n ly.L ly.dO ly.dF ly.A B C := by
  set st := (setC ly (cfgSt (multInput ly.n args B C)) k).toAS with hst
  have hmem : st.mem = (multInput ly.n args B C).mem := rfl
  have hR : ∀ k, 1 ≤ k → k < 40 → RZ ly k st := by
    intro k hk _
    apply RZ_of ly st _ k hk
    intro x hx; rw [hmem]; exact multInput_zero _ _ _ _ x (Or.inr hx)
  rw [topB_spec I J ly T inv cost hinv hn st (setC_LayOK ly _ k)
    (setC_TZ ly _ k (cfgSt_TZ args _ (by omega))) hR, PMF.map_comp]
  have hout : ∀ M : Matrix (Fin ly.n) (Fin ly.n) F,
      readMat ly.n (wr ly.n ly.n st.mem ((gOut : ℤ) * ly.Z) M) (st.ireg (rB gOut)) = M := by
    intro M
    have : st.ireg (rB gOut) = (gOut : ℤ) * ly.Z := by
      rw [setC_LayOK ly _ k (rB gOut) (by unfold constRegs rB gOut; decide)]
      simp [Lay.env, rB, gOut]
    rw [this, readMat_eq, rd_wr_same]
  have hf : ((fun a : AS F => readMat ly.n a.mem (a.ireg (rB gOut))) ∘
      fun M => { st with mem := wr ly.n ly.n st.mem ((gOut : ℤ) * ly.Z) M }) = id := by
    funext M; exact hout M
  rw [hf, PMF.map_id, hmem, multInput_rdB, multInput_rdC]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.ZI
theorem amp_real (e M Λ S1 R1 D1 m1 Tm Zt : ℝ) (he : 1 ≤ e) (hM : 1 ≤ M) (hΛ : 1 ≤ Λ)
    (hS : S1 ≤ 242 * e) (hS0 : 0 ≤ S1) (hR : R1 ≤ Λ) (hR0 : 0 ≤ R1) (hD : D1 ≤ Λ) (hD0 : 0 ≤ D1)
    (hm2 : m1 ^ 2 ≤ 3 * M) (hm : m1 ≤ 3 * M) (hm0 : 0 ≤ m1) (hT : Tm ≤ M) (hT0 : 0 ≤ Tm)
    (hZ : Zt ≤ 8 * M * Λ ^ 2) :
    S1 * (Tm + 10000 * (m1 ^ 2 * R1 + m1 * R1 ^ 2 + R1 ^ 3 + D1 * m1 ^ 2)) + 10000 * Zt ≤
      25000000 * e * M * Λ ^ 3 := by
  have h1 : S1 * (Tm + 10000 * (m1 ^ 2 * R1 + m1 * R1 ^ 2 + R1 ^ 3 + D1 * m1 ^ 2)) ≤
      (242 * e) * (M + 10000 * ((3 * M) * Λ + (3 * M) * Λ ^ 2 + Λ ^ 3 + Λ * (3 * M))) := by
    gcongr
  set P := Λ ^ 3 with hP
  have hP1 : Λ ≤ P := by nlinarith
  have hP2 : Λ ^ 2 ≤ P := by nlinarith
  have hP0 : 1 ≤ P := by nlinarith
  have eM : 0 ≤ e * M := by positivity
  have a1 : e * M ≤ e * M * P := by nlinarith
  have a2 : e * M * Λ ≤ e * M * P := by nlinarith
  have a3 : e * M * Λ ^ 2 ≤ e * M * P := by nlinarith
  have a4 : e * P ≤ e * M * P := by nlinarith
  have a5 : M * Λ ^ 2 ≤ e * M * P := by nlinarith
  nlinarith
theorem top_real (e M Λ cn c2n A1 F1 N1 Zt : ℝ) (he : 1 ≤ e) (hM : 1 ≤ M) (hΛ : 1 ≤ Λ)
    (hcn : cn ≤ 25000000 * e * M * Λ ^ 3) (hc2n : c2n ≤ 25000000 * e * M * Λ ^ 3)
    (hcn0 : 0 ≤ cn) (hc2n0 : 0 ≤ c2n) (hA : A1 ≤ Λ) (hA0 : 0 ≤ A1) (hF : F1 ≤ Λ) (hF0 : 0 ≤ F1)
    (hN : N1 ≤ M) (hN0 : 0 ≤ N1) (hZ : Zt ≤ 8 * M * Λ ^ 2) :
    A1 * (4 * 1801 * (4 * cn + 2 * c2n + 100000 * 21 * N1) + 100000 * F1 * N1) + 100000 * Zt ≤
      1300000000000 * e * M * Λ ^ 4 := by
  have h1 : A1 * (4 * 1801 * (4 * cn + 2 * c2n + 100000 * 21 * N1) + 100000 * F1 * N1) ≤
      Λ * (4 * 1801 * (4 * (25000000 * e * M * Λ ^ 3) + 2 * (25000000 * e * M * Λ ^ 3) + 100000 * 21 * M)
        + 100000 * Λ * M) := by
    gcongr
  have hL2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hL3 : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith
  have hL4 : Λ ^ 3 ≤ Λ ^ 4 := by nlinarith
  set P := Λ ^ 4 with hP
  have hP2 : Λ ^ 2 ≤ P := by linarith
  have hP1 : Λ ≤ P := by nlinarith
  have eM : 0 ≤ e * M := by positivity
  have e1 : Λ * (e * M * Λ ^ 3) = e * M * P := by rw [hP]; ring
  have a2 : e * M * Λ ≤ e * M * P := mul_le_mul_of_nonneg_left hP1 eM
  have a3 : e * M * Λ ^ 2 ≤ e * M * P := mul_le_mul_of_nonneg_left hP2 eM
  have hMP : M * P ≤ e * M * P := by
    have : 0 ≤ M * P := by positivity
    nlinarith
  have a5 : M * Λ ^ 2 ≤ e * M * P := le_trans (mul_le_mul_of_nonneg_left hP2 (by linarith)) hMP
  have a6 : M * Λ ≤ e * M * P := le_trans (mul_le_mul_of_nonneg_left hP1 (by linarith)) hMP
  nlinarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.ZI
theorem zt_real (n r M Λ : ℝ) (hn1 : 1 ≤ n) (hr0 : 0 ≤ r) (hrl : r ≤ Λ) (hΛ1 : 1 ≤ Λ)
    (h4n : 4 * n ^ 2 ≤ M) : ((2 * n + 1) + r) ^ 2 ≤ 8 * M * Λ ^ 2 := by
  have h1 : (2 * n + 1) ^ 2 ≤ 3 * M := by nlinarith
  have hL2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
  have hM : 0 ≤ M := by nlinarith
  have h2 : M ≤ M * Λ ^ 2 := by nlinarith
  have hM1 : 1 ≤ M := by nlinarith
  have h3 : Λ ^ 2 ≤ M * Λ ^ 2 := by nlinarith
  have h4 : r ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hr0 hrl 2
  have h5 : ((2 * n + 1) + r) ^ 2 ≤ 2 * (2 * n + 1) ^ 2 + 2 * r ^ 2 := by
    nlinarith [sq_nonneg ((2 * n + 1) - r)]
  linarith
theorem m_real (n M : ℝ) (hn1 : 1 ≤ n) (h4n : 4 * n ^ 2 ≤ M) :
    (n + 1) ^ 2 ≤ 3 * M ∧ n + 1 ≤ 3 * M ∧ (2 * n + 1) ^ 2 ≤ 3 * M ∧ 2 * n + 1 ≤ 3 * M ∧
      (n + 1) ^ 2 ≤ M ∧ n ≤ M ∧ 1 ≤ M := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem final_real (e M L0 k topc : ℝ) (he1 : 1 ≤ e) (hM1 : 1 ≤ M) (hL1 : 1 ≤ L0)
    (htop : topc ≤ 1300000000000 * e * M * (50 * L0) ^ 4) (hk : k ≤ 100000 * (M + 3 * (50 * L0))) :
    k + topc + 1 ≤ 10 ^ 20 * e * M * L0 ^ 5 := by
  have hL4 : 1 ≤ L0 ^ 4 := one_le_pow₀ hL1
  have h45 : L0 ^ 4 ≤ L0 ^ 5 := by nlinarith
  have hL5 : 1 ≤ L0 ^ 5 := by linarith
  have h15 : L0 ≤ L0 ^ 5 := by nlinarith
  have heM : 1 ≤ e * M := by nlinarith
  have eq4 : (50 * L0) ^ 4 = 6250000 * L0 ^ 4 := by ring
  rw [eq4] at htop
  have a0 : e * M * L0 ^ 4 ≤ e * M * L0 ^ 5 := mul_le_mul_of_nonneg_left h45 (by linarith)
  have a1 : M ≤ e * M * L0 ^ 5 := by
    have : M * 1 ≤ e * M * L0 ^ 5 := by
      have := mul_le_mul heM hL5 zero_le_one (by linarith)
      nlinarith
    linarith
  have a2 : L0 ≤ e * M * L0 ^ 5 := by
    have := mul_le_mul heM h15 (by linarith) (by linarith)
    linarith
  have a3 : 1 ≤ e * M * L0 ^ 5 := by nlinarith
  nlinarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.ZI
theorem one_le_log6 : 1 ≤ Real.log 6 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith
theorem log_pow_mul (k x : ℕ) (hx : 1 ≤ x) :
    Real.log ((2 ^ k * x : ℕ) : ℝ) ≤ k * 0.6931471808 + Real.log x := by
  push_cast
  rw [Real.log_mul (by positivity) (by exact_mod_cast (show x ≠ 0 by omega)), Real.log_pow]
  have := Real.log_two_lt_d9
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith
theorem main_params (n E K : ℕ) (hn : 3 ≤ n) (hE : 1 ≤ E) (hK : 1 ≤ K) :
    let L0 := Real.log (2 * (n : ℝ) * E * K)
    1 ≤ L0 ∧ ((Nat.log 4 (2 ^ 28 * E) + 1 : ℕ) : ℝ) + 1 ≤ 50 * L0 ∧
      ((Nat.log 2 (2 ^ 29 * E) + 1 : ℕ) : ℝ) + 1 ≤ 50 * L0 ∧
      (aOf K : ℝ) + 1 ≤ 50 * L0 ∧ ((3 * aOf K + 3 : ℕ) : ℝ) + 1 ≤ 50 * L0 := by
  intro L0
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hEr : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h6 : (6 : ℝ) ≤ 2 * (n : ℝ) * E * K := by
    have : (1 : ℝ) ≤ E * K := by nlinarith
    nlinarith
  have hL1 : 1 ≤ L0 := le_trans one_le_log6 (Real.log_le_log (by norm_num) h6)
  have hlE : Real.log E ≤ L0 := by
    apply Real.log_le_log (by linarith)
    have : (1 : ℝ) ≤ 2 * n * K := by nlinarith
    nlinarith
  have hl2K : Real.log ((2 * K : ℕ) : ℝ) ≤ L0 := by
    apply Real.log_le_log (by positivity)
    push_cast
    have : (1 : ℝ) ≤ n * E := by nlinarith
    nlinarith
  have hr : (Nat.log 4 (2 ^ 28 * E) : ℝ) ≤ 2 * (28 * 0.6931471808 + Real.log E) := by
    have h := natlog_le 4 (2 ^ 28 * E) (by norm_num) (by have := Nat.one_le_two_pow (n := 28); nlinarith)
    have h2 := log_pow_mul 28 E hE
    push_cast at h2
    push_cast at h
    linarith
  have hd : (Nat.log 2 (2 ^ 29 * E) : ℝ) ≤ 2 * (29 * 0.6931471808 + Real.log E) := by
    have h := natlog_le 2 (2 ^ 29 * E) (by norm_num) (by have := Nat.one_le_two_pow (n := 29); nlinarith)
    have h2 := log_pow_mul 29 E hE
    push_cast at h2
    push_cast at h
    linarith
  have hA : (aOf K : ℝ) ≤ 2 * L0 + 1 := by
    have h := natlog_le 4 (2 * K) (by norm_num) (by omega)
    unfold aOf; push_cast
    linarith
  refine ⟨hL1, ?_, ?_, ?_, ?_⟩
  · push_cast; nlinarith
  · push_cast; nlinarith
  · linarith
  · push_cast; linarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem ampCost_nonneg (ly : Lay) (T : ℕ → ℝ) (hT : ∀ x, 0 ≤ T x) (m : ℕ) : 0 ≤ ampCost ly T m := by
  unfold ampCost; have := hT m; positivity
theorem mainProb (ε κ : ℝ) (n : ℕ) (I : InversionOracle F) (hε : 0 < ε) (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2)
    (hn : 3 ≤ n) (hIn : ε ≤ inverterSuccess I n) (hI2n : ε ≤ inverterSuccess I (2 * n))
    (X Y : Matrix (Fin n) (Fin n) F) :
    1 - κ ≤ (topDist (ampOracle I (mainLay n ⌈1 / ε⌉₊ ⌈1 / κ⌉₊).s (mainLay n ⌈1 / ε⌉₊ ⌈1 / κ⌉₊).r
      (mainLay n ⌈1 / ε⌉₊ ⌈1 / κ⌉₊).d) n 1800 20 (3 * aOf ⌈1 / κ⌉₊ + 3) (aOf ⌈1 / κ⌉₊) X Y
      (X * Y)).toReal := by
  obtain ⟨hs, hr, hd⟩ := amp_params F ε hε
  have h1 := amp_success I n ε (1 / 10 ^ 6) _ _ _ hε (by norm_num) (by norm_num) hs hr hd hIn
  have h2 := amp_success I (2 * n) ε (1 / 10 ^ 6) _ _ _ hε (by norm_num) (by norm_num) hs hr hd hI2n
  have h := top_success _ n hn h1 h2 (aOf ⌈1 / κ⌉₊) (3 * aOf ⌈1 / κ⌉₊ + 3) X Y
  have hk := kappa_bound κ hκ hκ2
  simp only [mainLay]
  linarith
theorem mainTime (ε κ : ℝ) (n : ℕ) (T : ℕ → NNReal) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ)
    (hn : 3 ≤ n) (hTmono : T n ≤ T (2 * n)) (hT2n : (2 * (n : NNReal)) ^ 2 ≤ T (2 * n)) (k : ℕ)
    (hk : (k : ℝ) ≤ 100000 * ((n : ℝ) + (mainLay n ⌈1 / ε⌉₊ ⌈1 / κ⌉₊).r +
      (mainLay n ⌈1 / ε⌉₊ ⌈1 / κ⌉₊).d + aOf ⌈1 / κ⌉₊ + 1)) :
    (k : ℝ) + topCost (mainLay n ⌈1 / ε⌉₊ ⌈1 / κ⌉₊)
        (ampCost (mainLay n ⌈1 / ε⌉₊ ⌈1 / κ⌉₊) fun m => (T m : ℝ)) + 1 ≤
      10 ^ 20 * ε⁻¹ * (T (2 * n) : ℝ) *
        (Real.log (2 * (n : ℝ) * (⌈1 / ε⌉₊ : ℕ) * (⌈1 / κ⌉₊ : ℕ))) ^ 5 := by
  set E := ⌈1 / ε⌉₊ with hE
  set K := ⌈1 / κ⌉₊ with hK
  have hE1 : 1 ≤ E := by
    rw [hE, Nat.one_le_ceil_iff]; positivity
  have hK1 : 1 ≤ K := by
    rw [hK, Nat.one_le_ceil_iff]; positivity
  obtain ⟨hL1, hr, hd, hA, hF⟩ := main_params n E K hn hE1 hK1
  have he1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hEe : (E : ℝ) ≤ 2 * ε⁻¹ := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    rw [← hE, one_div] at h1
    linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h4n : 4 * (n : ℝ) ^ 2 ≤ (T (2 * n) : ℝ) := by
    have := NNReal.coe_le_coe.mpr hT2n
    push_cast at this
    nlinarith
  obtain ⟨m1, m2, m3, m4, m5, m6, hM1⟩ := m_real (n : ℝ) _ hnr h4n
  have hTn : (T n : ℝ) ≤ T (2 * n) := NNReal.coe_le_coe.mpr hTmono
  generalize hM : ((T (2 * n) : NNReal) : ℝ) = M at *
  generalize hL : Real.log (2 * (n : ℝ) * (E : ℕ) * (K : ℕ)) = L0 at *
  generalize hee : ε⁻¹ = e at *
  set ly := mainLay n E K with hly
  have hS : ((ly.s : ℕ) : ℝ) + 1 ≤ 242 * e := by
    simp only [hly, mainLay]; push_cast; linarith
  have hr0 : (0 : ℝ) ≤ ly.r := Nat.cast_nonneg _
  have hZ : (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2 ≤ 8 * M * (50 * L0) ^ 2 := by
    have : ((2 * ly.n + ly.r : ℕ) : ℝ) + 1 = (2 * (n : ℝ) + 1) + (ly.r : ℝ) := by
      simp only [hly, mainLay]; push_cast; ring
    rw [this]
    exact zt_real n ly.r M (50 * L0) hnr hr0 (by simp only [hly, mainLay] at hr ⊢; push_cast at hr ⊢; linarith)
      (by linarith) h4n
  have hcost : ∀ m : ℕ, m = n ∨ m = 2 * n →
      ampCost ly (fun m => (T m : ℝ)) m ≤ 25000000 * e * M * (50 * L0) ^ 3 := by
    intro m hm
    have hm1 : ((m : ℝ) + 1) ^ 2 ≤ 3 * M := by
      rcases hm with rfl | rfl
      · exact m1
      · push_cast; exact m3
    have hm2 : (m : ℝ) + 1 ≤ 3 * M := by
      rcases hm with rfl | rfl
      · exact m2
      · push_cast; exact m4
    have hTm : (T m : ℝ) ≤ M := by
      rcases hm with rfl | rfl
      · exact hTn
      · rw [← hM]
    exact amp_real e M (50 * L0) _ _ _ _ _ _ he1 hM1 (by linarith) hS (by positivity) hr
      (by positivity) hd (by positivity) hm1 hm2 (by positivity) hTm (T m).2 hZ
  have htop := top_real e M (50 * L0) (ampCost ly (fun m => (T m : ℝ)) ly.n)
    (ampCost ly (fun m => (T m : ℝ)) (2 * ly.n)) ((aOf K : ℝ) + 1) (((3 * aOf K + 3 : ℕ) : ℝ) + 1)
    (((n : ℝ) + 1) ^ 2) ((((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2) he1 hM1 (by linarith)
    (hcost _ (Or.inl rfl)) (hcost _ (Or.inr rfl))
    (ampCost_nonneg _ _ (fun m => (T m).2) _) (ampCost_nonneg _ _ (fun m => (T m).2) _)
    hA (by positivity) hF (by positivity) m5 (by positivity) hZ
  have heq : topCost ly (ampCost ly fun m => (T m : ℝ)) =
      ((aOf K : ℝ) + 1) * (4 * 1801 * (4 * ampCost ly (fun m => (T m : ℝ)) ly.n +
        2 * ampCost ly (fun m => (T m : ℝ)) (2 * ly.n) + 100000 * 21 * (((n : ℝ) + 1) ^ 2)) +
        100000 * (((3 * aOf K + 3 : ℕ) : ℝ) + 1) * (((n : ℝ) + 1) ^ 2)) +
      100000 * ((((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2) := by
    simp only [topCost, hly, mainLay]; push_cast; ring
  rw [← heq] at htop
  have hkk : (k : ℝ) ≤ 100000 * (M + 3 * (50 * L0)) := by
    have h2 : ((mainLay n E K).r : ℝ) ≤ 50 * L0 := by
      simp only [mainLay] at hr ⊢; push_cast at hr ⊢; linarith
    have h3 : ((mainLay n E K).d : ℝ) ≤ 50 * L0 := by
      simp only [mainLay] at hd ⊢; push_cast at hd ⊢; linarith
    have h4 : (aOf K : ℝ) + 1 ≤ 50 * L0 := hA
    linarith
  exact final_real e M L0 k _ he1 hM1 hL1 htop hkk
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
theorem p21_real (Q L0 A1 F1 N1 Z2 k tn t2n : ℝ) (hQ : 1 ≤ Q) (hL1 : 1 ≤ L0)
    (hA : A1 ≤ 50 * L0) (hA0 : 0 ≤ A1) (hF : F1 ≤ 50 * L0) (hF0 : 0 ≤ F1)
    (hN : N1 ≤ 4 * Q) (hN0 : 0 ≤ N1) (ht : 4 * tn + 2 * t2n ≤ 4 * Q) (htn : 0 ≤ tn) (ht2n : 0 ≤ t2n)
    (hZ : Z2 ≤ 9 * Q) (hk : k ≤ 100000 * (Q + 50 * L0)) :
    k + (A1 * (4 * 1801 * (4 * tn + 2 * t2n + 100000 * 21 * N1) + 100000 * F1 * N1) + 100000 * Z2) + 1
      ≤ 10 ^ 13 * L0 ^ 2 * Q := by
  have h1 : A1 * (4 * 1801 * (4 * tn + 2 * t2n + 100000 * 21 * N1) + 100000 * F1 * N1) ≤
      (50 * L0) * (4 * 1801 * (4 * Q + 100000 * 21 * (4 * Q)) + 100000 * (50 * L0) * (4 * Q)) := by
    gcongr
  have hL2 : L0 ≤ L0 ^ 2 := by nlinarith
  have hL21 : 1 ≤ L0 ^ 2 := by nlinarith
  have hQL : Q ≤ L0 ^ 2 * Q := by nlinarith
  have hLQ : L0 * Q ≤ L0 ^ 2 * Q := by nlinarith
  have hLQ' : L0 ≤ L0 ^ 2 * Q := by nlinarith
  have e : (50 * L0) * (4 * 1801 * (4 * Q + 100000 * 21 * (4 * Q)) + 100000 * (50 * L0) * (4 * Q)) =
      3025681440800 * (L0 * Q) + 1000000000 * (L0 ^ 2 * Q) := by ring
  nlinarith
end ZamirInversion581.Mult.ZI
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
theorem p21Time (κ : ℝ) (n : ℕ) (T : ℕ → NNReal) (hκ : 0 < κ) (hn : 3 ≤ n) (k : ℕ)
    (hk : (k : ℝ) ≤ 100000 * ((n : ℝ) + aOf ⌈1 / κ⌉₊ + 1)) :
    (k : ℝ) + topCost (lay21 n ⌈1 / κ⌉₊) (fun m => (T m : ℝ)) + 1 ≤
      10 ^ 13 * (Real.log (2 * (n : ℝ) * (⌈1 / κ⌉₊ : ℕ))) ^ 2 *
        ((T n : ℝ) + (T (2 * n) : ℝ) + (n : ℝ) ^ 2) := by
  set K := ⌈1 / κ⌉₊ with hK
  have hK1 : 1 ≤ K := by
    rw [hK, Nat.one_le_ceil_iff]; positivity
  obtain ⟨hL1, -, -, hA, hF⟩ := main_params n 1 K hn le_rfl hK1
  have eL : Real.log (2 * (n : ℝ) * ((1 : ℕ) : ℝ) * (K : ℝ)) = Real.log (2 * (n : ℝ) * (K : ℕ)) := by
    push_cast; ring_nf
  rw [eL] at hL1 hA hF
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have htn : (0 : ℝ) ≤ T n := (T n).2
  have ht2n : (0 : ℝ) ≤ T (2 * n) := (T (2 * n)).2
  generalize Real.log (2 * (n : ℝ) * (K : ℕ)) = L0 at *
  have heq : topCost (lay21 n K) (fun m => (T m : ℝ)) =
      ((aOf K : ℝ) + 1) * (4 * 1801 * (4 * (T n : ℝ) + 2 * (T (2 * n) : ℝ) + 100000 * 21 * (((n : ℝ) + 1) ^ 2)) +
        100000 * (((3 * aOf K + 3 : ℕ) : ℝ) + 1) * (((n : ℝ) + 1) ^ 2)) +
      100000 * ((2 * (n : ℝ) + 1) ^ 2) := by
    simp only [topCost, lay21]; push_cast; ring
  rw [heq]
  exact p21_real ((T n : ℝ) + (T (2 * n) : ℝ) + (n : ℝ) ^ 2) L0 _ _ _ _ k _ _ (by nlinarith) hL1 hA
    (by positivity) hF (by positivity) (by nlinarith) (by positivity) (by nlinarith) htn ht2n
    (by nlinarith) (by nlinarith)
set_option maxRecDepth 100000 in
theorem p21_thm :
    ∃ (c : ℝ) (a : ℕ), 0 < c ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∃ P : Program F,
          ∀ (n : ℕ) (κ : ℝ) (I : InversionOracle F) (T : ℕ → NNReal),
            3 ≤ n → 0 < κ → κ ≤ 1 / 2 →
            1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I n →
            1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I (2 * n) →
            ∀ B C : Matrix (Fin n) (Fin n) F,
              let K : ℕ := ⌈1 / κ⌉₊
              ∃ N : ℕ,
                AllRunsHaltWithin n I P (multInput n [n, K] B C) N T
                  (c * (Real.log (2 * (n : ℝ) * (K : ℝ))) ^ a *
                    ((T n : ℝ) + (T (2 * n) : ℝ) + (n : ℝ) ^ 2)) ∧
                1 - κ ≤ outputProb n I P (multInput n [n, K] B C) N (B * C) := by
  refine ⟨10 ^ 13, 2, by norm_num, ?_⟩
  intro F _ _ _
  refine ⟨mkProg (Stmt.seq prol21 (topB qInv)) (rB gOut), ?_⟩
  intro n κ I T hn hκ hκ2 h₁ h₂ B C K
  set σ0 := multInput n [n, K] B C with hσ0
  set ly := lay21 n K with hly
  have h0 : (cfgSt σ0).ireg 0 = n := by simp [hσ0, cfgSt, multInput, initConfig]
  have h1 : (cfgSt σ0).ireg 1 = K := by simp [hσ0, cfgSt, multInput, initConfig]
  obtain ⟨k, hk, hprol⟩ := prol21_spec I (cfgSt σ0) n K h0 h1
    (cfgSt_constZero [n, K] _ (by simp)) (cfgSt_TZ [n, K] _ (by simp))
  have hinv0 := qInv_spec I ly (fun _ => 0)
  obtain ⟨N, hN1, hN2⟩ := assemble n I prol21 (topB qInv) (rB gOut) σ0 rfl rfl ly k prol21_wf
    (topB_wf _ _ _ _ _ _ hinv0) hprol (topB_okC _ _ _ _ _ _ hinv0)
    (fun T' => topCost ly (fun m => T' m))
    (fun T' hT' => topB_tub _ _ _ _ _ _ (qInv_spec I ly T') hT')
  refine ⟨N, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨hs, ht⟩ := hN1 T σ hσ
    refine ⟨hs, le_trans ht ?_⟩
    have h00 : totalTime T σ0 = 0 := by simp [hσ0, totalTime, multInput, initConfig]
    rw [h00, zero_add]
    exact p21Time κ n T hκ hn k hk
  · rw [hN2 (B * C)]
    have hout := mult_out I I ly (by simp [hly, lay21]; omega) [n, K]
      (by simp) B C k (fun _ => 0) qInv _ hinv0
    rw [show (PMF.map (fun a => readMat n a.mem (a.ireg (rB gOut)))
        (evalA I (topB qInv) (setC ly (cfgSt σ0) k).toAS)) = _ from hout]
    have hp := top_success I n hn h₁ h₂ (aOf ⌈1 / κ⌉₊) (3 * aOf ⌈1 / κ⌉₊ + 3) B C
    have hkb := kappa_bound κ hκ hκ2
    have e1 : ly.L = 1800 := rfl
    have e2 : ly.dO = 20 := rfl
    have e3 : ly.dF = 3 * aOf ⌈1 / κ⌉₊ + 3 := rfl
    have e4 : ly.A = aOf ⌈1 / κ⌉₊ := rfl
    rw [e1, e2, e3, e4]
    exact le_trans (by linarith [hkb]) hp
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
set_option maxRecDepth 100000 in
theorem main_thm :
    ∃ (c : ℝ) (a : ℕ), 0 < c ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∃ P : Program F,
          ∀ (ε κ : ℝ) (n : ℕ) (I : InversionOracle F) (T : ℕ → NNReal),
            0 < ε → 0 < κ → κ ≤ 1 / 2 → 3 ≤ n →
            (n : NNReal) ^ 2 ≤ T n → T n ≤ T (2 * n) → (2 * (n : NNReal)) ^ 2 ≤ T (2 * n) →
            ε ≤ inverterSuccess I n →
            ε ≤ inverterSuccess I (2 * n) →
            ∀ B C : Matrix (Fin n) (Fin n) F,
              let E : ℕ := ⌈1 / ε⌉₊
              let K : ℕ := ⌈1 / κ⌉₊
              ∃ N : ℕ,
                AllRunsHaltWithin n I P (multInput n [n, E, K] B C) N T
                  (c * ε⁻¹ * (T (2 * n) : ℝ) *
                    (Real.log (2 * (n : ℝ) * (E : ℝ) * (K : ℝ))) ^ a) ∧
                1 - κ ≤ outputProb n I P (multInput n [n, E, K] B C) N (B * C) := by
  refine ⟨10 ^ 20, 5, by norm_num, ?_⟩
  intro F _ _ _
  refine ⟨mkProg (Stmt.seq prolMain (topB ampB)) (rB gOut), ?_⟩
  intro ε κ n I T hε hκ hκ2 hn _hTn hTmono hT2n hIn hI2n B C
  intro E K
  have hε1 : ε ≤ 1 := le_trans hIn (inverterSuccess_le_one I n)
  set σ0 := multInput n [n, E, K] B C with hσ0
  set ly := mainLay n E K with hly
  have h0 : (cfgSt σ0).ireg 0 = n := by simp [hσ0, cfgSt, multInput, initConfig]
  have h1 : (cfgSt σ0).ireg 1 = E := by simp [hσ0, cfgSt, multInput, initConfig]
  have h2 : (cfgSt σ0).ireg 2 = K := by simp [hσ0, cfgSt, multInput, initConfig]
  obtain ⟨k, hk, hprol⟩ := prolMain_spec I (cfgSt σ0) n E K h0 h1 h2
    (cfgSt_constZero [n, E, K] _ (by simp)) (cfgSt_TZ [n, E, K] _ (by simp))
  have hinvT : ∀ T' : ℕ → ℝ, (∀ x, 0 ≤ T' x) →
      InvSpec I (ampOracle I ly.s ly.r ly.d) ly T' ampB (ampCost ly T') :=
    fun T' hT' => ampB_spec I ly T' hT'
  have hinv0 := hinvT (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨N, hN1, hN2⟩ := assemble n I prolMain (topB ampB) (rB gOut) σ0 rfl rfl ly k prolMain_wf
    (topB_wf _ _ _ _ _ _ hinv0) hprol (topB_okC _ _ _ _ _ _ hinv0)
    (fun T' => topCost ly (ampCost ly T'))
    (fun T' hT' => topB_tub _ _ _ _ _ _ (hinvT T' hT') (ampCost_nonneg ly T' hT'))
  refine ⟨N, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨hs, ht⟩ := hN1 T σ hσ
    refine ⟨hs, le_trans ht ?_⟩
    have h00 : totalTime T σ0 = 0 := by simp [hσ0, totalTime, multInput, initConfig]
    rw [h00, zero_add]
    exact mainTime ε κ n T hε hε1 hκ hn hTmono hT2n k hk
  · rw [hN2 (B * C)]
    have hout := mult_out I (ampOracle I ly.s ly.r ly.d) ly (by simp [hly, mainLay]; omega) [n, E, K]
      (by simp) B C k (fun _ => 0) ampB _ hinv0
    rw [show (PMF.map (fun a => readMat n a.mem (a.ireg (rB gOut)))
        (evalA I (topB ampB) (setC ly (cfgSt σ0) k).toAS)) = _ from hout]
    have hp := mainProb ε κ n I hε hκ hκ2 hn hIn hI2n B C
    have e1 : ly.L = 1800 := rfl
    have e2 : ly.dO = 20 := rfl
    have e3 : ly.dF = 3 * aOf ⌈1 / κ⌉₊ + 3 := rfl
    have e4 : ly.A = aOf ⌈1 / κ⌉₊ := rfl
    have e5 : ly.n = n := rfl
    rw [e1, e2, e3, e4]
    exact hp
end ZamirInversion581.Mult.ZI
end


