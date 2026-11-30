-- Prove2me | Definitions.hex_2f.hex_05.Def_LinearSetReconciliation327_Main_ZR_AsmD
-- name    : LinearSetReconciliation327_Main_ZR_AsmD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:38:35.999612+00:00
-- url     : https://prove2.me/theorems/2f05805f-f24e-5132-b9fc-376d0481e90c
-- title:
--   Theorem 6.5 library chunk AsmD
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_94.hex_02.Def_LinearSetReconciliation327_Main_Top65
import Definitions.hex_af.hex_3b.Def_LinearSetReconciliation327_Main_ZR_AsmA

set_option maxHeartbeats 4000000

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
def emptySpec : TableSpec := ⟨[], [], by simp⟩
theorem m01_wordsOf_le {W M : ℕ} (hW : 1 ≤ W) : wordsOf W M ≤ M := by
  unfold wordsOf
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : M ≤ W * M := Nat.le_mul_of_pos_left M (by omega)
  omega
theorem m01_lam_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 1 ≤ ⌈lg (1 / ε)⌉₊ := by
  have h2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h1 : (1 : ℝ) ≤ lg (1 / ε) := by
    have := lg_mono (by norm_num : (0 : ℝ) < 2) h2
    rw [lg_two] at this
    exact this
  have h0 : (0 : ℝ) < lg (1 / ε) := by linarith
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [Nat.ceil_eq_zero] at h
    linarith)
theorem m01_L_nonneg (n d : ℕ) : 0 ≤ L n d := by
  unfold L
  apply lg_nonneg
  have h : 1 ≤ ∑ a ∈ range (d + 1), n.choose a := by
    have := Finset.single_le_sum (f := fun a => n.choose a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos d))
    simpa using this
  exact_mod_cast h
theorem m01_lg_add_two_le {n : ℕ} (hn : 2 ≤ n) : lg ((n : ℝ) + 2) ≤ 2 * lg (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : lg ((n : ℝ) + 2) ≤ lg (2 * (n : ℝ)) := lg_mono (by linarith) (by linarith)
  rw [lg_mul (by norm_num) (by linarith), lg_two] at h1
  have := one_le_lg hn
  linarith
theorem m01_lg_sq_le_exp {n : ℕ} (hn : 2 ≤ n) :
    lg (n : ℝ) ^ 2 ≤ 3 * Real.exp (lg (lg (n : ℝ)) ^ 2) := by
  set y : ℝ := lg (lg (n : ℝ)) with hy
  have hy0 : 0 ≤ y := lg_lg_nonneg hn
  have hln : (0 : ℝ) < lg (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_lg hn)
  have h2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hloglg : y * Real.log 2 = Real.log (lg (n : ℝ)) := by
    have hEq : lg (lg (n : ℝ)) = Real.log (lg (n : ℝ)) / Real.log 2 := rfl
    rw [hy, hEq]
    exact div_mul_cancel₀ (Real.log (lg (n : ℝ))) h2ne
  have hexp : lg (n : ℝ) = Real.exp (y * Real.log 2) := by
    rw [hloglg, Real.exp_log hln]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : lg (n : ℝ) ^ 2 = Real.exp (y * Real.log 2 + y * Real.log 2) := by
    rw [Real.exp_add, ← hexp, sq]
  have hle : Real.exp (y * Real.log 2 + y * Real.log 2) ≤ Real.exp (1 + y ^ 2) := by
    apply Real.exp_le_exp.2
    have : y * Real.log 2 ≤ y := by nlinarith
    nlinarith [sq_nonneg (y - 1)]
  have he : Real.exp (1 + y ^ 2) = Real.exp 1 * Real.exp (y ^ 2) := Real.exp_add _ _
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hpos : 0 < Real.exp (y ^ 2) := Real.exp_pos _
  rw [hsq]
  calc Real.exp (y * Real.log 2 + y * Real.log 2) ≤ Real.exp (1 + y ^ 2) := hle
    _ = Real.exp 1 * Real.exp (y ^ 2) := he
    _ ≤ 3 * Real.exp (y ^ 2) := mul_le_mul_of_nonneg_right he3 hpos.le
theorem m01_exp_le {C u : ℝ} (hC : 1 ≤ C) :
    Real.exp (u ^ 2) ≤ Real.exp (C * u ^ 2) := by
  apply Real.exp_le_exp.2
  have := sq_nonneg u
  nlinarith
theorem m01_one_le_exp {C u : ℝ} (hC : 0 ≤ C) : 1 ≤ Real.exp (C * u ^ 2) := by
  have := Real.one_le_exp (mul_nonneg hC (sq_nonneg u))
  exact this
def det0 (n W : ℕ) : ℕ → ℕ := fun a =>
  [0, n, 0, 0, 0, 0, wordsOf W n + 2, wordsOf W n + 2 + 4096, 0, n, 0, 0, 0, 0, 0, W, 0,
    wordsOf W n + 2 + 128].getD a 0
theorem m0_arith {n c : ℕ} (hn : 2 ≤ n) (hQ : n ≤ 2 ^ c) :
    wordsOf (c + 30) n + 2 + 4096 + 2 ^ 20 * (n + 2) < 2 ^ (c + 30) ∧ n < 2 ^ (c + 30) ∧
      wordsOf (c + 30) n + 2 + 1 < 2 ^ (c + 30) := by
  have hw := m01_wordsOf_le (W := c + 30) (M := n) (by omega)
  have h2 : 2 ^ (c + 30) = 2 ^ c * 1073741824 := by rw [pow_add]; norm_num
  rw [h2]
  have h3 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [h3]
  omega
theorem m0_M0OK {n W : ℕ} (r : emptySpec.Seed) (hW : 8 ≤ W)
    (h1 : wordsOf W n + 2 + 4096 + 2 ^ 20 * (n + 2) < 2 ^ W) (h2 : n < 2 ^ W) :
    M0OK (emptySpec.env W (det0 n W) r) n where
  mode := rfl
  hn := rfl
  hM := rfl
  hTW := rfl
  hcfg := rfl
  W_ge := hW
  payload := ⟨le_refl _, h2⟩
  work := le_refl _
  pool := h1
theorem m0_time {K : ℕ} {c : ℕ} {n d : ℕ} {e : ℝ} (hd : 1 ≤ d) (hnd : n ≤ 2 * d) (he : 1 ≤ e)
    (hc : c ≤ K * (n + 1)) :
    (c : ℝ) + 64 ≤ (3 * (K : ℝ) + 64) * (d : ℝ) * e := by
  have h1 : ((c : ℕ) : ℝ) ≤ (K : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hc
  have h2 : (n : ℝ) + 1 ≤ 3 * (d : ℝ) := by
    have : n + 1 ≤ 3 * d := by omega
    exact_mod_cast this
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h3 : (c : ℝ) + 64 ≤ (3 * (K : ℝ) + 64) * (d : ℝ) := by nlinarith
  have h4 : (0 : ℝ) ≤ (3 * (K : ℝ) + 64) * (d : ℝ) := by positivity
  nlinarith
theorem mode0_concl (G : EmuGen) (hG : EmuOK G) (progs : List Program) (t0 t1 t2 d0 d1 d2 : St)
    (htog : Tog0Spec G progs t0) (hdec : Dec0Spec G progs d0) :
    ∃ (cW Cl Cu Cd : ℝ) (pl pu : ℕ), 0 < cW ∧ 0 ≤ Cl ∧ 0 < Cu ∧ 0 < Cd ∧
      ∀ (n d : ℕ) (ε : ℝ), 2 ≤ d → d ≤ n → 0 < ε → ε ≤ 1 / 2 → n ≤ 2 * d →
        Concl (upProg G progs t0 t1 t2) (decProg G progs d0 d1 d2) cW Cl Cu Cd pl pu n d ε := by
  obtain ⟨Kt, htog⟩ := htog
  obtain ⟨Kd, hdec⟩ := hdec
  refine ⟨32, 1, (Kt : ℝ) + 64, 3 * (Kd : ℝ) + 64, 0, 0, by norm_num, by norm_num,
    by positivity, by positivity, ?_⟩
  intro n d ε hd2 hdn hε hε2 hnd
  unfold Concl
  intro lam
  have hn2 : 2 ≤ n := le_trans hd2 hdn
  obtain ⟨c, hcdef⟩ : ∃ c, c = Nat.clog 2 n := ⟨_, rfl⟩
  have hQ : n ≤ 2 ^ c := hcdef ▸ Nat.le_pow_clog (by norm_num) n
  obtain ⟨hpool, hnW, hVBW⟩ := m0_arith hn2 hQ
  obtain ⟨W, hWdef⟩ : ∃ W, W = c + 30 := ⟨_, rfl⟩
  rw [← hWdef] at hpool hnW hVBW
  have hW8 : 8 ≤ W := by omega
  have hwn := m01_wordsOf_le (W := W) (M := n) (by omega)
  have hlg1 : (1 : ℝ) ≤ lg (n : ℝ) := one_le_lg hn2
  have hM0 : ∀ r : emptySpec.Seed, M0OK (emptySpec.env W (det0 n W) r) n :=
    fun r => m0_M0OK r hW8 hpool hnW
  have hexp1 : (1 : ℝ) ≤ Real.exp ((3 * (Kd : ℝ) + 64) * lg (lg (n : ℝ)) ^ 2) :=
    m01_one_le_exp (C := 3 * (Kd : ℝ) + 64) (u := lg (lg (n : ℝ))) (by positivity)
  refine ⟨W, n, emptySpec, det0 n W, fun _ => LinearMap.id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    refine ⟨by omega, by omega, ?_⟩
    have hc := comp_clog_two_le_lg_add_one hn2
    rw [← hcdef] at hc
    rw [hWdef]
    push_cast
    linarith
  · 
    refine ⟨by simp [emptySpec], by simp [emptySpec], by simp [emptySpec], by simp [emptySpec]⟩
  · 
    exact le_trans hwn hnW.le
  · 
    have h := direct_storage_le n d (by omega) hnd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hlam : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg _
    simp only [pow_zero, mul_one, one_mul]
    linarith
  · 
    intro r i
    have hcard : (univ.filter (fun p : Fin n => (LinearMap.id : (Fin n → ZMod 2) →ₗ[ZMod 2] _)
        (Pi.single i 1) p = 1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.id_apply] at ha hb
      have ha' : a = i := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at ha
        exact zero_ne_one ha
      have hb' : b = i := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hb
        exact zero_ne_one hb
      rw [ha', hb']
    have hc' : ((univ.filter (fun p : Fin n => (LinearMap.id : (Fin n → ZMod 2) →ₗ[ZMod 2] _)
        (Pi.single i 1) p = 1)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hK : (0 : ℝ) ≤ Kt := Nat.cast_nonneg _
    simp only [pow_zero, mul_one]
    linarith
  · 
    intro r
    refine asm_toggles hG.1 hW8 (k := 0) (by norm_num) rfl LinearMap.id _ (fun y i => ?_)
    refine wp_mono (htog _ n (hM0 r) y i) ?_
    intro c' m' h
    refine ⟨?_, fun addr ha => h.2 addr ha⟩
    have h1 : (c' : ℝ) ≤ Kt := by exact_mod_cast h.1
    simp only [pow_zero, mul_one]
    linarith
  · 
    intro r y
    refine asm_halts hG.1 hW8 (k := 0) (by norm_num) rfl _ y ?_
    refine wp_mono (hdec _ n (hM0 r) y) ?_
    intro c' m' h
    exact m0_time (by omega) hnd hexp1 h.1
  · 
    intro x _
    refine recovery_bound_of_forall _ (fun r => ?_) hε.le
    have hVB : (emptySpec.env W (det0 n W) r).det dVB % 2 ^ W + 1 < 2 ^ W := by
      show (wordsOf W n + 2) % 2 ^ W + 1 < 2 ^ W
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hVBW
    refine asm_recovers hG.1 hW8 (k := 0) (by norm_num) rfl _ (LinearMap.id x) x hVB
      (show wordsOf W n < 2 ^ W by omega) ?_ ?_
    · refine wp_mono (hdec _ n (hM0 r) (LinearMap.id x)) ?_
      intro c' m' h
      exact m0_time (by omega) hnd hexp1 h.1
    · refine wp_mono (hdec _ n (hM0 r) (LinearMap.id x)) ?_
      intro c' m' h
      exact h.2
def det1 (n d W Wcr R fU fD : ℕ) (crdet : ℕ → ℕ) : ℕ → ℕ := fun a =>
  if a < 32 then
    [1, n, d, 0, 0, 0, wordsOf W R + 2, wordsOf W R + 2 + 4096, d, R, 0, 0, 0, 32, 0, W, 0,
      wordsOf W R + 2 + 128].getD a 0
  else if a < 64 then
    [Wcr, fD, fU, wordsOf Wcr R, 0, R, 64, 0, 0, 0, 0, 2 ^ Wcr + 1,
      2 ^ Wcr + 1 + 2 * wordsOf Wcr R].getD (a - 32) 0
  else crdet (a - 64)
theorem tplAt_det1 (n d W Wcr R fU fD : ℕ) (crdet : ℕ → ℕ) :
    tplAt (det1 n d W Wcr R fU fD crdet) 0 = ⟨Wcr, fD, fU, wordsOf Wcr R, 0, R, 64, 0, 0, 0, 0,
      2 ^ Wcr + 1, 2 ^ Wcr + 1 + 2 * wordsOf Wcr R⟩ := by
  simp only [tplAt, det1, dTpl, tWc, tFuelDec, tFuelUp, tPw, tBo, tMb, tDetBase, tPermOff,
    tPermCnt, tCoeffOff, tCoeffCnt, tVsize, tRS]
  norm_num
theorem det1_block (n d W Wcr R fU fD : ℕ) (crdet : ℕ → ℕ) (a : ℕ) :
    det1 n d W Wcr R fU fD crdet (64 + a) = crdet a := by
  unfold det1
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
def m1D {n R : ℕ} (d Wcr : ℕ) (Hcr : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2))
    (crdet : ℕ → ℕ) : M1 := ⟨n, d, Wcr, R, Hcr, detEnv Wcr crdet⟩
theorem m1_M1OK (progs : List Program) {n R : ℕ} (d W Wcr fU fD : ℕ)
    (Hcr : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)) (crdet : ℕ → ℕ) (r : emptySpec.Seed)
    (htog : TogglesWithin (progs.getD kCup []) (detEnv Wcr crdet) Hcr (fU : ℝ)) :
    M1OK progs (emptySpec.env W (det1 n d W Wcr R fU fD crdet) r) (m1D d Wcr Hcr crdet) where
  mode := rfl
  hn := rfl
  ht := rfl
  hM := rfl
  hTW := rfl
  hcfg := rfl
  tpl := by
    have ht : tplAt (emptySpec.env W (det1 n d W Wcr R fU fD crdet) r).det 0 =
        ⟨Wcr, fD, fU, wordsOf Wcr R, 0, R, 64, 0, 0, 0, 0,
          2 ^ Wcr + 1, 2 ^ Wcr + 1 + 2 * wordsOf Wcr R⟩ := tplAt_det1 n d W Wcr R fU fD crdet
    rw [ht]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro a _
      exact (det1_block n d W Wcr R fU fD crdet a).symm
    · intro k a _ _
      simp [m1D, detEnv]
    · intro k a _ _
      simp [m1D, detEnv]
    · intro k a _ _
      simp [m1D, detEnv]
  tog := by
    have ht : tplAt (emptySpec.env W (det1 n d W Wcr R fU fD crdet) r).det 0 =
        ⟨Wcr, fD, fU, wordsOf Wcr R, 0, R, 64, 0, 0, 0, 0,
          2 ^ Wcr + 1, 2 ^ Wcr + 1 + 2 * wordsOf Wcr R⟩ := tplAt_det1 n d W Wcr R fU fD crdet
    rw [ht]
    exact htog
theorem m1_Room1 {n R : ℕ} (d W Wcr fU fD : ℕ)
    (Hcr : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)) (crdet : ℕ → ℕ) (r : emptySpec.Seed)
    (hW8 : 8 ≤ W) (hWcr : Wcr + 2 ≤ W) (hWcr1 : 1 ≤ Wcr) (hn : n ≤ 2 ^ Wcr)
    (hfD : fD < 2 ^ W) (hfU : fU < 2 ^ W) (hDB : 64 + 2 ^ Wcr < 2 ^ W)
    (hpw : wordsOf Wcr R ≤ 2 ^ Wcr) (hR : R + W ≤ 2 ^ W)
    (hpool : wordsOf W R + 2 + 4096 + 2 ^ 20 * (n + d + (2 ^ Wcr + 1 + 2 * wordsOf Wcr R) + 2)
      < 2 ^ W) :
    Room1 (emptySpec.env W (det1 n d W Wcr R fU fD crdet) r) (m1D d Wcr Hcr crdet) := by
  have ht : tplAt (emptySpec.env W (det1 n d W Wcr R fU fD crdet) r).det 0 =
      ⟨Wcr, fD, fU, wordsOf Wcr R, 0, R, 64, 0, 0, 0, 0,
        2 ^ Wcr + 1, 2 ^ Wcr + 1 + 2 * wordsOf Wcr R⟩ := tplAt_det1 n d W Wcr R fU fD crdet
  have h256 : 256 ≤ 2 ^ W := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW8
  refine ⟨hW8, ⟨hWcr, hWcr1, hn⟩, ?_, ⟨le_refl _, hR⟩, le_refl _, ?_, ?_, hpw⟩
  · rw [ht]
    refine ⟨hfD, hfU, hDB, by show 0 + 0 < 2 ^ W; omega, by show 0 + 0 < 2 ^ W; omega,
      le_refl _, ?_⟩
    show wordsOf Wcr R ≤ 2 ^ Wcr + 1
    omega
  · rw [ht]
    exact hpool
  · show 32 + 16 < 2 ^ W
    omega
theorem m1_arith {n d c m k Wcr R T W : ℕ} (hdn : d ≤ n) (hQ : n ≤ 2 ^ c) (hm : 1 ≤ m)
    (hWcr : Wcr ≤ T) (hWcr1 : 1 ≤ Wcr) (hpw : wordsOf Wcr R ≤ 2 ^ Wcr)
    (hT : T = m * (c + 1)) (hW : W = 4 * T + k + 40) :
    8 ≤ W ∧ Wcr + 2 ≤ W ∧ c ≤ W ∧ 64 + 2 ^ Wcr < 2 ^ W ∧ R + W ≤ 2 ^ W ∧
      wordsOf W R + 3 < 2 ^ W ∧
      wordsOf W R + 2 + 4096 + 2 ^ 20 * (n + d + (2 ^ Wcr + 1 + 2 * wordsOf Wcr R) + 2)
        < 2 ^ W ∧
      k * (2 ^ T) ^ 3 < 2 ^ W ∧ n ≤ 2 ^ T ∧ c + 1 ≤ T ∧ T < 2 ^ T := by
  have hcT : c + 1 ≤ T := by rw [hT]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hTA : T < 2 ^ T := Nat.lt_two_pow_self
  have hnA : n ≤ 2 ^ T := le_trans hQ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hWA : 2 ^ Wcr ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hWcr
  have hAA : 2 ^ T * 2 ^ T ≤ 2 ^ (4 * T) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA3 : (2 ^ T) ^ 3 ≤ 2 ^ (4 * T) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAX : 2 ^ T ≤ 2 ^ (4 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4T : 4 * T < 2 ^ (4 * T) := Nat.lt_two_pow_self
  have hRle : R ≤ Wcr * 2 ^ Wcr := comp_le_mul_of_wordsOf_le (by omega) hpw
  have hR2 : Wcr * 2 ^ Wcr ≤ 2 ^ T * 2 ^ T :=
    Nat.mul_le_mul (le_trans hWcr hTA.le) hWA
  have hwR := m01_wordsOf_le (W := W) (M := R) (by omega)
  have hkY : k < 2 ^ k := Nat.lt_two_pow_self
  have hZ : 2 ^ W = 2 ^ (4 * T) * 2 ^ k * 1099511627776 := by
    rw [hW, pow_add, pow_add]; norm_num
  have hX1 : 1 ≤ 2 ^ (4 * T) := Nat.one_le_two_pow
  have hY1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hPX : 2 ^ (4 * T) ≤ 2 ^ (4 * T) * 2 ^ k := Nat.le_mul_of_pos_right _ (by omega)
  have hPY : 2 ^ k ≤ 2 ^ (4 * T) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have hkA : k * (2 ^ T) ^ 3 < 2 ^ (4 * T) * 2 ^ k := by
    calc k * (2 ^ T) ^ 3 ≤ k * 2 ^ (4 * T) := Nat.mul_le_mul_left _ hA3
      _ < 2 ^ k * 2 ^ (4 * T) := mul_lt_mul_of_pos_right hkY (by omega)
      _ = 2 ^ (4 * T) * 2 ^ k := Nat.mul_comm _ _
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [h20, hZ]
  generalize 2 ^ (4 * T) * 2 ^ k = P at hPX hPY hkA ⊢
  generalize 2 ^ (4 * T) = X at hAA hA3 hAX h4T hX1 hPX
  generalize 2 ^ T * 2 ^ T = AA at hAA hR2
  generalize (2 ^ T) ^ 3 = A3 at hA3 hkA ⊢
  generalize 2 ^ T = A at hTA hnA hWA hAX hR2 ⊢
  generalize 2 ^ Wcr = V at hWA hpw hR2 hRle ⊢
  generalize Wcr * V = WV at hRle hR2
  generalize 2 ^ k = Y at hkY hY1 hPY hkA
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    hnA, hcT, hTA⟩
theorem m1_lg_le_clog {n : ℕ} (hn : 2 ≤ n) :
    lg ((n : ℝ) + 2) ≤ (Nat.clog 2 n : ℝ) + 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : lg ((n : ℝ) + 2) ≤ lg (2 * (n : ℝ)) := lg_mono (by linarith) (by linarith)
  rw [lg_mul (by norm_num) (by linarith), lg_two] at h1
  have h2 := comp_ceil_lg_le_clog (m := n) (by omega)
  have h3 : lg (n : ℝ) ≤ (⌈lg (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : (⌈lg (n : ℝ)⌉₊ : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast h2
  linarith
theorem m1_fuels {n d k A : ℕ} {K23 : ℝ} (hK : 0 < K23) (hk : K23 ≤ k) (hdn : d ≤ n)
    (hnA : n ≤ A) (hlg : lg ((n : ℝ) + 2) ≤ A) (hn : 2 ≤ n) :
    (fuUpCR K23 n : ℝ) ≤ (k : ℝ) * (A : ℝ) ^ 3 ∧ (fuDecCR K23 n d : ℝ) ≤ (k : ℝ) * (A : ℝ) ^ 3 := by
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlgn0 : 0 ≤ lg ((n : ℝ) + 2) := lg_nonneg (by linarith)
  have hlgd0 : 0 ≤ lg ((d : ℝ) + 2) := lg_nonneg (by linarith)
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hlgd : lg ((d : ℝ) + 2) ≤ A := le_trans (lg_mono (by linarith) (by linarith)) hlg
  have hdA : (d : ℝ) ≤ A := le_trans hdn' (by exact_mod_cast hnA)
  have hA2 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 3 := pow_le_pow_right₀ hA1 (by norm_num)
  have hA3 : (1 : ℝ) ≤ (A : ℝ) ^ 3 := one_le_pow₀ hA1
  have hA0 : (0 : ℝ) ≤ (A : ℝ) ^ 3 := by positivity
  constructor
  · unfold fuUpCR
    refine le_trans (Nat.floor_le (by positivity)) ?_
    have h1 : lg ((n : ℝ) + 2) ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ hlgn0 hlg 2
    calc K23 * lg ((n : ℝ) + 2) ^ 2 ≤ K23 * (A : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (le_trans h1 hA2) hK.le
      _ ≤ (k : ℝ) * (A : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hk hA0
  · unfold fuDecCR
    refine le_trans (Nat.floor_le (by positivity)) ?_
    have h1 : max 1 ((d : ℝ) * lg ((d : ℝ) + 2) * lg ((n : ℝ) + 2)) ≤ (A : ℝ) ^ 3 := by
      refine max_le hA3 ?_
      have : (d : ℝ) * lg ((d : ℝ) + 2) ≤ (A : ℝ) * A := mul_le_mul hdA hlgd hlgd0 (by linarith)
      calc (d : ℝ) * lg ((d : ℝ) + 2) * lg ((n : ℝ) + 2) ≤ ((A : ℝ) * A) * A :=
            mul_le_mul this hlg hlgn0 (by positivity)
        _ = (A : ℝ) ^ 3 := by ring
    calc K23 * max 1 ((d : ℝ) * lg ((d : ℝ) + 2) * lg ((n : ℝ) + 2)) ≤ K23 * (A : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left h1 hK.le
      _ ≤ (k : ℝ) * (A : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hk hA0
theorem m1_fU_le {n : ℕ} {K23 : ℝ} (hK : 0 < K23) (hn : 2 ≤ n) :
    (fuUpCR K23 n : ℝ) ≤ 4 * K23 * lg (n : ℝ) ^ 2 := by
  unfold fuUpCR
  have h0 : 0 ≤ lg ((n : ℝ) + 2) := lg_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  refine le_trans (Nat.floor_le (by positivity)) ?_
  have h1 := m01_lg_add_two_le hn
  have h2 : lg ((n : ℝ) + 2) ^ 2 ≤ (2 * lg (n : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith
theorem m1_fD_le {n d : ℕ} {K23 : ℝ} (hK : 0 < K23) (hn : 2 ≤ n) (hdn : d ≤ n) :
    (fuDecCR K23 n d : ℝ) ≤ K23 * (1 + 4 * (d : ℝ) * lg (n : ℝ) ^ 2) := by
  unfold fuDecCR
  refine le_trans (Nat.floor_le (by positivity)) ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hlgn0 : 0 ≤ lg ((n : ℝ) + 2) := lg_nonneg (by linarith)
  have hlgd0 : 0 ≤ lg ((d : ℝ) + 2) := lg_nonneg (by linarith)
  have h1 := m01_lg_add_two_le hn
  have hlgd : lg ((d : ℝ) + 2) ≤ 2 * lg (n : ℝ) :=
    le_trans (lg_mono (by linarith) (by linarith)) h1
  have hX : (d : ℝ) * lg ((d : ℝ) + 2) * lg ((n : ℝ) + 2) ≤ 4 * (d : ℝ) * lg (n : ℝ) ^ 2 := by
    have : (d : ℝ) * lg ((d : ℝ) + 2) ≤ (d : ℝ) * (2 * lg (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlgd hd0
    calc (d : ℝ) * lg ((d : ℝ) + 2) * lg ((n : ℝ) + 2) ≤ ((d : ℝ) * (2 * lg (n : ℝ))) *
          (2 * lg (n : ℝ)) := mul_le_mul this h1 hlgn0 (by have := one_le_lg hn; positivity)
      _ = 4 * (d : ℝ) * lg (n : ℝ) ^ 2 := by ring
  have hX0 : 0 ≤ (d : ℝ) * lg ((d : ℝ) + 2) * lg ((n : ℝ) + 2) := by positivity
  have hm : max 1 ((d : ℝ) * lg ((d : ℝ) + 2) * lg ((n : ℝ) + 2)) ≤
      1 + 4 * (d : ℝ) * lg (n : ℝ) ^ 2 := by
    refine max_le ?_ ?_
    · have : 0 ≤ 4 * (d : ℝ) * lg (n : ℝ) ^ 2 := by positivity
      linarith
    · linarith
  exact mul_le_mul_of_nonneg_left hm hK.le
theorem m1_tog_arith {c' Kt : ℕ} {fU K23 L : ℝ} (hK : 0 ≤ K23) (hL : 1 ≤ L)
    (hfU : fU ≤ 4 * K23 * L ^ 2) (hc : (c' : ℝ) ≤ Kt * (fU + 1)) :
    (c' : ℝ) + 64 ≤ (4 * (Kt : ℝ) * K23 + Kt + 64 + 4 * K23) * L ^ 2 := by
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_sq hL
  have hKt : (0 : ℝ) ≤ Kt := Nat.cast_nonneg _
  have h1 : (Kt : ℝ) * (fU + 1) ≤ Kt * (4 * K23 * L ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hKt
  have h2 : (Kt : ℝ) ≤ Kt * L ^ 2 := by nlinarith
  have h3 : (64 : ℝ) ≤ 64 * L ^ 2 := by nlinarith
  have h4 : (0 : ℝ) ≤ 4 * K23 * L ^ 2 := by positivity
  nlinarith
theorem m1_time_arith {c Kd : ℕ} {fD K23 d L E : ℝ} (hK : 0 ≤ K23) (hd : 1 ≤ d) (hE : 1 ≤ E)
    (hL : L ^ 2 ≤ 3 * E) (hfD : fD ≤ K23 * (1 + 4 * d * L ^ 2))
    (hc : (c : ℝ) ≤ Kd * (fD + d + 1)) :
    (c : ℝ) + 64 ≤ (13 * (Kd : ℝ) * K23 + 2 * Kd + 64) * d * E := by
  have hKd : (0 : ℝ) ≤ Kd := Nat.cast_nonneg _
  have hdE : (1 : ℝ) ≤ d * E := one_le_mul_one_le hd hE
  have h1 : fD ≤ K23 * (1 + 12 * (d * E)) := by
    have : 4 * d * L ^ 2 ≤ 12 * (d * E) := by nlinarith
    nlinarith
  have h2 : fD + d + 1 ≤ K23 * 13 * (d * E) + 2 * (d * E) := by
    have : d ≤ d * E := by nlinarith
    nlinarith
  have h3 : (Kd : ℝ) * (fD + d + 1) ≤ Kd * (K23 * 13 * (d * E) + 2 * (d * E)) :=
    mul_le_mul_of_nonneg_left h2 hKd
  nlinarith
theorem mode1_concl (G : EmuGen) (hG : EmuOK G) (progs : List Program) (t0 t1 t2 d0 d1 d2 : St)
    (htog : Tog1Spec G progs t1) (htime : Dec1TimeSpec G progs d1)
    (hcorr : Dec1CorrectSpec G progs d1) {K23 cW23 : ℝ}
    (h23 : P23 (progs.getD kCup []) (progs.getD kCdec []) K23 cW23) (C' : ℕ) (hC' : 1 ≤ C') :
    ∃ (cW Cl Cu Cd : ℝ) (pl pu : ℕ), 0 < cW ∧ 0 ≤ Cl ∧ 0 < Cu ∧ 0 < Cd ∧
      ∀ (n d : ℕ) (ε : ℝ), 2 ≤ d → d ≤ n → 0 < ε → ε ≤ 1 / 2 → 2 * d < n →
        ¬ (⟨10, C', n, d, ⌈lg (1 / ε)⌉₊⟩ : TopParams).RowColumnRegime →
        Concl (upProg G progs t0 t1 t2) (decProg G progs d0 d1 d2) cW Cl Cu Cd pl pu n d ε := by
  obtain ⟨hK23, hcW23, h23⟩ := h23
  obtain ⟨Kt, htog⟩ := htog
  obtain ⟨Kd, htime⟩ := htime
  obtain ⟨C₁, C₂, _, hsmall⟩ := small_instance_le 10 (by norm_num) C' hC' K23 hK23.le
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈cW23⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈K23⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hcWm : cW23 ≤ (m : ℝ) := by
    have h := Nat.le_ceil cW23
    rw [hmdef]; push_cast; linarith
  have hKk : K23 ≤ (k : ℝ) := by rw [hkdef]; exact Nat.le_ceil K23
  have hKt0 : (0 : ℝ) ≤ Kt := Nat.cast_nonneg _
  have hKd0 : (0 : ℝ) ≤ Kd := Nat.cast_nonneg _
  refine ⟨12 * (m : ℝ) + k + 40, (C₁ : ℝ), 4 * (Kt : ℝ) * K23 + Kt + 64 + 4 * K23,
    13 * (Kd : ℝ) * K23 + 2 * Kd + 64, C₂, 2, by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro n d ε hd2 hdn hε hε2 h2dn hreg
  unfold Concl
  intro lam
  have hn2 : 2 ≤ n := le_trans hd2 hdn
  have hlam1 : 1 ≤ lam := m01_lam_pos hε hε2
  have hlg1 : (1 : ℝ) ≤ lg (n : ℝ) := one_le_lg hn2
  obtain ⟨Wcr, R, crdet, Hcr, hcrW, hcrWords, hcrR, hcrCol, hcrTog, hcrDec⟩ :=
    h23 n d (by omega) hdn
  obtain ⟨c, hcdef⟩ : ∃ c, c = Nat.clog 2 n := ⟨_, rfl⟩
  have hQ : n ≤ 2 ^ c := hcdef ▸ Nat.le_pow_clog (by norm_num) n
  obtain ⟨T, hTdef⟩ : ∃ T, T = m * (c + 1) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = 4 * T + k + 40 := ⟨_, rfl⟩
  have hlgc : lg ((n : ℝ) + 2) ≤ (c : ℝ) + 1 := hcdef ▸ m1_lg_le_clog hn2
  have hlg20 : 0 ≤ lg ((n : ℝ) + 2) :=
    lg_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hWcrT : Wcr ≤ T := by
    have h1 : (Wcr : ℝ) ≤ cW23 * lg ((n : ℝ) + 2) := hcrW.2.2
    have h2 : cW23 * lg ((n : ℝ) + 2) ≤ (m : ℝ) * ((c : ℝ) + 1) :=
      mul_le_mul hcWm hlgc hlg20 (Nat.cast_nonneg _)
    have h3 : (Wcr : ℝ) ≤ ((m * (c + 1) : ℕ) : ℝ) := by push_cast; linarith
    rw [hTdef]; exact_mod_cast h3
  obtain ⟨hW8, hWcrW, hcW, hDB, hRW, hVBW, hpool, hkA, hnA, hcT, hTA⟩ :=
    m1_arith (R := R) hdn hQ hm1 hWcrT hcrW.1 hcrWords hTdef hWdef
  have hlgA : lg ((n : ℝ) + 2) ≤ ((2 ^ T : ℕ) : ℝ) := by
    have : ((c : ℝ) + 1) ≤ ((2 ^ T : ℕ) : ℝ) := by exact_mod_cast (by omega : c + 1 ≤ 2 ^ T)
    linarith
  obtain ⟨hfU', hfD'⟩ := m1_fuels (k := k) (A := 2 ^ T) hK23 hKk hdn hnA hlgA hn2
  have hkA' : ((k : ℝ) * ((2 ^ T : ℕ) : ℝ) ^ 3) < ((2 ^ W : ℕ) : ℝ) := by exact_mod_cast hkA
  have hfU : fuUpCR K23 n < 2 ^ W := by
    have : (fuUpCR K23 n : ℝ) < ((2 ^ W : ℕ) : ℝ) := lt_of_le_of_lt hfU' hkA'
    exact_mod_cast this
  have hfD : fuDecCR K23 n d < 2 ^ W := by
    have : (fuDecCR K23 n d : ℝ) < ((2 ^ W : ℕ) : ℝ) := lt_of_le_of_lt hfD' hkA'
    exact_mod_cast this
  have hn2W : n ≤ 2 ^ Wcr := le_trans (Nat.le_pow_clog (by norm_num) n)
    (Nat.pow_le_pow_right (by norm_num) hcrW.2.1)
  have hOK : ∀ r : emptySpec.Seed,
      M1OK progs (emptySpec.env W (det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet) r)
        (m1D d Wcr Hcr crdet) :=
    fun r => m1_M1OK progs d W Wcr _ _ Hcr crdet r (togglesWithin_floor hcrTog)
  have hRoom : ∀ r : emptySpec.Seed,
      Room1 (emptySpec.env W (det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet) r)
        (m1D d Wcr Hcr crdet) :=
    fun r => m1_Room1 d W Wcr _ _ Hcr crdet r hW8 hWcrW hcrW.1 hn2W hfD hfU hDB hcrWords hRW
      hpool
  have htpl : ∀ r : emptySpec.Seed, tplAt (emptySpec.env W
      (det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet) r).det 0 =
      ⟨Wcr, fuDecCR K23 n d, fuUpCR K23 n, wordsOf Wcr R, 0, R, 64, 0, 0, 0, 0,
        2 ^ Wcr + 1, 2 ^ Wcr + 1 + 2 * wordsOf Wcr R⟩ :=
    fun r => tplAt_det1 n d W Wcr R _ _ crdet
  have hexp : 1 ≤ Real.exp (lg (lg (n : ℝ)) ^ 2) := m01_one_le_exp (C := 1) (by norm_num) |>.trans
    (by rw [one_mul])
  have hLE := m01_lg_sq_le_exp hn2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hCd1 : (1 : ℝ) ≤ 13 * (Kd : ℝ) * K23 + 2 * Kd + 64 := by
    have : 0 ≤ 13 * (Kd : ℝ) * K23 := by positivity
    linarith
  have htimeT : ∀ (r : emptySpec.Seed) (y : Fin R → ZMod 2),
      WP G progs (emptySpec.env W (det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet) r)
        (pick 1 d0 d1 d2) (decStart (emptySpec.env W
          (det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet) r) y)
        (fun c _ => (c : ℝ) + 64 ≤ (13 * (Kd : ℝ) * K23 + 2 * Kd + 64) * (d : ℝ) *
          Real.exp ((13 * (Kd : ℝ) * K23 + 2 * Kd + 64) * lg (lg (n : ℝ)) ^ 2)) := by
    intro r y
    refine wp_mono (htime _ (m1D d Wcr Hcr crdet) hG (hOK r) (hRoom r) y) ?_
    intro c' _ h
    rw [htpl r] at h
    have hc : (c' : ℝ) ≤ Kd * ((fuDecCR K23 n d : ℝ) + d + 1) := by exact_mod_cast h
    have h1 := m1_time_arith hK23.le hd1 hexp hLE (m1_fD_le hK23 hn2 hdn) hc
    have h2 : (13 * (Kd : ℝ) * K23 + 2 * Kd + 64) * (d : ℝ) * Real.exp (lg (lg (n : ℝ)) ^ 2) ≤
        (13 * (Kd : ℝ) * K23 + 2 * Kd + 64) * (d : ℝ) *
          Real.exp ((13 * (Kd : ℝ) * K23 + 2 * Kd + 64) * lg (lg (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (m01_exp_le hCd1) (by positivity)
    linarith
  refine ⟨W, R, emptySpec, det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet,
    fun _ => Hcr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    refine ⟨by omega, by omega, ?_⟩
    have hc := comp_clog_two_le_lg_add_one hn2
    rw [← hcdef] at hc
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h1 : (m : ℝ) * ((c : ℝ) + 1) ≤ (m : ℝ) * (3 * lg (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm0
    have h2 : ((k : ℝ) + 40) ≤ ((k : ℝ) + 40) * lg (n : ℝ) := by nlinarith
    rw [hWdef, hTdef]
    push_cast
    nlinarith
  · 
    refine ⟨by simp [emptySpec], by simp [emptySpec], by simp [emptySpec], by simp [emptySpec]⟩
  · 
    have := m01_wordsOf_le (W := W) (M := R) (by omega)
    omega
  · 
    have hdlt : (d : ℝ) < (n : ℝ) / 2 := by
      have : ((2 * d : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h2dn
      push_cast at this
      linarith
    have hsm : (d : ℝ) ≤ (C' : ℝ) ^ 3 *
        ((⟨10, C', n, d, lam⟩ : TopParams).lamStar : ℝ) *
        (⟨10, C', n, d, lam⟩ : TopParams).lgn ^ 6 / (⟨10, C', n, d, lam⟩ : TopParams).eta ^ 2 :=
      not_lt.mp ((not_and.mp hreg) hdlt)
    have h := hsmall n d lam R ⟨hd2, hdn, hlam1⟩ hsm hcrR
    have hL := m01_L_nonneg n d
    have hC0 : (0 : ℝ) ≤ (C₁ : ℝ) * d := by positivity
    exact le_trans h (by
      show (C₁ : ℝ) * lam * lg (n : ℝ) ^ C₂ ≤ L n d + C₁ * d + C₁ * lam * lg (n : ℝ) ^ C₂
      linarith)
  · 
    intro r
    refine colWeight_mono hcrCol ?_
    have h1 := m01_lg_add_two_le hn2
    have h2 : lg ((n : ℝ) + 2) ^ 2 ≤ (2 * lg (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlg20 h1 2
    have h3 : 0 ≤ 4 * (Kt : ℝ) * K23 + Kt + 64 := by positivity
    have h4 : 0 ≤ lg (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · 
    intro r
    refine asm_toggles hG.1 hW8 (k := 1) (by norm_num) rfl Hcr _ (fun y i => ?_)
    refine wp_mono (htog _ (m1D d Wcr Hcr crdet) hG (hOK r) (hRoom r) y i) ?_
    intro c' m' h
    refine ⟨?_, fun addr ha => h.2 addr ha⟩
    have h1 := h.1
    rw [htpl r] at h1
    have hc : (c' : ℝ) ≤ Kt * ((fuUpCR K23 n : ℝ) + 1) := by exact_mod_cast h1
    exact m1_tog_arith hK23.le hlg1 (m1_fU_le hK23 hn2) hc
  · 
    intro r y
    exact asm_halts hG.1 hW8 (k := 1) (by norm_num) rfl _ y (htimeT r y)
  · 
    intro x hx
    refine recovery_bound_of_forall _ (fun r => ?_) hε.le
    have hwR := m01_wordsOf_le (W := W) (M := R) (by omega)
    have hVB : (emptySpec.env W (det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet)
        r).det dVB % 2 ^ W + 1 < 2 ^ W := by
      show (wordsOf W R + 2) % 2 ^ W + 1 < 2 ^ W
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    refine asm_recovers hG.1 hW8 (k := 1) (by norm_num) rfl _ (Hcr x) x hVB
      (show wordsOf W R < 2 ^ W by omega) (htimeT r (Hcr x)) ?_
    have hbb : ∃ s' : RAMState, HaltsWithin (progs.getD kCdec []) (m1D d Wcr Hcr crdet).Ecr
        ((tplAt (emptySpec.env W (det1 n d W Wcr R (fuUpCR K23 n) (fuDecCR K23 n d) crdet)
          r).det 0).fuelDec : ℝ)
        (decoderStart (m1D d Wcr Hcr crdet).Wcr ((m1D d Wcr Hcr crdet).Hcr x) []) s' ∧
        OutputsSupport s' x := by
      rw [htpl r]
      obtain ⟨s', hH, hO⟩ := hcrDec x hx
      exact ⟨s', haltsWithin_floor hH le_rfl, hO⟩
    exact hcorr _ (m1D d Wcr Hcr crdet) hG (hOK r) (hRoom r) x hx hbb
end LinearSetReconciliation327.Main.Z
end


