-- Prove2me | solution 1 for DynApproxIdx.Main.retirement_sweep_budget
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:22:07.660012+00:00
-- url     : https://prove2.me/submissions/319c7621-ca39-464c-85ae-334fff4327e7

import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Theorems.hex_45.hex_12.Thm_DynApproxIdx_Main_canonical_replay_scripts

open DynApproxIdx.Main

private theorem edit_length (op : Op) (T : List ℕ) :
    (op.apply T).length ≤ T.length + 1 ∧ T.length ≤ (op.apply T).length + 1 := by
  cases op with
  | ins i x =>
    simp only [Op.apply, List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  | del i =>
    simp only [Op.apply]
    exact ⟨(List.length_eraseIdx_le T i).trans (by omega),
      by have := List.le_length_eraseIdx T i; omega⟩
  | qry κ pat => simp [Op.apply]

private theorem prefix_step (k : ℕ) (σ : List Op) (i : ℕ) :
    prefixSize k σ (i+1) ≤ prefixSize k σ i + 1 ∧
    prefixSize k σ i ≤ prefixSize k σ (i+1) + 1 := by
  by_cases hi : i < σ.length
  · have htext : textAt σ (i+1) = σ[i].apply (textAt σ i) := by
      rw [textAt, List.take_succ_eq_append_getElem hi, List.foldl_append]
      rfl
    have h := edit_length σ[i] (textAt σ i)
    simp only [prefixSize, htext]; omega
  · have htext : textAt σ (i+1) = textAt σ i := by
      simp [textAt, List.take_of_length_le (show σ.length ≤ i by omega),
        List.take_of_length_le (show σ.length ≤ i+1 by omega)]
    simp [prefixSize, htext]

private theorem work_ge_one {c : ℝ} (hc : 1 < c) (e k s : ℕ) (hk : 1 ≤ k) (hs : 2^k ≤ s) :
    1 ≤ scaleWork c e k s := by
  have hp : (2:ℝ)^k ≤ s := by exact_mod_cast hs
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
  have hkl : (k : ℝ) ≤ Real.logb 2 s := by simpa [Real.logb_pow] using hlog
  have hL : 1 ≤ Real.logb 2 s := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans hkl
  unfold scaleWork
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hL)
  apply (le_div_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mpr
  rw [one_mul]
  calc
    (k.factorial : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ Real.logb 2 s ^ k := pow_le_pow_left₀ (by positivity) hkl k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc.le)

private theorem before_switch {k u : ℕ} (hk : 1 ≤ k) (σ : List Op) (hv : ValidSeq σ) (hu : u ≤ σ.length) :
    retiringScale k σ u ≤ 3 * prefixSize k σ u := by
  obtain ⟨hl,_,_⟩ := canonical_replay_scripts k σ hv 0 0 u (by simp) hu
  have H := phase_history_bounds k hk σ _ _ _ _ hl.schedule hl.activeFrom hl.activeUntil
  have h : retiringScale k σ u ≤ 2 * prefixSize k σ (u-1) := H.2.2.2
  have step : prefixSize k σ (u-1) ≤ prefixSize k σ u + 1 := by
    cases u with
    | zero => simp
    | succ i => exact (prefix_step k σ i).2
  have ht : 2 ≤ prefixSize k σ u :=
    (show 2 ≤ 2^k from Nat.le_self_pow (by omega) _).trans (le_max_right ..)
  omega

private theorem scale_ratio {c : ℝ} (hc : 1 < c) (e k b t : ℕ) (hk : 1 ≤ k)
    (hb : 2^k ≤ b) (ht : 2^k ≤ t) (hbt : b ≤ 3*t) :
    scaleWork c e k b ≤ (Real.exp 2 * 3^e) * scaleWork c e k t := by
  let L := Real.logb 2 t
  let B := Real.logb 2 b
  have hpow : (2:ℝ)^k ≤ t := by exact_mod_cast ht
  have hkl : (k : ℝ) ≤ L := by
    simpa [L,Real.logb_pow] using (Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hpow)
  have hL : 1 ≤ L := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans hkl
  have hLp : 0 < L := by linarith
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b from (Nat.two_pow_pos k).trans_le hb)
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t from (Nat.two_pow_pos k).trans_le ht)
  have hB : 0 ≤ B := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (Nat.one_le_two_pow.trans hb))
  have hplus : B ≤ L+2 := by
    have H := Real.logb_le_logb_of_le (b:=2) (by norm_num) hb'
      (show (b:ℝ) ≤ (2:ℝ)^2*t by norm_num; exact_mod_cast (show b ≤ 4*t by omega))
    rw [Real.logb_mul (by norm_num) ht'.ne',Real.logb_pow] at H
    simpa [B,L,add_comm] using H
  have hkexp : (1+2/L)^k ≤ Real.exp 2 := by
    have hbase : 1+2/L ≤ Real.exp (2/L) := by linarith only [Real.add_one_le_exp (2/L)]
    calc
      _ ≤ Real.exp (2/L)^k := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp ((k:ℝ)*(2/L)) := (Real.exp_nat_mul ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [show (k:ℝ)*(2/L) = (2*k)/L by ring]
        exact (div_le_iff₀ hLp).mpr (by linarith))
  have hfirst : B^k ≤ Real.exp 2 * L^k := by
    have hprod : B ≤ (1+2/L)*L := by
      rwa [add_mul,one_mul,div_mul_cancel₀ _ hLp.ne'] 
    calc
      _ ≤ ((1+2/L)*L)^k := pow_le_pow_left₀ hB hprod _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hkexp (pow_nonneg hLp.le _)
  have hsecond : B^e ≤ (3:ℝ)^e * L^e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hB (by linarith) _
  have hfac : 0 ≤ c^k / (k.factorial:ℝ) := by have := hc.le; positivity
  calc
    _ = (c^k / (k.factorial:ℝ)) * (B^k * B^e) := by unfold scaleWork; dsimp [B]; ring
    _ ≤ (c^k / (k.factorial:ℝ)) * ((Real.exp 2 * L^k) * (3^e * L^e)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hfirst hsecond (pow_nonneg hB _) (by positivity)) hfac
    _ = _ := by unfold scaleWork; dsimp [L]; ring

private theorem sweep_rounds (m q : ℕ) (hq : 0 < q) :
    sweptSlots m q q = m ∧ ∀ r, sweptSlots m q r ≤ sweptSlots m q (r+1) ∧
      sweptSlots m q (r+1) - sweptSlots m q r ≤ sweepQuota m q := by
  have qall : m ≤ q*sweepQuota m q := by
    have hmod := Nat.mod_lt m hq
    have hd := Nat.mod_add_div m q
    unfold sweepQuota
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨min_eq_left qall,?_⟩
  intro r
  simp only [sweptSlots,Nat.add_mul,Nat.one_mul]
  omega

theorem solution (c : ℝ) (e : ℕ) (hc : 1 < c) (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (σ : List Op), ValidSeq σ →
      ∀ u ≤ σ.length, ∀ m : ℕ,
      let b := retiringScale k σ u
      let t := prefixSize k σ u
      let q := phaseLength t
      (m : ℝ) ≤ H*(1+b+K*b*scaleWork c e k b) →
      (m : ℝ) ≤ E*t*scaleWork c e k t ∧
      (sweepQuota m q : ℝ) ≤ (1+8*E)*scaleWork c e k t ∧
      sweptSlots m q q = m ∧ ∀ r, sweptSlots m q r ≤ sweptSlots m q (r+1) ∧
        sweptSlots m q (r+1) - sweptSlots m q r ≤ sweepQuota m q := by
  let A := Real.exp 2 * (3:ℝ)^e
  let E := H*(4+3*K*A)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨E,hE,?_⟩
  intro k hk σ hv u hu m
  let b := retiringScale k σ u
  let t := prefixSize k σ u
  let q := phaseLength t
  change (m:ℝ) ≤ H*(1+(b:ℝ)+K*b*scaleWork c e k b) → _
  intro hm
  have hb : 2^k ≤ b := le_max_right .. 
  have ht : 2^k ≤ t := le_max_right ..
  have hb₃ : b ≤ 3*t := before_switch hk σ hv hu
  have hb' : (b:ℝ) ≤ 3*(t:ℝ) := by exact_mod_cast hb₃
  have hW : 1 ≤ scaleWork c e k t := work_ge_one hc _ _ _ hk ht
  have hWb : 1 ≤ scaleWork c e k b := work_ge_one hc _ _ _ hk hb
  have hr : scaleWork c e k b ≤ A*scaleWork c e k t := scale_ratio hc _ _ _ _ hk hb ht hb₃
  have ht₁ : 1 ≤ t := Nat.one_le_two_pow.trans ht
  have ht₁' : (1:ℝ) ≤ t := by exact_mod_cast ht₁
  have htw : (t:ℝ) ≤ t*scaleWork c e k t := le_mul_of_one_le_right (by positivity) hW
  have hbw := mul_le_mul hb' hr (by linarith : 0 ≤ scaleWork c e k b) (by positivity)
  have hmem : (m:ℝ) ≤ E*t*scaleWork c e k t := by
    calc
      _ ≤ H*(1+(b:ℝ)+K*b*scaleWork c e k b) := hm
      _ ≤ H*((4+3*K*A)*((t:ℝ)*scaleWork c e k t)) := by
        apply mul_le_mul_of_nonneg_left _ hH
        nlinarith only [ht₁',hb',htw,mul_le_mul_of_nonneg_left hbw hK]
      _ = _ := by dsimp [E]; ring
  have hq : 0 < q := by dsimp [q,phaseLength]; omega
  have htq : t ≤ 8*q := by dsimp [q,phaseLength]; omega
  have hd : (m/q : ℕ)*q ≤ m := Nat.div_mul_le_self _ _
  have hd' : ((m/q:ℕ):ℝ)*q ≤ m := by exact_mod_cast hd
  have htq' : (t:ℝ) ≤ 8*(q:ℝ) := by exact_mod_cast htq
  have hquota : (((m/q:ℕ):ℝ)) ≤ 8*E*scaleWork c e k t := by
    apply (le_of_mul_le_mul_right (a := (q:ℝ)) _ (by exact_mod_cast hq))
    calc
      _ ≤ (m:ℝ) := hd'
      _ ≤ E*(t:ℝ)*scaleWork c e k t := hmem
      _ ≤ E*(8*(q:ℝ))*scaleWork c e k t := by gcongr
      _ = _ := by ring
  refine ⟨hmem,?_,sweep_rounds m q hq⟩
  change ((sweepQuota m q:ℕ):ℝ) ≤ (1+8*E)*scaleWork c e k t
  simp only [sweepQuota,Nat.cast_add,Nat.cast_one]
  nlinarith only [hquota,hW]
