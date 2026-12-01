-- Prove2me | Definitions.hex_9c.hex_da.Def_CollatzR49AssemblyCompilerProbe
-- name    : CollatzR49AssemblyCompilerProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T16:31:29.596862+00:00
-- url     : https://prove2.me/theorems/9cda2bc8-cc33-56c1-bf8d-c2596c4cbc78
-- title:
--   Finite and coarse native run-count assembly
-- statement:
--   One native profile gives the finite and coarse real clock bounds and the actual defect envelope.
-- source:
--   https://github.com/xiangyazi24/ask-gpt-git/blob/714331f2c0a7f79941a79bcafdcc750cc1cd596d/drops/Q17079-a9ac24f9.md

import Definitions.hex_3d.hex_cc.Def_CollatzR49ClockCompilerProbe
import Definitions.hex_cc.hex_88.Def_CollatzR49RunCutsCompilerProbe
open scoped BigOperators
namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

noncomputable def r49_finiteFactor (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r,
    (min (rhoU^i) (rhoV^(r-i)) +
     min (rhoU^(i+1)) (rhoV^(r-i)))

theorem r49_saving_le {r : ℕ} (b : Runs r) (V : Profile b)
    (q : Fin r × Bool) : envSaving b V q ≤ maxSaving b V := by
  unfold maxSaving
  exact Finset.le_sup' (envSaving b V) (Finset.mem_univ q)

theorem r49_valley_le {r : ℕ} (b : Runs r) (V : Profile b) (i : Fin r) :
    11 * (b.a i : ℝ) - V.val i ≤ maxSaving b V := by
  simpa [envSaving] using r49_saving_le b V (i, false)

theorem r49_peak_le {r : ℕ} (b : Runs r) (V : Profile b) (i : Fin r) :
    16 * (b.c i : ℝ) - alpha * (b.a i : ℝ) - V.val i ≤ maxSaving b V := by
  simpa [envSaving] using r49_saving_le b V (i, true)

def r49_lapIndex {r : ℕ} (hr : 0 < r) (t : Fin r) (i : ℕ) : Fin r :=
  CyclicProfile.indexMod hr (t.val+i)

theorem r49_lapIndex_zero {r : ℕ} (hr : 0 < r) (t : Fin r) :
    r49_lapIndex hr t 0 = t := by
  apply Fin.ext
  change (t.val+0)%r = t.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt t.isLt]

theorem r49_lapIndex_full {r : ℕ} (hr : 0 < r) (t : Fin r) :
    r49_lapIndex hr t r = t := by
  apply Fin.ext
  change (t.val+r)%r = t.val
  rw [CyclicProfile.mod_add_period, Nat.mod_eq_of_lt t.isLt]

theorem r49_lapIndex_next {r : ℕ} (hr : 0 < r) (t : Fin r) (i : ℕ) :
    next (r49_lapIndex hr t i) = r49_lapIndex hr t (i+1) := by
  apply Fin.ext
  change ((t.val+i)%r+1)%r = (t.val+(i+1))%r
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem r49_lapIndex_sum {r : ℕ} (hr : 0 < r) (t : Fin r)
    (f : Fin r → ℝ) :
    (∑ i ∈ Finset.range r, f (r49_lapIndex hr t i)) = ∑ j : Fin r, f j := by
  calc
    _ = ∑ i : Fin r, f (r49_lapIndex hr t i.val) :=
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => f (r49_lapIndex hr t i)) r).symm
    _ = _ :=
      Fintype.sum_equiv (CyclicProfile.rotateEquiv hr t.val t.isLt.le)
        (fun i : Fin r => f (r49_lapIndex hr t i.val)) f (fun _ => rfl)

theorem r49_profile_clock {r : ℕ} (hr : 0 < r) (b : Runs r) (V : Profile b) :
    (binaryClock b.word : ℝ) ≤ maxSaving b V * r49_finiteFactor r := by
  obtain ⟨t, ht⟩ := V.trough
  let J : ℕ → Fin r := r49_lapIndex hr t
  let A : ℕ → ℝ := fun i => (b.a (J i) : ℝ)
  let C : ℕ → ℝ := fun i => (b.c (J i) : ℝ)
  let P : ℕ → ℝ := fun i => V.val (J i)
  have hA : ∀ i < r, 0 ≤ A i := by
    intro i _
    exact Nat.cast_nonneg _
  have hC : ∀ i < r, 0 ≤ C i := by
    intro i _
    exact Nat.cast_nonneg _
  have hP : ∀ i ≤ r, 0 ≤ P i := by
    intro i _
    exact V.nonneg (J i)
  have hends : P 0 = 0 ∧ P r = 0 := by
    constructor
    · change V.val (r49_lapIndex hr t 0) = 0
      rw [r49_lapIndex_zero, ht]
    · change V.val (r49_lapIndex hr t r) = 0
      rw [r49_lapIndex_full, ht]
  have hrec : ∀ i < r, P (i+1) = max 0 (P i + alpha*A i - beta*C i) := by
    intro i _
    change V.val (r49_lapIndex hr t (i+1)) =
      max 0 (V.val (r49_lapIndex hr t i) +
        alpha*(b.a (r49_lapIndex hr t i):ℝ) -
        beta*(b.c (r49_lapIndex hr t i):ℝ))
    rw [← r49_lapIndex_next hr t i]
    simpa only [drift, add_sub_assoc] using V.step (r49_lapIndex hr t i)
  have hS : ∀ i < r, 11*A i - P i ≤ maxSaving b V := by
    intro i _
    exact r49_valley_le b V (J i)
  have hT : ∀ i < r, 16*C i - alpha*A i - P i ≤ maxSaving b V := by
    intro i _
    exact r49_peak_le b V (J i)
  have hclock :
      (∑ i ∈ Finset.range r, (11*A i+16*C i)) = (binaryClock b.word : ℝ) := by
    change (∑ i ∈ Finset.range r,
      (11*(b.a (r49_lapIndex hr t i):ℝ) +
        16*(b.c (r49_lapIndex hr t i):ℝ))) = _
    rw [r49_lapIndex_sum hr t (fun j => 11*(b.a j:ℝ)+16*(b.c j:ℝ)),
      env_binaryClock]
    push_cast
    rfl
  have h := two_sided_clock hr (envSaving_pos b V) hA hC hP hends hrec hS hT
  rw [hclock] at h
  exact h

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

-- In the integrated RunTent module, using Q17066's declarations.
open scoped BigOperators
namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

noncomputable def r49_geo : ℝ :=
  (1-rhoU⁻¹)⁻¹ + (1-rhoV⁻¹)⁻¹

noncomputable def r49_tentPower (n j : ℕ) : ℝ :=
  min (rhoU^j) (rhoV^(n-j))

theorem r49_tentPower_pos (n j : ℕ) : 0 < r49_tentPower n j := by
  unfold r49_tentPower
  exact lt_min (pow_pos r49_rhoU_pos _) (pow_pos r49_rhoV_pos _)

theorem r49_finiteFactor_pos {r : ℕ} (hr : 0 < r) :
    0 < r49_finiteFactor r := by
  unfold r49_finiteFactor
  apply Finset.sum_pos
  · intro i _
    exact add_pos (lt_min (pow_pos r49_rhoU_pos _) (pow_pos r49_rhoV_pos _))
      (lt_min (pow_pos r49_rhoU_pos _) (pow_pos r49_rhoV_pos _))
  · exact ⟨0, Finset.mem_range.mpr hr⟩

theorem r49_tentPower_le (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), r49_tentPower n j) ≤
      r49_geo * Real.exp (kappa*(n:ℝ)) := by
  have hu : 0 < Real.log rhoU := Real.log_pos r49_rhoU_gt_one
  have hv : 0 < Real.log rhoV := Real.log_pos r49_rhoV_gt_one
  have hsum :
      (∑ j ∈ Finset.range (n+1), r49_tentPower n j) =
      ∑ j ∈ Finset.range (n+1),
        min (Real.exp (Real.log rhoU*(j:ℝ)))
            (Real.exp (Real.log rhoV*((n:ℝ)-(j:ℝ)))) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by
      have hh := Finset.mem_range.mp hj
      omega
    rw [← Nat.cast_sub hjn, r49_exp_log_mul_nat r49_rhoU_pos,
      r49_exp_log_mul_nat r49_rhoV_pos]
    rfl
  rw [hsum]
  have h := tent_sum_le (Real.log rhoU) (Real.log rhoV) hu hv n
  simpa only [r49_geo, kappa, Real.exp_neg,
    Real.exp_log r49_rhoU_pos, Real.exp_log r49_rhoV_pos] using h

theorem r49_finiteFactor_tent (r : ℕ) :
    r49_finiteFactor r ≤
      (r49_geo*(1+Real.exp kappa))*Real.exp (kappa*(r:ℝ)) := by
  have hsplit : r49_finiteFactor r =
      (∑ i ∈ Finset.range r, r49_tentPower r i) +
      (∑ i ∈ Finset.range r, r49_tentPower (r+1) (i+1)) := by
    unfold r49_finiteFactor
    rw [Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold r49_tentPower
    rw [show r+1-(i+1) = r-i by omega]
  have h1 := (r49_sum_drop_last_le (r49_tentPower r) r
      (r49_tentPower_pos r r).le).trans (r49_tentPower_le r)
  have h2 := (r49_sum_drop_ends_le (r49_tentPower (r+1)) r
      (r49_tentPower_pos (r+1) 0).le
      (r49_tentPower_pos (r+1) (r+1)).le).trans (r49_tentPower_le (r+1))
  calc
    r49_finiteFactor r =
        (∑ i ∈ Finset.range r, r49_tentPower r i) +
        (∑ i ∈ Finset.range r, r49_tentPower (r+1) (i+1)) := hsplit
    _ ≤ r49_geo*Real.exp (kappa*(r:ℝ)) +
        r49_geo*Real.exp (kappa*((r+1:ℕ):ℝ)) := add_le_add h1 h2
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
      ring

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem r49_log2_bounds :
    (569:ℝ)/359 < log2 3 ∧ log2 3 < (485:ℝ)/306 := by
  have hl := Real.log_lt_log
    (by positivity : 0 < (2:ℝ)^569)
    (by
      exact_mod_cast (show (2:ℕ)^569 < (3:ℕ)^359 by
        rw [show (569:ℕ) = 189*3+2 by decide, show (359:ℕ) = 119*3+2 by decide]
        simp only [pow_add, pow_mul]
        norm_num) : (2:ℝ)^569 < (3:ℝ)^359)
  have hh := Real.log_lt_log
    (by positivity : 0 < (3:ℝ)^306)
    (by
      exact_mod_cast (show (3:ℕ)^306 < (2:ℕ)^485 by
        rw [show (306:ℕ) = 102*3 by decide, show (485:ℕ) = 161*3+2 by decide]
        simp only [pow_add, pow_mul]
        norm_num) : (3:ℝ)^306 < (2:ℝ)^485)
  have hl' : (569:ℝ)*Real.log 2 < 359*Real.log 3 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  have hh' : (306:ℝ)*Real.log 3 < 485*Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  constructor
  · unfold log2
    apply (lt_div_iff₀ r49_log_two_pos).2
    linarith only [hl']
  · unfold log2
    apply (div_lt_iff₀ r49_log_two_pos).2
    linarith only [hh']

theorem r49_geo_le_rational :
    r49_geo ≤ (3983:ℝ)/34 + (4896:ℝ)/46 := by
  obtain ⟨hlo,hhi⟩ := r49_log2_bounds
  have hL := r49_log2_three_pos
  have hU : 0 < 7*log2 3-11 := r49_alpha_pos
  have hV : 0 < 16-10*log2 3 := r49_beta_pos
  have hUi : rhoU⁻¹ = 11/(7*log2 3) := by
    unfold rhoU
    rw [inv_div]
  have hUd : 1-rhoU⁻¹ = (7*log2 3-11)/(7*log2 3) := by
    rw [hUi]
    field_simp [hL.ne'] <;> ring
  have hVd : 1-rhoV⁻¹ = (16-10*log2 3)/16 := by
    rw [r49_rhoV_inv]
    unfold beta
    ring
  have hu : (1-rhoU⁻¹)⁻¹ ≤ (3983:ℝ)/34 := by
    rw [hUd, inv_div]
    apply (div_le_iff₀ hU).2
    linarith only [hlo]
  have hv : (1-rhoV⁻¹)⁻¹ ≤ (4896:ℝ)/46 := by
    rw [hVd, inv_div]
    apply (div_le_iff₀ hV).2
    linarith only [hhi]
  exact add_le_add hu hv

theorem r49_exp_kappa_lt : Real.exp kappa < (5023:ℝ)/5000 := by
  let u : ℝ := Real.log rhoU
  let v : ℝ := Real.log rhoV
  have hu : 0 < u := Real.log_pos r49_rhoU_gt_one
  have hv : 0 < v := Real.log_pos r49_rhoV_gt_one
  have hk : kappa ≤ (u+v)/4 := by
    change u*v/(u+v) ≤ (u+v)/4
    apply (div_le_iff₀ (add_pos hu hv)).2
    nlinarith only [sq_nonneg (u-v)]
  have hk4 : (4:ℝ)*kappa ≤ u+v := by linarith only [hk]
  have hprod : rhoU*rhoV = (56:ℝ)/55 := by
    unfold rhoU rhoV
    field_simp [r49_log2_three_pos.ne'] <;> ring
  have hpow : (Real.exp kappa)^4 ≤ (56:ℝ)/55 := by
    calc
      (Real.exp kappa)^4 = Real.exp (4*kappa) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul kappa 4).symm
      _ ≤ Real.exp (u+v) := Real.exp_le_exp.mpr hk4
      _ = rhoU*rhoV := by
        dsimp only [u,v]
        rw [Real.exp_add, Real.exp_log r49_rhoU_pos, Real.exp_log r49_rhoV_pos]
      _ = _ := hprod
  by_contra! hn
  have hle : ((5023:ℝ)/5000)^4 ≤ (Real.exp kappa)^4 :=
    pow_le_pow_left₀ (by norm_num) hn 4
  have hrat : (56:ℝ)/55 < ((5023:ℝ)/5000)^4 := by norm_num
  exact (not_lt_of_ge (hle.trans hpow)) hrat

theorem r49_geo_factor_lt : r49_geo*(1+Real.exp kappa) < 449 := by
  calc
    _ ≤ ((3983:ℝ)/34+(4896:ℝ)/46)*(1+Real.exp kappa) :=
      mul_le_mul_of_nonneg_right r49_geo_le_rational (by positivity)
    _ < ((3983:ℝ)/34+(4896:ℝ)/46)*(1+(5023:ℝ)/5000) :=
      mul_lt_mul_of_pos_left (by linarith only [r49_exp_kappa_lt]) (by norm_num)
    _ = (1752431343:ℝ)/3910000 := by norm_num
    _ < 449 := by norm_num

theorem r49_finiteFactor_lt_coarse (r : ℕ) :
    r49_finiteFactor r < 449*Real.exp (kappa*(r:ℝ)) :=
  (r49_finiteFactor_tent r).trans_lt
    (mul_lt_mul_of_pos_right r49_geo_factor_lt (Real.exp_pos _))

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem r49_profile_divisions {r : ℕ} (hr : 0 < r)
    (b : Runs r) (V : Profile b) :
    (binaryClock b.word : ℝ) / r49_finiteFactor r ≤ maxSaving b V ∧
    (binaryClock b.word : ℝ) /
      (449*Real.exp (kappa*(r:ℝ))) < maxSaving b V := by
  have hM := envSaving_pos b V
  have hK := r49_profile_clock hr b V
  have hf := r49_finiteFactor_pos hr
  have hc : 0 < 449*Real.exp (kappa*(r:ℝ)) := by positivity
  constructor
  · exact (div_le_iff₀ hf).2 hK
  · apply (div_lt_iff₀ hc).2
    exact hK.trans_lt
      (mul_lt_mul_of_pos_left (r49_finiteFactor_lt_coarse r) hM)

-- No native-cycle or Profile premise is needed for this monotone scalar transport.
theorem r49_envelope_weaken {d B m q : ℝ} (hB : 0 ≤ B) (hq : q ≤ m)
    (h : d ≤ B*Real.exp (-m*Real.log 2)) :
    d ≤ B*Real.exp (-q*Real.log 2) := by
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hq) r49_log_two_pos.le

theorem r49_envelope_weaken_strict {d B m q : ℝ} (hB : 0 < B) (hq : q < m)
    (h : d ≤ B*Real.exp (-m*Real.log 2)) :
    d < B*Real.exp (-q*Real.log 2) := by
  apply h.trans_lt
  apply mul_lt_mul_of_pos_left _ hB
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (neg_lt_neg hq) r49_log_two_pos

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem r49_native_profile {r : ℕ} (hr : 0 < r) (b : Runs r)
    (z : CycleCuts b) :
    0 < envLambda b ∧ 0 < delta b ∧ delta b < 1 ∧ Nonempty (Profile b) := by
  obtain ⟨l⟩ := native_limbs hr b z
  have hd := env_delta_pos hr l
  have hlambda := env_lambda_pos hr l
  have hd1 : delta b < 1 := by
    rw [env_delta_lambda]
    linarith only [Real.exp_pos (-envLambda b)]
  have hneg : (∑ i : Fin r, drift b i) < 0 := by
    rw [env_totalDrift_eq]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hlambda) env_log2_pos
  exact ⟨hlambda, hd, hd1, exists_profile hr b hneg⟩

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

open scoped BigOperators
namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

noncomputable def r49_wordDefect (w : List Gap) : ℝ :=
  (closingDivisor w : ℝ) / (2:ℝ)^binaryClock w

theorem r49_word_abstract_run_count {w : List Gap} (h : NativeCycle w) :
    0 < runPairCount w ∧
    0 < binaryClock w ∧ 0 < oddClock w ∧
    (1:ℤ) ≤ closingDivisor w ∧
    0 < (binaryClock w:ℝ)*Real.log 2 - (oddClock w:ℝ)*Real.log 3 ∧
    0 < r49_wordDefect w ∧ r49_wordDefect w < 1 ∧
    ∃ M : ℝ, 0 < M ∧
      (binaryClock w:ℝ) ≤ M*r49_finiteFactor (runPairCount w) ∧
      (binaryClock w:ℝ)/r49_finiteFactor (runPairCount w) ≤ M ∧
      (binaryClock w:ℝ)/
        (449*Real.exp (kappa*(runPairCount w:ℝ))) < M ∧
      r49_wordDefect w ≤
        (35*(runPairCount w:ℝ)/695)*Real.exp (-M*Real.log 2) := by
  obtain ⟨r,b,hr,hrot,hrw⟩ := cycle_exists_runs h
  have hcycle := rotate_native_cycle h hrot
  obtain ⟨z⟩ := cycle_cuts hr b hcycle
  obtain ⟨hlambda,hd,hd1,⟨V⟩⟩ := r49_native_profile hr b z
  have hK := rotate_preserves_binary hrot
  have hp := rotate_preserves_odd hrot
  have hδw : r49_wordDefect w = delta b := by
    simp only [r49_wordDefect, delta, closingDivisor_eq, hK, hp]
  have hlambda_word :
      (binaryClock w:ℝ)*Real.log 2 - (oddClock w:ℝ)*Real.log 3 = envLambda b := by
    unfold envLambda
    rw [hK,hp]
  have hD : (1:ℤ) ≤ closingDivisor w := by
    have hdInt := native_cycle_positive_closing h
    omega
  have hM := envSaving_pos b V
  have hclock := r49_profile_clock hr b V
  obtain ⟨hfin,hcoarse⟩ := r49_profile_divisions hr b V
  have henv := native_delta_envelope hr b z V
  refine ⟨?_, binaryClock_pos h.1, oddClock_pos h.1, hD, ?_, ?_, ?_,
      maxSaving b V, hM, ?_, ?_, ?_, ?_⟩
  · simpa only [hrw] using hr
  · rw [hlambda_word]; exact hlambda
  · rw [hδw]; exact hd
  · rw [hδw]; exact hd1
  · simpa only [hK,hrw] using hclock
  · simpa only [hK,hrw] using hfin
  · simpa only [hK,hrw] using hcoarse
  · simpa only [hδw,hrw] using henv

-- Convenient finite and coarse defect consequences; no separation theorem.
theorem r49_word_finite_coarse_defect {w : List Gap} (h : NativeCycle w) :
    r49_wordDefect w ≤ (35*(runPairCount w:ℝ)/695) *
      Real.exp (-((binaryClock w:ℝ)/r49_finiteFactor (runPairCount w))*Real.log 2) ∧
    r49_wordDefect w < (35*(runPairCount w:ℝ)/695) *
      Real.exp (-((binaryClock w:ℝ)/
        (449*Real.exp (kappa*(runPairCount w:ℝ))))*Real.log 2) := by
  obtain ⟨hr,_,_,_,_,_,_,M,_,_,hf,hc,he⟩ := r49_word_abstract_run_count h
  have hrR : 0 < (runPairCount w:ℝ) := by exact_mod_cast hr
  have hB : 0 < (35*(runPairCount w:ℝ)/695) := by positivity
  exact ⟨r49_envelope_weaken hB.le hf he,
    r49_envelope_weaken_strict hB hc he⟩

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem r49_headline_p_from_scalar {w : List Gap} (h : NativeCycle w)
    (scalar : ∀ M : ℝ,
      r49_wordDefect w ≤
        (35*(runPairCount w:ℝ)/695)*Real.exp (-M*Real.log 2) →
      M < 101 + 75*log2 (oddClock w:ℝ) +
        log2 (35*(runPairCount w:ℝ)/695)) :
    (binaryClock w : ℝ) /
      (449 * Real.exp (kappa * (runPairCount w : ℝ))) <
    101 + 75 * log2 (oddClock w : ℝ) +
      log2 (35 * (runPairCount w : ℝ) / 695) := by
  obtain ⟨_,_,_,_,_,_,_,M,_,_,_,hc,he⟩ := r49_word_abstract_run_count h
  exact hc.trans (scalar M he)

theorem r49_headline_K_from_p {w : List Gap} (h : NativeCycle w)
    (hpBound :
      (binaryClock w : ℝ) /
        (449 * Real.exp (kappa * (runPairCount w : ℝ))) <
      101 + 75 * log2 (oddClock w : ℝ) +
        log2 (35 * (runPairCount w : ℝ) / 695)) :
    (binaryClock w : ℝ) /
      (449 * Real.exp (kappa * (runPairCount w : ℝ))) <
    101 + 75 * log2 (7 * (binaryClock w : ℝ) / 11) +
      log2 (35 * (runPairCount w : ℝ) / 695) := by
  have hp : 0 < (oddClock w:ℝ) := by exact_mod_cast oddClock_pos h.1
  have hclock : (11:ℝ)*(oddClock w:ℝ) ≤ 7*(binaryClock w:ℝ) := by
    exact_mod_cast clock_inequality w
  have hple : (oddClock w:ℝ) ≤ 7*(binaryClock w:ℝ)/11 := by
    linarith only [hclock]
  have hlog :
      log2 (oddClock w:ℝ) ≤ log2 (7*(binaryClock w:ℝ)/11) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hp hple) r49_log_two_pos.le
  exact hpBound.trans_le (by linarith only [hlog])

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_profile_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_profile_clock

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_finiteFactor_lt_coarse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_finiteFactor_lt_coarse

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_word_abstract_run_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_word_abstract_run_count

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_word_finite_coarse_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_word_finite_coarse_defect

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_headline_p_from_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.r49_headline_p_from_scalar


