-- Prove2me | Definitions.hex_1d.hex_59.Def_CollatzR49NativeEnvelopeCompilerProbe
-- name    : CollatzR49NativeEnvelopeCompilerProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T16:12:03.478335+00:00
-- url     : https://prove2.me/theorems/1d5990b1-6a77-558f-955b-e68731dcdcf3
-- title:
--   Defect envelope from strict native run limbs
-- statement:
--   The actual integral valley and peak limbs and the cyclic drift profile yield the signed universal upper bound on the defect.
-- source:
--   https://github.com/xiangyazi24/ask-gpt-git/blob/91e2e2e02f32b3ba8a457be9183c26d8e54c31eb/drops/Q17054-e4682a58.md

import Definitions.hex_6c.hex_01.Def_CollatzR49CyclicProfileCompilerProbe
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

open scoped BigOperators
namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

noncomputable def rhoU : ℝ := 7 * log2 3 / 11
noncomputable def rhoV : ℝ := 16 / (10 * log2 3)
noncomputable def kappa : ℝ :=
  Real.log rhoU * Real.log rhoV / (Real.log rhoU + Real.log rhoV)

noncomputable def delta {r : ℕ} (b : Runs r) : ℝ :=
  (closingDivisor b.word : ℝ) / (2 : ℝ) ^ binaryClock b.word

-- i supplies only the proof r>0; the value is n mod r.
def envMod {r : ℕ} (i : Fin r) (n : ℕ) : Fin r :=
  ⟨n % r, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def envBack {r : ℕ} (i : Fin r) (k : ℕ) : Fin r :=
  envMod i (i.val + r - k)

-- Chronological suffix of length k, ending immediately BEFORE valley i.
-- Only k≤r is used in the proofs.
noncomputable def envSuffix {r : ℕ} (b : Runs r)
    (i : Fin r) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, drift b (envMod i (i.val + r - k + j))

-- false = valley saving s_i; true = peak saving t_i.
noncomputable def envSaving {r : ℕ} (b : Runs r) (V : Profile b)
    (q : Fin r × Bool) : ℝ :=
  if q.2 then
    16 * (b.c q.1 : ℝ) - alpha * (b.a q.1 : ℝ) - V.val q.1
  else 11 * (b.a q.1 : ℝ) - V.val q.1

theorem envSaving_nonempty {r : ℕ} {b : Runs r} (V : Profile b) :
    (Finset.univ : Finset (Fin r × Bool)).Nonempty := by
  obtain ⟨i, _⟩ := V.trough
  exact ⟨(i, false), Finset.mem_univ _⟩

noncomputable def maxSaving {r : ℕ} (b : Runs r) (V : Profile b) : ℝ :=
  (Finset.univ : Finset (Fin r × Bool)).sup'
    (envSaving_nonempty V) (envSaving b V)

theorem envSaving_attained {r : ℕ} (b : Runs r) (V : Profile b) :
    ∃ q : Fin r × Bool, maxSaving b V = envSaving b V q := by
  obtain ⟨q, _, hq⟩ :=
    Finset.exists_mem_eq_sup' (envSaving_nonempty V) (envSaving b V)
  exact ⟨q, hq⟩

theorem envSaving_pos {r : ℕ} (b : Runs r) (V : Profile b) :
    0 < maxSaving b V := by
  obtain ⟨i, hi⟩ := V.trough
  have ha : 0 < (b.a i : ℝ) := by exact_mod_cast b.a_pos i
  have hs : 0 < envSaving b V (i, false) := by
    simpa [envSaving, hi] using mul_pos (by norm_num : (0 : ℝ) < 11) ha
  have hle : envSaving b V (i, false) ≤ maxSaving b V := by
    unfold maxSaving
    exact Finset.le_sup' (envSaving b V) (Finset.mem_univ _)
  exact hs.trans_le hle

theorem envBack_zero {r : ℕ} (i : Fin r) : envBack i 0 = i := by
  apply Fin.ext
  change (i.val+r-0)%r = i.val
  rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem envBack_full {r : ℕ} (i : Fin r) : envBack i r = i := by
  apply Fin.ext
  change (i.val+r-r)%r = i.val
  rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt i.isLt]

theorem envBack_next {r : ℕ} (i : Fin r) (k : ℕ) (hk : k < r) :
    next (envBack i (k+1)) = envBack i k := by
  apply Fin.ext
  change (((i.val+r-(k+1))%r)+1)%r = (i.val+r-k)%r
  rw [Nat.mod_add_mod]
  have he : i.val+r-(k+1)+1 = i.val+r-k := by omega
  rw [he]

theorem envSuffix_zero {r : ℕ} (b : Runs r) (i : Fin r) :
    envSuffix b i 0 = 0 := by
  simp [envSuffix]

theorem envSuffix_succ {r : ℕ} (b : Runs r) (i : Fin r)
    (k : ℕ) (hk : k < r) :
    envSuffix b i (k+1) =
      envSuffix b i k + drift b (envBack i (k+1)) := by
  unfold envSuffix
  rw [Finset.sum_range_succ']
  change (∑ j ∈ Finset.range k,
      drift b (envMod i (i.val+r-(k+1)+(j+1)))) +
        drift b (envBack i (k+1)) =
    (∑ j ∈ Finset.range k,
      drift b (envMod i (i.val+r-k+j))) +
        drift b (envBack i (k+1))
  apply congrArg (fun x : ℝ => x + drift b (envBack i (k+1)))
  apply Finset.sum_congr rfl
  intro j _
  have he : i.val+r-(k+1)+(j+1) = i.val+r-k+j := by omega
  rw [he]

theorem envSuffix_full {r : ℕ} (hr : 0 < r)
    (b : Runs r) (i : Fin r) :
    envSuffix b i r = ∑ j : Fin r, drift b j := by
  letI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  calc
    envSuffix b i r =
        ∑ j ∈ Finset.range r, drift b (envMod i (i.val+j)) := by
      unfold envSuffix
      apply Finset.sum_congr rfl
      intro j _
      rw [show i.val+r-r+j = i.val+j by omega]
    _ = ∑ j : Fin r, drift b (envMod i (i.val+j.val)) :=
      (Fin.sum_univ_eq_sum_range
        (fun j : ℕ => drift b (envMod i (i.val+j))) r).symm
    _ = ∑ j : Fin r, drift b j := by
      apply Fintype.sum_equiv (Equiv.addLeft i)
      intro j
      have he : envMod i (i.val+j.val) = i+j := by
        apply Fin.ext
        rfl
      exact congrArg (drift b) he

noncomputable def envE (s : ℝ) : ℝ := Real.exp (s * Real.log 2)

theorem env_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem envE_pos (s : ℝ) : 0 < envE s := Real.exp_pos _

theorem envE_zero : envE 0 = 1 := by simp [envE]

theorem envE_add (x y : ℝ) : envE (x+y) = envE x * envE y := by
  simp only [envE, add_mul, Real.exp_add]

theorem envE_sub (x y : ℝ) : envE (x-y) = envE x / envE y := by
  simp only [envE, sub_mul, Real.exp_sub]

theorem envE_mono {x y : ℝ} (h : x ≤ y) : envE x ≤ envE y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h env_log2_pos.le)

theorem envE_nat (n : ℕ) : envE (n : ℝ) = (2 : ℝ)^n := by
  simp only [envE, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem envE_alpha (a : ℕ) :
    envE (alpha*(a:ℝ)) = (3:ℝ)^(7*a) / (2:ℝ)^(11*a) := by
  have he : (alpha*(a:ℝ))*Real.log 2 =
      ((7*a:ℕ):ℝ)*Real.log 3 - ((11*a:ℕ):ℝ)*Real.log 2 := by
    unfold alpha log2
    push_cast
    field_simp [env_log2_pos.ne'] <;> ring
  simp only [envE, he, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<3),
    Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem envE_beta (c : ℕ) :
    envE (-(beta*(c:ℝ))) = (3:ℝ)^(10*c) / (2:ℝ)^(16*c) := by
  have he : (-(beta*(c:ℝ)))*Real.log 2 =
      ((10*c:ℕ):ℝ)*Real.log 3 - ((16*c:ℕ):ℝ)*Real.log 2 := by
    unfold beta log2
    push_cast
    field_simp [env_log2_pos.ne'] <;> ring
  simp only [envE, he, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<3),
    Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem env_beta_pos : 0 < beta := by
  have he : envE (-beta) = (3:ℝ)^10 / (2:ℝ)^16 := by
    simpa only [Nat.cast_one, mul_one, Nat.mul_one] using envE_beta 1
  have hlt : envE (-beta) < 1 := by rw [he]; norm_num
  have harg : (-beta)*Real.log 2 < 0 :=
    Real.exp_lt_one_iff.mp hlt
  have hp : 0 < beta*Real.log 2 := by linarith
  exact pos_of_mul_pos_left hp env_log2_pos.le

theorem env_alpha_pos : 0 < alpha := by
  have he : envE alpha = (3:ℝ)^7 / (2:ℝ)^11 := by
    simpa only [Nat.cast_one, mul_one, Nat.mul_one] using envE_alpha 1
  have hlt : 1 < envE alpha := by rw [he]; norm_num
  have hp : 0 < alpha*Real.log 2 := Real.one_lt_exp_iff.mp hlt
  exact pos_of_mul_pos_left hp env_log2_pos.le

theorem env_clock_fin (C : List Gap → ℕ)
    (h0 : C [] = 0)
    (hadd : ∀ u v, C (u ++ v) = C u + C v)
    (n : ℕ) (f : Fin n → List Gap) :
    C ((List.finRange n).flatMap f) = ∑ i : Fin n, C (f i) := by
  induction n with
  | zero =>
    simp only [List.finRange_zero, List.flatMap_nil, h0, Fin.sum_univ_zero]
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      hadd, Fin.sum_univ_succ, ih]

theorem env_binaryClock {r : ℕ} (b : Runs r) :
    binaryClock b.word = ∑ i : Fin r, (11*b.a i+16*b.c i) := by
  calc
    binaryClock b.word =
        ∑ i : Fin r, binaryClock (runBlock (b.a i) (b.c i)) :=
      env_clock_fin binaryClock rfl binaryClock_run_append r _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [runBlock, binaryClock_run_append,
        binaryClock_run_replicate, binaryLength]

theorem env_oddClock {r : ℕ} (b : Runs r) :
    oddClock b.word = ∑ i : Fin r, (7*b.a i+10*b.c i) := by
  calc
    oddClock b.word =
        ∑ i : Fin r, oddClock (runBlock (b.a i) (b.c i)) :=
      env_clock_fin oddClock rfl oddClock_run_append r _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [runBlock, oddClock_run_append,
        oddClock_run_replicate, oddLength]

theorem env_totalDrift_mul {r : ℕ} (b : Runs r) :
    (∑ i : Fin r, drift b i) * Real.log 2 =
      (oddClock b.word : ℝ)*Real.log 3 -
        (binaryClock b.word : ℝ)*Real.log 2 := by
  rw [env_oddClock, env_binaryClock]
  push_cast
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold drift alpha beta log2
  field_simp [env_log2_pos.ne'] <;> ring

theorem env_delta_exp {r : ℕ} (b : Runs r) :
    envE (∑ i : Fin r, drift b i) = 1-delta b := by
  unfold envE
  rw [env_totalDrift_mul, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<3),
    Real.exp_log (by norm_num : (0:ℝ)<2)]
  unfold delta
  rw [closingDivisor_eq]
  push_cast
  have hn : (2:ℝ)^binaryClock b.word ≠ 0 := by positivity
  field_simp [hn] <;> ring

noncomputable def envLambda {r : ℕ} (b : Runs r) : ℝ :=
  (binaryClock b.word : ℝ)*Real.log 2 -
    (oddClock b.word : ℝ)*Real.log 3

theorem env_totalDrift_eq {r : ℕ} (b : Runs r) :
    (∑ i : Fin r, drift b i) = -envLambda b / Real.log 2 := by
  apply (eq_div_iff env_log2_pos.ne').2
  rw [env_totalDrift_mul]
  unfold envLambda
  ring

theorem env_delta_lambda {r : ℕ} (b : Runs r) :
    delta b = 1-Real.exp (-envLambda b) := by
  have h := env_delta_exp b
  unfold envE at h
  rw [env_totalDrift_mul] at h
  have he : (oddClock b.word : ℝ)*Real.log 3 -
      (binaryClock b.word : ℝ)*Real.log 2 = -envLambda b := by
    unfold envLambda
    ring
  rw [he] at h
  linarith

theorem env_suffix_product {r : ℕ} (b : Runs r) (i : Fin r) (k : ℕ) :
    (∏ j ∈ Finset.range k,
      envE (drift b (envMod i (i.val+r-k+j)))) =
      envE (envSuffix b i k) := by
  simp only [envE, envSuffix, Finset.sum_mul, Real.exp_sum]

theorem env_full_product {r : ℕ} (hr : 0 < r) (b : Runs r)
    (i : Fin r) :
    (∏ j ∈ Finset.range r, envE (drift b (envMod i (i.val+j)))) =
      1-delta b := by
  have hp := env_suffix_product b i r
  have he : ∀ j : ℕ, i.val+r-r+j = i.val+j := by
    intro j
    omega
  simp only [he] at hp
  rw [hp, envSuffix_full hr b i, env_delta_exp]

noncomputable def envX {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) : ℝ :=
  (2:ℝ)^(11*b.a i) * (l.u i:ℝ) / 35

noncomputable def envY {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) : ℝ :=
  (2:ℝ)^(16*b.c i) * (l.v i:ℝ) / 35

theorem env_u_lower {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) : (695:ℝ) ≤ (l.u i:ℝ) := by
  have h : (695:ℤ) ≤ l.u i := le_trans (by norm_num) (l.u_lower i)
  exact_mod_cast h

theorem env_v_lower {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) : (695:ℝ) ≤ (l.v i:ℝ) := by
  exact_mod_cast l.v_lower i

theorem envX_pos {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) : 0 < envX l i := by
  have hu : 0 < (l.u i:ℝ) := lt_of_lt_of_le (by norm_num) (env_u_lower l i)
  unfold envX
  positivity

theorem env_ascent {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) :
    envY l i = envE (alpha*(b.a i:ℝ)) * envX l i - 1 := by
  have hj : (3:ℝ)^(7*b.a i)*(l.u i:ℝ) -
      (2:ℝ)^(16*b.c i)*(l.v i:ℝ) = 35 := by
    exact_mod_cast (limb_joins l i).1
  calc
    envY l i = ((3:ℝ)^(7*b.a i)*(l.u i:ℝ)-35)/35 := by
      unfold envY
      linarith
    _ = _ := by
      rw [envE_alpha]
      unfold envX
      have hn : (2:ℝ)^(11*b.a i) ≠ 0 := by positivity
      field_simp [hn] <;> ring

theorem env_descent {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) :
    envX l (next i) = envE (-(beta*(b.c i:ℝ))) * envY l i + 1 := by
  have hj : (2:ℝ)^(11*b.a (next i))*(l.u (next i):ℝ) -
      (3:ℝ)^(10*b.c i)*(l.v i:ℝ) = 35 := by
    exact_mod_cast (limb_joins l i).2
  calc
    envX l (next i) = ((3:ℝ)^(10*b.c i)*(l.v i:ℝ)+35)/35 := by
      unfold envX
      linarith
    _ = _ := by
      rw [envE_beta]
      unfold envY
      have hn : (2:ℝ)^(16*b.c i) ≠ 0 := by positivity
      field_simp [hn] <;> ring

noncomputable def envInject {r : ℕ} (b : Runs r) (i : Fin r) : ℝ :=
  1 - envE (-(beta*(b.c i:ℝ)))

theorem envInject_pos {r : ℕ} (b : Runs r) (i : Fin r) :
    0 < envInject b i := by
  have hc : 0 < (b.c i:ℝ) := by exact_mod_cast b.c_pos i
  have hneg : -(beta*(b.c i:ℝ)) < 0 := neg_neg_of_pos (mul_pos env_beta_pos hc)
  have hlt : envE (-(beta*(b.c i:ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg env_log2_pos)
  exact sub_pos.mpr hlt

theorem envInject_le_one {r : ℕ} (b : Runs r) (i : Fin r) :
    envInject b i ≤ 1 := by
  unfold envInject
  exact sub_le_self _ (envE_pos _).le

theorem env_step {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) :
    envX l (next i) = envE (drift b i)*envX l i + envInject b i := by
  rw [env_descent l i, env_ascent l i]
  unfold drift envInject
  rw [sub_eq_add_neg (alpha*(b.a i:ℝ)) (beta*(b.c i:ℝ)), envE_add]
  ring

theorem env_unroll {r : ℕ} (b : Runs r)
    (X I : Fin r → ℝ)
    (hstep : ∀ j, X (next j) = envE (drift b j)*X j + I j)
    (i : Fin r) (k : ℕ) (hk : k ≤ r) :
    X i = envE (envSuffix b i k)*X (envBack i k) +
      ∑ l ∈ Finset.range k,
        envE (envSuffix b i l)*I (envBack i (l+1)) := by
  induction k with
  | zero =>
    simp only [envSuffix_zero, envE_zero, envBack_zero,
      one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ k ih =>
    have hsmall : k < r := by omega
    have hj := hstep (envBack i (k+1))
    rw [envBack_next i k hsmall] at hj
    calc
      X i = envE (envSuffix b i k)*X (envBack i k) +
          ∑ l ∈ Finset.range k,
            envE (envSuffix b i l)*I (envBack i (l+1)) :=
        ih (by omega)
      _ = envE (envSuffix b i k)*
          (envE (drift b (envBack i (k+1)))*X (envBack i (k+1)) +
            I (envBack i (k+1))) +
          ∑ l ∈ Finset.range k,
            envE (envSuffix b i l)*I (envBack i (l+1)) := by rw [hj]
      _ = _ := by
        rw [envSuffix_succ b i k hsmall, envE_add,
          Finset.sum_range_succ]
        ring

theorem env_lap {r : ℕ} (hr : 0 < r) {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) :
    delta b * envX l i =
      ∑ k ∈ Finset.range r,
        envE (envSuffix b i k)*envInject b (envBack i (k+1)) := by
  have h := env_unroll b (envX l) (envInject b) (env_step l) i r le_rfl
  rw [envBack_full, envSuffix_full hr b i, env_delta_exp] at h
  linear_combination h

theorem env_delta_pos {r : ℕ} (hr : 0 < r)
    {b : Runs r} {z : CycleCuts b} (l : LimbData b z) :
    0 < delta b := by
  let i : Fin r := ⟨0, hr⟩
  have hp : 0 < delta b * envX l i := by
    rw [env_lap hr l i]
    apply Finset.sum_pos
    · intro k _
      exact mul_pos (envE_pos _) (envInject_pos b _)
    · exact ⟨0, Finset.mem_range.mpr hr⟩
  exact pos_of_mul_pos_left hp (envX_pos l i).le

theorem env_lambda_pos {r : ℕ} (hr : 0 < r)
    {b : Runs r} {z : CycleCuts b} (l : LimbData b z) :
    0 < envLambda b := by
  have hp := env_delta_pos hr l
  rw [env_delta_lambda] at hp
  have he : Real.exp (-envLambda b) < 1 := by linarith
  have hn := Real.exp_lt_one_iff.mp he
  linarith

theorem env_valley_bound {r : ℕ} (hr : 0 < r)
    {b : Runs r} {z : CycleCuts b} (l : LimbData b z)
    (V : Profile b) (i : Fin r) :
    delta b * envX l i ≤ (r:ℝ)*envE (V.val i) := by
  rw [env_lap hr l i]
  calc
    (∑ k ∈ Finset.range r,
        envE (envSuffix b i k)*envInject b (envBack i (k+1))) ≤
        ∑ _k ∈ Finset.range r, envE (V.val i) := by
      apply Finset.sum_le_sum
      intro k hk
      have hprof : envSuffix b i k ≤ V.val i :=
        V.suffix_le i ⟨k, Finset.mem_range.mp hk⟩
      calc
        envE (envSuffix b i k)*envInject b (envBack i (k+1)) ≤
            envE (envSuffix b i k)*1 :=
          mul_le_mul_of_nonneg_left (envInject_le_one b _) (envE_pos _).le
        _ = envE (envSuffix b i k) := mul_one _
        _ ≤ envE (V.val i) := envE_mono hprof
    _ = (r:ℝ)*envE (V.val i) := by
      simp [Finset.sum_const, nsmul_eq_mul]

theorem env_peak_bound {r : ℕ} (hr : 0 < r)
    {b : Runs r} {z : CycleCuts b} (l : LimbData b z)
    (V : Profile b) (i : Fin r) :
    delta b * envY l i ≤
      (r:ℝ)*envE (V.val i+alpha*(b.a i:ℝ)) := by
  have hd : 0 ≤ delta b := (env_delta_pos hr l).le
  calc
    delta b * envY l i =
        envE (alpha*(b.a i:ℝ))*(delta b * envX l i)-delta b := by
      rw [env_ascent l i]
      ring
    _ ≤ envE (alpha*(b.a i:ℝ))*(delta b * envX l i) :=
      sub_le_self _ hd
    _ ≤ envE (alpha*(b.a i:ℝ))*((r:ℝ)*envE (V.val i)) :=
      mul_le_mul_of_nonneg_left (env_valley_bound hr l V i) (envE_pos _).le
    _ = _ := by
      rw [envE_add]
      ring

theorem env_floor_bound {d u t v R : ℝ}
    (hd : 0 ≤ d) (hu : (695:ℝ) ≤ u)
    (h : d*(envE t*u/35) ≤ R*envE v) :
    d ≤ (35*R/695)*envE (v-t) := by
  have hp : 0 < envE t := envE_pos t
  have hlow : d*(envE t*695/35) ≤ d*(envE t*u/35) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hp.le) (by norm_num)) hd
  have hprod : d*envE t ≤ (35*R/695)*envE v := by
    calc
      d*envE t = (35/695)*(d*(envE t*695/35)) := by ring
      _ ≤ (35/695)*(R*envE v) :=
        mul_le_mul_of_nonneg_left (hlow.trans h) (by norm_num)
      _ = _ := by ring
  calc
    d ≤ ((35*R/695)*envE v)/envE t := (le_div_iff₀ hp).2 hprod
    _ = (35*R/695)*envE (v-t) := by rw [envE_sub] <;> ring

theorem env_valley_saving {r : ℕ} (hr : 0 < r)
    {b : Runs r} {z : CycleCuts b} (l : LimbData b z)
    (V : Profile b) (i : Fin r) :
    delta b ≤ (35*(r:ℝ)/695)*envE (-(11*(b.a i:ℝ)-V.val i)) := by
  have hh : delta b *
      (envE ((11*b.a i:ℕ):ℝ)*(l.u i:ℝ)/35) ≤
        (r:ℝ)*envE (V.val i) := by
    rw [envE_nat]
    exact env_valley_bound hr l V i
  have h := env_floor_bound (env_delta_pos hr l).le (env_u_lower l i) hh
  have he : V.val i - ((11*b.a i:ℕ):ℝ) =
      -(11*(b.a i:ℝ)-V.val i) := by
    push_cast
    ring
  rw [he] at h
  exact h

theorem env_peak_saving {r : ℕ} (hr : 0 < r)
    {b : Runs r} {z : CycleCuts b} (l : LimbData b z)
    (V : Profile b) (i : Fin r) :
    delta b ≤ (35*(r:ℝ)/695)*
      envE (-(16*(b.c i:ℝ)-alpha*(b.a i:ℝ)-V.val i)) := by
  have hh : delta b *
      (envE ((16*b.c i:ℕ):ℝ)*(l.v i:ℝ)/35) ≤
        (r:ℝ)*envE (V.val i+alpha*(b.a i:ℝ)) := by
    rw [envE_nat]
    exact env_peak_bound hr l V i
  have h := env_floor_bound (env_delta_pos hr l).le (env_v_lower l i) hh
  have he : (V.val i+alpha*(b.a i:ℝ))-((16*b.c i:ℕ):ℝ) =
      -(16*(b.c i:ℝ)-alpha*(b.a i:ℝ)-V.val i) := by
    push_cast
    ring
  rw [he] at h
  exact h

-- The signed theorem, exactly the requested statement.
theorem native_delta_envelope {r : ℕ} (hr : 0 < r) (b : Runs r)
    (z : CycleCuts b) (V : Profile b) :
    delta b ≤ (35 * (r : ℝ) / 695) *
      Real.exp (-(maxSaving b V) * Real.log 2) := by
  obtain ⟨l⟩ := native_limbs hr b z
  obtain ⟨⟨i, flag⟩, hmax⟩ := envSaving_attained b V
  rw [hmax]
  cases flag with
  | false =>
    exact env_valley_saving hr l V i
  | true =>
    exact env_peak_saving hr l V i

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.env_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.env_lap

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.native_delta_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.native_delta_envelope


