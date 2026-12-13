-- Prove2me | Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
-- name    : DSubmissionAdaptiveEnvelopeTransfer
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:53:10.492623+00:00
-- url     : https://prove2.me/theorems/4205796d-bac7-51d5-827e-8a006a94412e
-- title:
--   D module Submission.AdaptiveEnvelopeTransfer
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

/-! The monotone-rate compiler supplies an actual order and solver in the
verifier's RAM from one width-uniform Walsh program. The outer beat count
costs two units in the coefficient of the subpower exponential. -/
namespace OAI.PowerSaving.AdaptiveEnvelope
open RAM RAM.Bench Modulus ReelKit Filter Asymptotics Real Timing
noncomputable section

def dftTime (C : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * sqrt (logN n) * exp (C * slack (logLogN n))

lemma slack_double {t : ℝ} (ht : 0 ≤ t) : slack (2*t) ≤ 2 * slack t := by
  have hlog : log (1+2*t) ≤ 2 * log (1+t) := by
    rw [← Nat.cast_two (R := ℝ), ← log_pow]
    exact log_le_log (by norm_num; linarith) (by norm_num; nlinarith [sq_nonneg t])
  have hs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*t by linarith)
  have h1 := Real.sq_sqrt (show 0 ≤ (2*t) * log (1+2*t) from
    mul_nonneg (by linarith) (log_nonneg (by linarith)))
  have h2 := Real.sq_sqrt (show 0 ≤ t * log (1+t) from
    mul_nonneg ht (log_nonneg (by linarith)))
  unfold slack
  nlinarith [sqrt_nonneg (t * log (1+t)), sqrt_nonneg ((2*t) * log (1+2*t))]

lemma beats_absorb {t : ℝ} (ht : 1 ≤ t) : t ^ 2 ≤ exp (2 * slack t) := by
  have hlog := log_nonneg ht
  have hprod : log t * log t ≤ t * log (1+t) :=
    mul_le_mul (by linarith [log_le_sub_one_of_pos (show 0 < t by linarith)])
      (log_le_log (by linarith) (by linarith)) hlog (by linarith)
  have hs : log t ≤ slack t := by
    unfold slack
    exact (le_sqrt (by linarith) (mul_nonneg (by linarith) (log_nonneg (by linarith)))).mpr
      (by nlinarith)
  calc
    t ^ 2 = exp (2 * log t) := by rw [two_mul, exp_add, exp_log (by linarith)]; ring
    _ ≤ _ := exp_le_exp.mpr (by linarith)

/-- The all-length target for the weighted orthogonal cover. -/
def coverTime (C : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ) * sqrt (logN n) * exp (C * sqrt (logLogN n))

def timeWith (F : ℝ → ℝ) (C : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ) * sqrt (logN n) * exp (C * F (logLogN n))

/-- Exactly the growth estimates used by the outer CRT and Bluestein ledger. -/
private structure OuterLoss (F : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ F t
  mono : ∀ {s t}, 0 ≤ s → s ≤ t → F s ≤ F t
  double : ∀ {t}, 0 ≤ t → F (2*t) ≤ 2 * F t
  beats : ∀ {t}, 1 ≤ t → t^2 ≤ exp (2 * F t)

theorem sqrt_outer_loss : OuterLoss sqrt where
  nonneg := sqrt_nonneg
  mono := fun _ h => sqrt_le_sqrt h
  double := by
    intro t _
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right ((sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩) (sqrt_nonneg _)
  beats := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hy := sqrt_pos_of_pos ht0
    have h := log_le_sub_one_of_pos (show 0 < sqrt t / 2 by positivity)
    rw [log_div hy.ne' (by norm_num), log_sqrt ht0.le] at h
    have hlog : log t ≤ sqrt t := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc
      t^2 = exp (2*log t) := by rw [two_mul, exp_add, exp_log ht0]; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)

lemma width_at_axes (n : ℕ) (hn : 0 < n) (hL : 1 ≤ logN n) :
    ((modulusAxes n).l : ℝ) + 1 ≤ 11 * logN n := by
  have hgeo := stack_lim n n hn le_rfl (by omega) hL
  have ha : ((modulusAxes n).l : ℝ) ≤ axisBudget n := by exact_mod_cast (modulusAxes_spec n hn).count
  linarith

lemma ceil_rate_bound {k : ℕ} {L x y : ℝ} (hL : 1 ≤ L)
    (hk : (k:ℝ)+1 ≤ 11*L) (hy : 0 ≤ y) (hxy : x ≤ y) :
    (⌈sqrt ((k:ℝ)+1) * exp x⌉₊ : ℝ) ≤ 8 * sqrt L * exp y := by
  have hks : sqrt ((k:ℝ)+1) ≤ 4 * sqrt L := by
    refine (sqrt_le_sqrt hk).trans ?_
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 11)]
    exact mul_le_mul_of_nonneg_right ((sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩) (sqrt_nonneg _)
  have H := mul_le_mul hks (exp_le_exp.mpr hxy) (exp_pos x).le (by positivity)
  have hs1 : 1 ≤ sqrt L := by simpa using sqrt_le_sqrt hL
  have h1 := mul_le_mul hs1 (one_le_exp hy) zero_le_one (sqrt_nonneg L)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (sqrt_nonneg ((k:ℝ)+1)) (exp_pos x).le)
  nlinarith

lemma rate_at_axes {C : ℝ} {F : ℝ → ℝ} {r : WidthRate}
    (hF : OuterLoss F) (hcost : ∀ k, r.cost k = ⌈sqrt ((k:ℝ)+1) * exp (C * F (log ((k:ℝ)+1)))⌉₊)
    (hc : 0 ≤ C) (n : ℕ) (hn : 0 < n) (hL : 1 ≤ logN n) (ht : log 11 ≤ logLogN n) :
    (r.cost (modulusAxes n).l : ℝ) ≤
      8 * sqrt (logN n) * exp ((2*C) * F (logLogN n)) := by
  let k := (modulusAxes n).l
  have hk := width_at_axes n hn hL
  have hkl : log ((k:ℝ)+1) ≤ 2 * logLogN n := by
    refine (log_le_log (by positivity) hk).trans ?_
    rw [log_mul (by norm_num) (show logN n ≠ 0 by linarith)]
    change log 11 + logLogN n ≤ _
    linarith
  have hk1 : 1 ≤ (k:ℝ)+1 := by linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hs := (hF.mono (log_nonneg hk1) hkl).trans (hF.double (log_nonneg hL))
  rw [hcost]
  apply ceil_rate_bound hL hk (mul_nonneg (by linarith) (hF.nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hs hc]

lemma budget_from_charges {A B : ℝ} {F : ℝ → ℝ} {r : WidthRate}
    (hF : ∀ t, 0 ≤ F t) (hAB : 0 ≤ A+B)
    (hrate : ∀ᶠ n in atTop, (r.cost (modulusAxes n).l : ℝ) ≤
      8 * sqrt (logN n) * exp (A * F (logLogN n)))
    (hbeats : ∀ᶠ n in atTop, (logLogN n)^2 ≤ exp (B * F (logLogN n))) (d : ℕ) :
    ∀ᶠ n in atTop, (budget r d n : ℝ)+1 ≤ 10^36*timeWith F (A+B) n := by
  have hid (n : ℕ) : n ≤ id n ∧ id n ≤ 2*n := ⟨le_rfl, by simp; omega⟩
  filter_upwards [docks_ev hid, polylog_ev hid d, eventually_gt_atTop 0,
    logN_tendsto.eventually_ge_atTop 1, logLogN_tendsto.eventually_ge_atTop 1,
    hrate, hbeats] with n hd hp hn hL ht hr hb
  change IsLargeLen n at hd
  change ((axisBudget n : ℝ)+2)^d ≤ n at hp
  let t := logLogN n
  let L := logN n
  have hvol : ((modulusAxes n).vol : ℝ) ≤ 4*n := by
    exact_mod_cast (modulusAxes_spec n hn).upper.le
  have hscore := score_lim n n hn le_rfl (by omega) hL ht
  have ha : (axisDFTCost r n : ℝ) ≤ (8*4*10^32)*timeWith F (A+B) n := by
    unfold axisDFTCost
    push_cast
    calc
      _ ≤ (10^32 * t^2) * ((4*n)*(8 * sqrt L * exp (A*F t))) :=
        mul_le_mul hscore (mul_le_mul hvol hr (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ ≤ (10^32 * exp (B*F t)) * ((4*n)*(8 * sqrt L * exp (A*F t))) := by gcongr
      _ = _ := by unfold timeWith; dsimp [L,t]; rw [add_mul, exp_add]; ring
  have hbig : (n : ℝ) ≤ timeWith F (A+B) n := by
    unfold timeWith
    have hs1 : 1 ≤ sqrt (logN n) := by simpa using sqrt_le_sqrt hL
    have he1 : 1 ≤ exp ((A+B)*F t) := one_le_exp (mul_nonneg hAB (hF _))
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg n)) he1
      (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ (n:ℝ)*sqrt (logN n))
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold budget
  rw [if_pos hd, Nat.add_zero]
  push_cast
  linarith

lemma budget_bound {C : ℝ} {F : ℝ → ℝ} {r : WidthRate}
    (hF : OuterLoss F) (hcost : ∀ k, r.cost k = ⌈sqrt ((k:ℝ)+1) * exp (C * F (log ((k:ℝ)+1)))⌉₊)
    (hc : 0 ≤ C) (d : ℕ) :
    ∀ᶠ n in atTop, (budget r d n : ℝ)+1 ≤ 10^36*timeWith F (2*C+2) n := by
  apply budget_from_charges hF.nonneg (by linarith) _ _ d
  · filter_upwards [eventually_gt_atTop 0, logN_tendsto.eventually_ge_atTop 1,
      logLogN_tendsto.eventually_ge_atTop (log 11)] with n hn hL ht
    exact rate_at_axes hF hcost hc n hn hL ht
  · exact (logLogN_tendsto.eventually_ge_atTop 1).mono fun n hn => hF.beats hn

lemma totalCost_of_budget {r : WidthRate} {T : ℕ → ℝ}
    (hb : ∀ d, ∀ᶠ n in atTop, (budget r d n : ℝ)+1 ≤ 10^36*T n) (a b : CostWitness) :
    (fun n : ℕ => (totalCost r a b id n : ℝ)) =O[atTop] T := by
  refine isBigO_iff.mpr ⟨(a.c:ℝ)*10^36+10^36+(b.c:ℝ)*10^36, ?_⟩
  filter_upwards [hb a.d, hb b.d] with n ha hb
  have h1 : 1 ≤ 10^36 * T n := by
    linarith [(Nat.cast_nonneg (budget r a.d n) : (0:ℝ) ≤ _)]
  have hv : 0 ≤ T n := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hv]
  unfold totalCost stageCost
  push_cast
  simp only [id_eq] at *
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg a.c : 0 ≤ (a.c:ℝ)),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg b.c : 0 ≤ (b.c:ℝ))]

/-- The coefficient is independent of the length. Both RAM programs, the
root receipt, and all the polynomial word bounds occur in the conclusion. -/
theorem dft_for_profile {C : ℝ} {F : ℝ → ℝ} {r : WidthRate}
    (hF : OuterLoss F) (hcost : ∀ k, r.cost k = ⌈sqrt ((k:ℝ)+1) * exp (C * F (log ((k:ℝ)+1)))⌉₊)
    (hc : 0 ≤ C) (kernel : WalshBridge.Kernel.{0} r) :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] timeWith F (2*C+2) ∧
      ∀ n : ℕ, 0 < n → (run order n).val = AdaptiveEnvelope.order n := by
  have engine : RippleEngine.{0} r :=
    fun _ _ _ k v => WalshBridge.ripple_program_of_walsh k v kernel
  obtain ⟨order, solve, a, b, prog, roots⟩ := dft_program engine
  exact ⟨order, solve, _, prog, totalCost_of_budget (budget_bound hF hcost hc) a b, roots⟩

theorem dft_of_walsh {C : ℝ} (hc : 0 ≤ C) (kernel : WalshBridge.Kernel.{0} (rate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] dftTime (2*C+2) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = AdaptiveEnvelope.order n :=
  dft_for_profile (F:=slack) ⟨fun _ => sqrt_nonneg _, slack_mono, slack_double, beats_absorb⟩
    (fun _ => rfl) hc kernel

/-- The squared iterated logarithm in the outer beat count is absorbed by the
weighted cover's square-root logarithm loss. -/
theorem dft_of_cover_walsh {C : ℝ} (hc : 0 ≤ C) (kernel : WalshBridge.Kernel.{0} (coverRate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] coverTime (2*C+2) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = AdaptiveEnvelope.order n :=
  dft_for_profile sqrt_outer_loss (fun _ => rfl) hc kernel

/-- A constant factor in axis width adds a bounded amount to the square-root
logarithm. Every strictly larger coefficient absorbs this additive cost. -/
lemma cover_axes_margin {C A : ℝ} (hc : 0 ≤ C) (hCA : C < A) :
    ∀ᶠ n in atTop, ((coverRate C hc).cost (modulusAxes n).l : ℝ) ≤
      8 * sqrt (logN n) * exp (A * sqrt (logLogN n)) := by
  filter_upwards [eventually_gt_atTop 0, logN_tendsto.eventually_ge_atTop 1,
    logLogN_tendsto.eventually_ge_atTop ((log 11)^2),
    logLogN_tendsto.eventually_ge_atTop ((C/(A-C))^2)] with n hn hL ht1 ht2
  let t := logLogN n
  let k := (modulusAxes n).l
  have ht : 0 ≤ t := log_nonneg hL
  have hshift : log 11 ≤ sqrt t := le_sqrt_of_sq_le ht1
  have hmargin := (div_le_iff₀ (sub_pos.mpr hCA)).mp
    (le_sqrt_of_sq_le ht2 : C/(A-C) ≤ sqrt t)
  have hk := width_at_axes n hn hL
  have hlog : log ((k:ℝ)+1) ≤ log 11 + t := by
    refine (log_le_log (by positivity) hk).trans_eq ?_
    exact log_mul (by norm_num) (by linarith : logN n ≠ 0)
  have hsi : sqrt (log ((k:ℝ)+1)) ≤ sqrt t + 1 := by
    apply (sqrt_le_iff).2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ht, sqrt_nonneg t]
  apply ceil_rate_bound hL hk (mul_nonneg (hc.trans hCA.le) (sqrt_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hsi hc]

lemma cover_beats_margin {B : ℝ} (hB : 0 < B) :
    ∀ᶠ n in atTop, (logLogN n)^2 ≤ exp (B * sqrt (logLogN n)) := by
  filter_upwards [dwarf logLogN_tendsto 1 (p:=1/2) (c:=B/2) (by norm_num) (by positivity),
    logLogN_tendsto.eventually_gt_atTop 0] with n hb ht
  let t := logLogN n
  have hlog : log t ≤ (B/2)*sqrt t := by simpa [t, sqrt_eq_rpow] using hb
  calc
    t^2 = exp (2 * log t) := by rw [two_mul, exp_add, exp_log ht]; ring
    _ ≤ _ := exp_le_exp.mpr (by change 2 * log t ≤ B * sqrt t; linarith)

lemma cover_budget_margin {C D : ℝ} (hc : 0 ≤ C) (hCD : C < D) (d : ℕ) :
    ∀ᶠ n in atTop, (budget (coverRate C hc) d n : ℝ)+1 ≤ 10^36*coverTime D n := by
  let A := (C+D)/2
  have hA : C < A := by dsimp [A]; linarith
  have hB : 0 < D-A := by dsimp [A]; linarith
  have hb := budget_from_charges sqrt_nonneg (show 0 ≤ A+(D-A) by linarith)
    (cover_axes_margin hc hA) (cover_beats_margin hB) d
  simpa only [add_sub_cancel, timeWith, coverTime] using hb

/-- The same extracted programs and the same natural work bound satisfy the
all-length envelope for every strict coefficient margin. -/
theorem dft_of_cover_walsh_margins {C : ℝ} (hc : 0 ≤ C)
    (h : WalshBridge.Kernel.{0} (coverRate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (∀ D : ℝ, C < D → (fun n : ℕ => (W n : ℝ)) =O[atTop] coverTime D) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = AdaptiveEnvelope.order n := by
  have engine : RippleEngine.{0} (coverRate C hc) :=
    fun _ _ _ k v => WalshBridge.ripple_program_of_walsh k v h
  obtain ⟨p, s, a, b, prog, roots⟩ := dft_program engine
  exact ⟨p, s, _, prog, fun D hD => totalCost_of_budget (cover_budget_margin hc hD) a b, roots⟩

lemma slack_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, slack (logLogN n) ≤ δ * logLogN n := by
  filter_upwards [dwarf logLogN_tendsto 1 (p:=1) (c:=δ^2/2) (by norm_num) (by positivity),
    logLogN_tendsto.eventually_ge_atTop 2] with n hn ht
  let t := logLogN n
  have ht2 : 2 ≤ t := ht
  have hh : log t ≤ (δ^2/2)*t := by simpa [t] using hn
  have hg : log (1+t) ≤ 2*log t := by
    calc
      _ ≤ log (t^2) := log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [log_pow]; norm_num
  apply (sqrt_le_iff).2
  refine ⟨mul_nonneg hδ.le (by linarith), ?_⟩
  change t * log (1+t) ≤ (δ*t)^2
  have hlog : log (1+t) ≤ δ^2*t := by
    calc _ ≤ 2*log t := hg
         _ ≤ 2*((δ^2/2)*t) := mul_le_mul_of_nonneg_left hh (by norm_num)
         _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ t by linarith)]

/-- The explicit all-length envelope is subpower even after taking the outer
beat count into account. The comparison can be applied to a single program's
work bound for every positive slack. -/
theorem subpower {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    dftTime D =O[atTop] (fun n : ℕ => (n:ℝ) * (logN n)^(1/2 + ε)) := by
  let δ := ε/(D+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hcoeff : D*δ ≤ ε := by
    have hd : δ*(D+1) = ε := div_mul_cancel₀ _ (by linarith)
    nlinarith
  apply isBigO_iff.mpr
  refine ⟨1, ?_⟩
  filter_upwards [slack_eventually hδ, logN_tendsto.eventually_ge_atTop 1] with n hs hL
  have hLp : 0 < logN n := by linarith
  have ht : 0 ≤ logLogN n := log_nonneg hL
  have hex : D*slack (logLogN n) ≤ ε*logLogN n := by
    calc _ ≤ D*(δ*logLogN n) := mul_le_mul_of_nonneg_left hs hD
         _ = (D*δ)*logLogN n := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff ht
  rw [Real.norm_of_nonneg (show 0 ≤ dftTime D n by unfold dftTime; positivity),
    Real.norm_of_nonneg (by positivity), one_mul]
  unfold dftTime
  rw [Real.sqrt_eq_rpow, Real.rpow_add hLp, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_def_of_pos hLp]
  exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hex)

theorem coverTime_subpower {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    coverTime D =O[atTop] (fun n : ℕ => (n:ℝ) * (logN n)^(1/2 + ε)) := by
  refine (isBigO_iff.mpr ⟨1, ?_⟩).trans (subpower hD hε)
  filter_upwards [logLogN_tendsto.eventually_ge_atTop (exp 1)] with n hn
  let t := logLogN n
  have ht : 0 ≤ t := (exp_pos 1).le.trans hn
  have hl : 1 ≤ log (1+t) := by
    calc 1 = log (exp 1) := (log_exp _).symm
         _ ≤ log (1+t) := log_le_log (exp_pos _) (by change exp 1 ≤ 1 + logLogN n; linarith)
  have hs : sqrt t ≤ slack t := sqrt_le_sqrt (by simpa using mul_le_mul_of_nonneg_left hl ht)
  unfold coverTime dftTime
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hD)) (by positivity)

/-- The covered bound is strictly smaller for every positive baseline
coefficient, even if the coefficient in the covered bound is large. -/
theorem coverTime_littleO {C D : ℝ} (hC : 0 < C) :
    coverTime D =o[atTop] dftTime C := by
  apply isLittleO_iff.mpr
  intro ε hε
  let R := max 0 ((D+1)/C)
  have hR : 0 ≤ R := le_max_left _ _
  have htarget : D + 1 ≤ C * R := by
    have hr : (D+1)/C ≤ R := le_max_right _ _
    linarith [(div_le_iff₀ hC).mp hr]
  filter_upwards [logLogN_tendsto.eventually_ge_atTop (exp (R^2)),
    logLogN_tendsto.eventually_ge_atTop ((log ε)^2)] with n hn htε
  let t := logLogN n
  have ht : 0 ≤ t := (exp_pos _).le.trans hn
  have hlog : R^2 ≤ log (1+t) := by
    rw [← log_exp (R^2)]
    exact log_le_log (exp_pos _) (by linarith)
  have hsR : R ≤ sqrt (log (1+t)) := le_sqrt_of_sq_le hlog
  have hε' : -log ε ≤ sqrt t := le_sqrt_of_sq_le (by simpa using htε)
  have hscale : D + 1 ≤ C * sqrt (log (1+t)) :=
    htarget.trans (mul_le_mul_of_nonneg_left hsR hC.le)
  have hslack : slack t = sqrt t * sqrt (log (1+t)) := sqrt_mul ht _
  have hex : D * sqrt t ≤ log ε + C * slack t := by
    have hs := mul_le_mul_of_nonneg_right hscale (sqrt_nonneg t)
    rw [hslack]
    nlinarith only [hs, hε']
  unfold coverTime dftTime
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ) * sqrt (logN n) * exp (log ε + C * slack t) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) (by positivity)
    _ = _ := by rw [exp_add, exp_log hε]; dsimp [t]; ring

end
end OAI.PowerSaving.AdaptiveEnvelope


