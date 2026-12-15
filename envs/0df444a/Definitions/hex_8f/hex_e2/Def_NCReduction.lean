-- Prove2me | Definitions.hex_8f.hex_e2.Def_NCReduction
-- name    : NCReduction
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:07:06.278996+00:00
-- url     : https://prove2.me/theorems/8fe219e1-35d5-5eaf-a5a9-139cc4a138c5
-- title:
--   From finite permutation tests to bounds on capacity estimators
-- statement:
--   A growth bound on the simulation scale and uniform control of the entropy at each blocklength yield two approximation obstructions. An estimator with sublogarithmic error would decide the test in the unrestricted problem. Under a prescribed bound on the difference between Holevo and coherent information per use, the corresponding error scale is the square root of the logarithm. The argument takes the three construction theorems as inputs.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.Losses, Noncomputability.Amplification, Noncomputability.Transfer, Noncomputability.EntropyTest.

import Definitions.hex_28.hex_57.Def_NCChannels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs

/- Noncomputability.Losses -/
section
/-! Uniform absorption of the four losses and passage to arbitrary mixed inputs. -/
noncomputable section
namespace Noncomputability
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo Filter

/-- An explicit threshold independent of n. The factors x^30 and x^10
are absorbed by the x^32 mismatch penalty. -/
theorem Losses.absorb (w : Losses) (x K D : ℝ) (hK : 0 ≤ K) (hD : 0 < D)
    (hx : 1 ≤ x) (hl : 12*K ≤ x) (hm : 2*K*D ≤ x) (h : w.Bounds x K D) :
    w.deletion + w.arrows + w.equality + w.rejection ≤ w.excess + 4*K := by
  have hpos : 0 < x := by linarith
  have simple (a : ℝ) (ha : x ≤ a) : K / a * w.excess ≤ 1/4 * w.excess := by
    apply mul_le_mul_of_nonneg_right _ w.excess_nonneg
    exact (div_le_iff₀ (hpos.trans_le ha)).mpr (by linarith)
  have mismatch : (K * x^30 + K * x^10) * w.mismatches ≤ x^32 / D * w.mismatches := by
    apply mul_le_mul_of_nonneg_right _ w.mismatches_nonneg
    apply (le_div_iff₀ hD).mpr
    calc
      _ ≤ (K * x^30 + K * x^30) * D := by
        have h10 : x^10 ≤ x^30 := pow_le_pow_right₀ hx (by decide)
        exact mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h10 hK)) hD.le
      _ = 2*K*D * x^30 := by ring
      _ ≤ x^2 * x^30 := mul_le_mul_of_nonneg_right
        (hm.trans (le_self_pow₀ hx (by decide))) (by positivity)
      _ = _ := by ring
  have defect : K * x^9 ≤ 2 * x^10 / 12 := by
    have t := mul_le_mul_of_nonneg_right hl (show 0 ≤ x^9 by positivity)
    linarith [show 0 ≤ x^10 by positivity]
  have c := mul_le_mul_of_nonneg_right defect w.cycles_nonneg
  have f := mul_le_mul_of_nonneg_right defect w.missed_nonneg
  have slack := mul_nonneg (show 0 ≤ x^10 by positivity) w.cycles_nonneg
  linarith only [h.deletion, h.arrows, h.equality, h.rejection, mismatch, c, f, slack,
    simple x le_rfl, simple (x^6) (le_self_pow₀ hx (by decide)),
    simple (x^28) (le_self_pow₀ hx (by decide)), simple (x^29) (le_self_pow₀ hx (by decide))]

theorem BellUpper.bound {N : Channel} {T : PermutationTest} {x U : ℝ}
    (h : BellUpper N T x U) (n : ℕ) : N.h n ≤ U + tau x * (1 - T.blockScore n) := by
  obtain ⟨ρ,hρ⟩ := h n
  refine le_trans ?_ hρ
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (minimumEntropy_le (show (positiveTensorPower N.kraus n).output ρ ∈
      (positiveTensorPower N.kraus n).outputs from ⟨_,rfl⟩)) Scalar.log_two_pos.le) (by positivity)

/-- Lower bounds on *all* normalized pure vectors characterize a lower
bound on the mixed-state optimization, including entangled blocks. -/
theorem Channel.le_h_iff (N : Channel) (n : ℕ) (a : ℝ) :
    a ≤ N.h n ↔ ∀ v : N.BlockInput n → ℂ, ∀ hv : ∑ i, Complex.normSq (v i) = 1,
      a ≤ N.bits n (pureState v hv) := by
  letI : NeZero N.input := ⟨N.input_pos.ne'⟩
  have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  simp only [h, bits, le_div_iff₀ hn, le_div_iff₀ Scalar.log_two_pos,
    le_minimumEntropy_iff_pure]

theorem PureAccounting.bound {N : Channel} {T : PermutationTest} {x U K D : ℝ}
    (h : PureAccounting N T x U K D) (hK : 0 ≤ K) (hD : 0 < D)
    (hx : 1 ≤ x) (hl : 12*K ≤ x) (hm : 2*K*D ≤ x) (n : ℕ) :
    U + tau x * (1 - T.blockScore n) - 5*K ≤ N.h n := by
  apply (N.le_h_iff n _).mpr
  intro v hv
  obtain ⟨w,hw,lo⟩ := h n v hv
  linarith only [lo, w.absorb x K D hK hD hx hl hm hw]

theorem tau_tendsto {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun k => tau (x k)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ hx
  filter_upwards [hx.eventually (eventually_ge_atTop 1)] with k hk
  unfold tau
  linarith [show x k ≤ (x k)^9 from le_self_pow₀ hk (by decide)]

theorem eventual_uniform_lower (N : ℕ → Channel) (T : PermutationTest) (x U : ℕ → ℝ)
    (hx : Tendsto x atTop atTop) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 < D)
    (est : ∀ᶠ k in atTop, PureAccounting (N k) T (x k) (U k) K D) :
    ∀ᶠ k in atTop, ∀ n, U k + tau (x k) * (1 - T.blockScore n) - 5*K ≤ (N k).h n := by
  filter_upwards [est, hx.eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop (12*K)), hx.eventually (eventually_ge_atTop (2*K*D))]
    with k hk h1 h2 h3
  exact hk.bound hK hD h1 h2 h3

end Noncomputability
end
end

/- Noncomputability.Amplification -/
section
/-!
# Precision amplification without an effective convergence modulus

If the relevant dimension scale grows at most linearly in the repetition
count for each fixed channel, little-oh errors can be absorbed. The
constant in the growth estimate may depend arbitrarily on the channel.
-/

noncomputable section
namespace Noncomputability
open Asymptotics Filter Nat.Partrec

/-- The single bound on the required repetition count is existential.
The dimension sequence can even return to small dimensions infinitely often. -/
theorem exists_accurate_power (e f : ℕ → ℝ) (ho : e =o[atTop] f)
    (d : ℕ → ℕ) (A : ℝ) (ha : 0 < A)
    (hg : ∀ r, ‖f (d r)‖ ≤ A * ((r : ℝ) + 1)) :
    ∃ r, e (d r) ≤ (r : ℝ) + 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ho.def (inv_pos.mpr ha))
  obtain ⟨K,hK⟩ := ((Set.finite_Iio N).image e).bddAbove
  obtain ⟨r,hr⟩ := exists_nat_gt K
  refine ⟨r, ?_⟩
  by_cases h : N ≤ d r
  · calc
      e (d r) ≤ ‖e (d r)‖ := by rw [Real.norm_eq_abs]; apply le_abs_self
      _ ≤ A⁻¹ * ‖f (d r)‖ := hN _ h
      _ ≤ A⁻¹ * (A * ((r : ℝ)+1)) := mul_le_mul_of_nonneg_left (hg r) (by positivity)
      _ = _ := inv_mul_cancel_left₀ ha.ne' _
  · exact (hK (show e (d r) ∈ e '' Set.Iio N from
        ⟨d r, Nat.lt_of_not_ge h, rfl⟩)).trans (by linarith)

/-- Section VII, allowing a one-bit approximation of the threshold, a
constant transfer loss and a dimension-dependent error. All comparisons
in the search are made using computable fractions. -/
theorem no_amplified_estimates (H U : Code × ℕ → ℝ) (hu : UnitApprox U)
    (yes : ∀ c : Code, (c.eval 0).Dom → ∀ k, H (c,k) ≤ U (c,k))
    (no : ∀ c : Code, ¬(c.eval 0).Dom → ∀ B : ℝ, ∃ k, U (c,k) + B < H (c,k))
    (e f : ℕ → ℝ) (he : UnitApprox e) (ho : e =o[atTop] f)
    (d : (Code × ℕ) × ℕ → ℕ) (hd : Computable d)
    (hg : ∀ i : Code × ℕ, ∃ A : ℝ, 0 < A ∧ ∀ r, ‖f (d (i,r))‖ ≤ A * ((r : ℝ)+1))
    (x : (Code × ℕ) × ℕ → ℝ) (hx : Named x) (δ : ℝ)
    (herr : ∀ t, |x t - ((t.2 + 1 : ℕ) : ℝ) * H t.1| ≤ e (d t) + δ) :
    False := by
  change ∀ t, |x t - copies t * H t.1| ≤ e (d t) + δ at herr
  obtain ⟨u,hu',eu⟩ := hu
  obtain ⟨v,hv,ev⟩ := he
  obtain ⟨m,hm⟩ := exists_nat_gt (δ + 1)
  let y (t : Trial) := x t - copies t * u t.1
  let b (t : Trial) := v (d t) + (m : ℝ) + copies t
  have hy : Named y := hx.sub ((hu'.comp Computable.fst).scale copies_computable)
  have hb : Named b := ((hv.comp hd).add (Named.const m)).add (Named.nat copies_computable)
  apply no_separating_observations (fun i => H i - U i) _ _ y b hy hb _ ((m : ℝ)+3)
  · intro i
    obtain ⟨A,hA,hg'⟩ := hg i
    obtain ⟨r,hr⟩ := exists_accurate_power e f ho (fun r => d (i,r)) A hA hg'
    refine ⟨r, ?_⟩
    have h₁ := (abs_le.mp (ev (d (i,r)))).2
    dsimp only [b, copies]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) r]
  · intro c hc k
    exact sub_nonpos.mpr (yes c hc k)
  · intro c hc B
    obtain ⟨k,hk⟩ := no c hc B
    exact ⟨k, by linarith⟩
  · intro t
    have h₁ := abs_le.mp (herr t)
    have h₂ := (abs_le.mp (ev (d t))).1
    have h₃ := mul_le_mul_of_nonneg_left (eu t.1) (copies_pos t).le
    rw [← abs_of_pos (copies_pos t), ← abs_mul, abs_of_pos (copies_pos t)] at h₃
    have h₄ := abs_le.mp h₃
    dsimp only [y, b]
    apply abs_le.mpr
    constructor <;> linarith

end Noncomputability
end
end

/- Noncomputability.Transfer -/
section
/-! Consequences of the finite-block sharing inequalities for partial estimators. -/

noncomputable section
namespace Noncomputability
open Asymptotics Filter Nat.Partrec Nonadditivity

theorem Described.dim {α : Type} [Primcodable α] {N : α → Channel}
    (h : Described N) : Computable fun i => (N i).dim := by
  obtain ⟨s,hs,enc⟩ := h
  exact (MatrixCode.dim_computable.comp hs).of_eq fun i => (enc i).dim

theorem Described.comp {α β : Type} [Primcodable α] [Primcodable β] {N : α → Channel}
    {f : β → α} (h : Described N) (hf : Computable f) : Described fun i => N (f i) := by
  obtain ⟨s,hs,enc⟩ := h
  exact ⟨_, hs.comp hf, fun i => enc (f i)⟩

theorem Channel.h_le_output (N : Channel) (n : ℕ) :
    N.h n ≤ Scalar.log2 N.output := by
  have hc := (N.q_nonneg n).trans ((N.q_le_p n).trans (N.p_le_c n))
  linarith [N.c_add_h_le_log_output n]

/-- Both the finite-block promise and the regularized interval are
consequences of the same two inequalities. -/
theorem Channel.sharing_bounds (N M : Channel) (a L δ : ℝ) (hL : 1 ≤ L)
    (width : Scalar.log2 N.output + 1 ≤ δ * L)
    (hq : ∀ n, a - N.h n ≤ M.q n)
    (hc : ∀ n, M.c n ≤ a - N.h n + (N.h n + 1) / L) :
    CloseRates δ M ∧ a - N.hInf ≤ M.Q ∧ M.C ≤ a - N.hInf + δ := by
  have hL' : 0 < L := by linarith
  have bound (x : ℝ) (hx : x ≤ Scalar.log2 N.output) : (x + 1) / L ≤ δ :=
    (div_le_iff₀ hL').mpr (by linarith)
  obtain ⟨lo,_,_,hi⟩ := N.regularize_transfer M a L hL hq hc
  refine ⟨?_, lo, hi.trans (add_le_add_right (bound _ ((N.hInf_le_h 0).trans
    (N.h_le_output 0))) _)⟩
  intro n
  linarith [hq n, hc n, bound _ (N.h_le_output n)]

theorem HasSharing.interval {N : Stage → Channel} {δ : ℝ} (h : HasSharing N δ)
    (F : Channel → ℝ) (hf : ∀ T, T.Q ≤ F T ∧ F T ≤ T.C) :
    ∃ (M : Trial → Channel) (A : Trial → ℝ), Described M ∧ Named A ∧
      (∀ t, CloseRates δ (M t)) ∧
      (∀ t, A t - F (M t) ≤ ((N t.1).power t.2).hInf ∧
        ((N t.1).power t.2).hInf ≤ A t - F (M t) + δ) ∧
      (∀ i : Stage, ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ,
        ‖sqrtLogScale (M (i,r)).dim‖ ≤ K * ((r : ℝ) + 1)) := by
  obtain ⟨M,a,L,hM,ha,hL,width,hq,hc,growth⟩ := h
  have endpoints (t : Trial) := ((N t.1).power t.2).sharing_bounds (M t) (a t) (L t) δ
    (hL t) (width t) (hq t) (hc t)
  refine ⟨M,_,hM,Named.nat ha, fun t => (endpoints t).1, ?_, ?_⟩
  · intro t
    obtain ⟨_,lo,hi⟩ := endpoints t
    obtain ⟨q,c⟩ := hf (M t)
    constructor <;> linarith
  · intro i
    obtain ⟨K,hK,hg⟩ := growth i
    refine ⟨K,hK,fun r => ?_⟩
    rw [sqrtLogScale, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_left (by positivity)).mpr (hg r)

/-- The error can depend on the actual input dimension of each trial. -/
theorem no_estimator_promised (N : Stage → Channel) (U : Stage → ℝ) (hu : UnitApprox U)
    (yes : ∀ c : Code, (c.eval 0).Dom → ∀ k, (N (c,k)).hInf ≤ U (c,k))
    (no : ∀ c : Code, ¬(c.eval 0).Dom → ∀ B : ℝ, ∃ k, U (c,k) + B < (N (c,k)).hInf)
    (δ : ℝ) (sharing : HasSharing N δ)
    (e : ℕ → ℝ) (he : UnitApprox e) (ho : e =o[atTop] sqrtLogScale)
    (F : Channel → ℝ) (hf : ∀ T, T.Q ≤ F T ∧ F T ≤ T.C) :
    ¬Estimable F e (CloseRates δ) := by
  intro h
  obtain ⟨M,A,hm,ha,hp,hi,hg⟩ := sharing.interval F hf
  have hd := hm.dim
  obtain ⟨s,hs,enc⟩ := hm
  obtain ⟨x,hx,err⟩ := h.restrict M s hs enc hp
  apply no_amplified_estimates (fun i => (N i).hInf) U hu yes no e _ he ho _ hd hg _
    (ha.sub hx) δ
  intro t
  obtain ⟨lo,up⟩ := hi t
  rw [Channel.hInf_power] at lo up
  have hx' := abs_le.mp (err t)
  apply abs_le.mpr
  constructor <;> linarith

end Noncomputability
end
end

/- Noncomputability.EntropyTest -/
section
/-!
# The regularization step of Section VII

All estimates here are on actual minimum output entropies. An upper
bound holds at every admissible scale and each blocklength. The converse
may start at a different scale for each test, but must then hold for all
blocklengths simultaneously.
-/

noncomputable section
namespace Noncomputability
open Nat.Partrec Filter

/-- Tight upper bound without presuming the supremum over actions is attained. -/
theorem regularize_upper (N : Channel) (T : PermutationTest) (U a : ℝ)
    (ha : 0 < a) (upper : ∀ n, N.h n ≤ U + a * (1 - T.blockScore n)) :
    N.hInf ≤ U + a * (1 - T.value) := by
  have hs : T.value ≤ (U + a - N.hInf) / a := by
    apply ciSup_le
    intro n
    apply (le_div_iff₀ ha).mpr
    linarith [N.hInf_le_h n, upper n]
  linarith [(le_div_iff₀ ha).mp hs]

theorem regularize_lower (N : Channel) (T : PermutationTest) (U a K : ℝ)
    (ha : 0 ≤ a) (lower : ∀ n, U + a * (1 - T.blockScore n) - K ≤ N.h n) :
    U + a * (1 - T.value) - K ≤ N.hInf := by
  refine le_csInf (Set.range_nonempty N.h) ?_
  rintro _ ⟨n, rfl⟩
  linarith [lower n, mul_le_mul_of_nonneg_left (T.blockScore_le_value n) ha]

/-- Index k enumerates admissible scales. U includes the explicit
upper-bound slack of (19). Thus K may also absorb this slack. -/
theorem stage_separation
    (T : Code → PermutationTest) (perfect : ∀ c, (c.eval 0).Dom ↔ (T c).value = 1)
    (N : Stage → Channel) (U a : Stage → ℝ)
    (positive : ∀ i, 0 < a i)
    (unbounded : ∀ c, Tendsto (fun k => a (c,k)) atTop atTop)
    (upper : ∀ i n, (N i).h n ≤ U i + a i * (1 - (T i.1).blockScore n))
    (lower : ∀ c, ∃ K : ℝ, ∀ᶠ k in atTop, ∀ n,
      U (c,k) + a (c,k) * (1 - (T c).blockScore n) - K ≤ (N (c,k)).h n) :
    (∀ c : Code, (c.eval 0).Dom → ∀ k, (N (c,k)).hInf ≤ U (c,k)) ∧
    (∀ c : Code, ¬(c.eval 0).Dom → ∀ B : ℝ, ∃ k, U (c,k) + B < (N (c,k)).hInf) := by
  constructor
  · intro c hc k
    have h := regularize_upper (N (c,k)) (T c) _ _ (positive (c,k)) (upper (c,k))
    simpa only [(perfect c).mp hc, sub_self, mul_zero, add_zero] using h
  · intro c hc B
    have gap : 0 < 1 - (T c).value :=
      sub_pos.mpr (lt_of_le_of_ne (T c).value_le_one (mt (perfect c).mpr hc))
    obtain ⟨K,hK⟩ := lower c
    obtain ⟨k,hk,large⟩ := (hK.and ((unbounded c).eventually
      (eventually_gt_atTop ((B + K) / (1 - (T c).value))))).exists
    refine ⟨k, lt_of_lt_of_le ?_ (regularize_lower _ (T c) _ _ _ (positive (c,k)).le hk)⟩
    linarith [(div_lt_iff₀ gap).mp large]

/-- Conditional corollary of (19) and the all-blocklength converse.
Even recognizing a strict lower cut would enumerate the nonhalting machines. -/
theorem not_re_lower_cut (T : Code → PermutationTest)
    (perfect : ∀ c, (c.eval 0).Dom ↔ (T c).value = 1)
    (N : Stage → Channel) (U a : Stage → ℝ)
    (positive : ∀ i, 0 < a i)
    (unbounded : ∀ c, Tendsto (fun k => a (c,k)) atTop atTop)
    (upper : ∀ i n, (N i).h n ≤ U i + a i * (1 - (T i.1).blockScore n))
    (lower : ∀ c, ∃ K : ℝ, ∀ᶠ k in atTop, ∀ n,
      U (c,k) + a (c,k) * (1 - (T c).blockScore n) - K ≤ (N (c,k)).h n) :
    ¬REPred fun i => U i < (N i).hInf := by
  obtain ⟨yes,no⟩ := stage_separation T perfect N U a positive unbounded upper lower
  apply not_re_of_halting_separation
  · exact fun c h k => (yes c h k).not_gt
  · intro c hc
    simpa only [add_zero] using no c hc 0

end Noncomputability
end
end

/- Noncomputability.Reduction -/
section
/-!
# Reduction of Theorem 1 to finite channel constructions

The amplified channel used under the promise depends on the repetition
count. Without the promise the sharing construction is applied just once,
before taking powers. The latter order gives the stronger error scale.
-/

noncomputable section
namespace Noncomputability
open Asymptotics Filter Nat.Partrec

theorem Described.powers {α : Type} [Primcodable α] {M : α → Channel}
    (hm : Described M) : Described fun t : α × ℕ => (M t.1).power t.2 := by
  obtain ⟨s,hs,enc⟩ := hm
  exact encodes_power M s hs enc

theorem log_power_bound (T : Channel) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, ‖logScale (T.power r).dim‖ ≤ K * ((r : ℝ)+1) := by
  refine ⟨‖Real.log T.dim‖ + 1, by positivity, fun r => ?_⟩
  rw [T.power_dim, logScale, Nat.cast_pow, Real.log_pow, norm_mul, Real.norm_natCast]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

/-- On powers of a described family the program supplies rational
values approximating a multiple of the single-channel rate. -/
theorem Estimable.on_powers {e : ℕ → ℝ} {F : Channel → ℝ}
    (h : Estimable F e AllChannels)
    (scale : ∀ T : Channel, ∀ r, F (T.power r) = ((r + 1 : ℕ) : ℝ) * F T)
    (M : Stage → Channel)
    (powers : Described fun t : Trial => (M t.1).power t.2) :
    ∃ x : Trial → ℝ, Named x ∧
      ∀ t, |x t - copies t * F (M t.1)| ≤ e ((M t.1).power t.2).dim := by
  obtain ⟨s,hs,enc⟩ := powers
  obtain ⟨x,hx,err⟩ := h.restrict _ _ hs enc (fun _ => trivial)
  exact ⟨x,hx, fun t => by simpa only [scale, copies] using err t⟩

section
variable (N : Stage → Channel) (U : Stage → ℝ) (hu : UnitApprox U)
    (yes : ∀ c : Code, (c.eval 0).Dom → ∀ k, (N (c,k)).hInf ≤ U (c,k))
    (no : ∀ c : Code, ¬(c.eval 0).Dom → ∀ B : ℝ, ∃ k, U (c,k) + B < (N (c,k)).hInf)
    (e : ℕ → ℝ) (he : UnitApprox e) (ho : e =o[atTop] logScale)

include hu yes no he ho

theorem no_entropy_estimator (desc : Described N) :
    ¬Estimable Channel.hInf e AllChannels := by
  intro h
  obtain ⟨x,hx,err⟩ := h.on_powers Channel.hInf_power N desc.powers
  apply no_amplified_estimates (fun i => (N i).hInf) U hu yes no e _ he ho _ desc.powers.dim
    (fun i => log_power_bound (N i)) x hx 0
  simpa only [add_zero, copies] using err

theorem no_capacity_estimator
    (share : HasSharing N 1) (F : Channel → ℝ) (hf : ∀ T, T.Q ≤ F T ∧ F T ≤ T.C)
    (scale : ∀ T : Channel, ∀ r, F (T.power r) = ((r + 1 : ℕ) : ℝ) * F T) :
    ¬Estimable F e AllChannels := by
  intro h
  obtain ⟨W,A,hW,ha,_,hi,_⟩ := share.interval F hf
  let base (i : Stage) : Trial := (i,0)
  have hb : Computable base := Computable.id.pair (Computable.const 0)
  let M (i : Stage) := W (base i)
  let H (i : Stage) := A (base i) - F (M i)
  have near (i : Stage) : H i ≤ (N i).hInf ∧ (N i).hInf ≤ H i + 1 := by
    simpa [H, M, base, Channel.hInf_power] using hi (base i)
  have hp := (hW.comp hb).powers
  obtain ⟨x,hx,err⟩ := h.on_powers scale M hp
  let y (t : Trial) := copies t * A (base t.1) - x t
  have hy : Named y := (((ha.comp hb).comp Computable.fst).scale copies_computable).sub hx
  apply no_amplified_estimates H U hu _ _ e _ he ho _ hp.dim
    (fun i => log_power_bound (M i)) y hy 0
  · intro t
    dsimp only [y, H, copies]
    rw [mul_sub, sub_sub_sub_cancel_left, abs_sub_comm, add_zero]
    exact err t
  · exact fun c hc k => (near _).1.trans (yes c hc k)
  · intro c hc B
    obtain ⟨k,hk⟩ := no c hc (B + 1)
    exact ⟨k, by linarith [(near (c,k)).2]⟩

end

theorem quantum_interval (T : Channel) : T.Q ≤ T.Q ∧ T.Q ≤ T.C :=
  ⟨le_rfl, T.Q_le_P.trans T.P_le_C⟩

theorem private_interval (T : Channel) : T.Q ≤ T.P ∧ T.P ≤ T.C :=
  ⟨T.Q_le_P, T.P_le_C⟩

theorem classical_interval (T : Channel) : T.Q ≤ T.C ∧ T.C ≤ T.C :=
  ⟨T.Q_le_P.trans T.P_le_C, le_rfl⟩

section
variable (T : Code → PermutationTest) (perfect : ∀ c, (c.eval 0).Dom ↔ (T c).value = 1)
    (N : Stage → Channel) (U a : Stage → ℝ) (hu : UnitApprox U)
    (positive : ∀ i, 0 < a i)
    (unbounded : ∀ c, Tendsto (fun k => a (c,k)) atTop atTop)
    (upper : ∀ i n, (N i).h n ≤ U i + a i * (1 - (T i.1).blockScore n))
    (lower : ∀ c, ∃ K : ℝ, ∀ᶠ k in atTop, ∀ n,
      U (c,k) + a (c,k) * (1 - (T c).blockScore n) - K ≤ (N (c,k)).h n)
include perfect hu positive unbounded upper lower

/-- Both directions of the finite entropy comparison are hypotheses here.
Only the one-bit approximation of the computable error is needed. -/
theorem reduction (desc : Described N) (share : HasSharing N 1)
    (e : ℕ → ℝ) (he : UnitApprox e) (ho : e =o[atTop] logScale) :
    ¬Estimable Channel.Q e AllChannels ∧
    ¬Estimable Channel.P e AllChannels ∧
    ¬Estimable Channel.C e AllChannels ∧
    ¬Estimable Channel.hInf e AllChannels := by
  obtain ⟨yes,no⟩ := stage_separation T perfect N U a positive unbounded upper lower
  have H := no_capacity_estimator N U hu yes no e he ho share
  exact ⟨H _ quantum_interval Channel.Q_power, H _ private_interval Channel.P_power,
    H _ classical_interval Channel.C_power,
    no_entropy_estimator N U hu yes no e he ho desc⟩

theorem reduction_promised (δ : ℝ) (share : HasSharing N δ)
    (e : ℕ → ℝ) (he : UnitApprox e) (ho : e =o[atTop] sqrtLogScale) :
    ¬Estimable Channel.Q e (CloseRates δ) ∧
    ¬Estimable Channel.P e (CloseRates δ) ∧
    ¬Estimable Channel.C e (CloseRates δ) := by
  obtain ⟨yes,no⟩ := stage_separation T perfect N U a positive unbounded upper lower
  have H := no_estimator_promised N U hu yes no δ share e he ho
  exact ⟨H _ quantum_interval, H _ private_interval, H _ classical_interval⟩
end

end Noncomputability
end
end

/- Noncomputability.Assembly -/
section
/-! Theorem 1 conditional on the three open construction problems. -/

namespace Noncomputability
open Filter Asymptotics Nat.Partrec

theorem from_constructions (tests : HardTests) (entropy : EntropyConstruction)
    (sharing : SharingConstruction) :
    (∀ e : ℕ → ℝ, Effective e → e =o[atTop] logScale →
      ¬Estimable Channel.Q e AllChannels ∧ ¬Estimable Channel.P e AllChannels ∧
      ¬Estimable Channel.C e AllChannels ∧ ¬Estimable Channel.hInf e AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ e : ℕ → ℝ, Effective e → e =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q e (CloseRates δ) ∧ ¬Estimable Channel.P e (CloseRates δ) ∧
      ¬Estimable Channel.C e (CloseRates δ)) := by
  obtain ⟨T,hT,perfect⟩ := tests
  obtain ⟨N,U,x,desc,hu,hx,growth,bell,accounting⟩ := entropy T hT
  let a := fun i => tau (x i)
  have positive : ∀ i, 0 < a i := by
    intro i
    have : 0 < x i := lt_of_lt_of_le zero_lt_one (hx i)
    unfold a tau
    positivity
  have large (c : Code) : Tendsto (fun k => a (c,k)) atTop atTop :=
    tau_tendsto (growth c)
  have upper (i : Stage) (n : ℕ) := (bell i).bound n
  have lower (c : Code) : ∃ K : ℝ, ∀ᶠ k in atTop, ∀ n,
      U (c,k) + a (c,k) * (1 - (T c).blockScore n) - K ≤ (N (c,k)).h n := by
    obtain ⟨K,D,hK,hD,est⟩ := accounting c
    exact ⟨5*K, eventual_uniform_lower (fun k => N (c,k)) (T c)
      (fun k => x (c,k)) (fun k => U (c,k)) (growth c) K D hK hD est⟩
  constructor
  · intro e he ho
    have one : HasSharing N 1 := by simpa using sharing N desc 1 zero_lt_one
    exact reduction T perfect N U a hu positive large upper lower desc one e he.unitApprox ho
  · intro δ hd e he ho
    exact reduction_promised T perfect N U a hu positive large upper lower δ
      (sharing N desc δ hd) e he.unitApprox ho

end Noncomputability
end


