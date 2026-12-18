-- Prove2me | solution 1 for InterferenceDecision.theorem_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:43:20.633616+00:00
-- url     : https://prove2.me/submissions/ce700c44-b254-4bfc-ae2e-70443e02960a

import Mathlib
import Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB
import Theorems.hex_19.hex_a5.Thm_InterferenceDecision_fmc_lln_irred
import Theorems.hex_51.hex_ff.Thm_InterferenceDecision_conv_inProb_comp2

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace A2p
open InterferenceDecision

/-! ## Matrix facts -/

section mat
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma pow_nonneg' (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) : ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

lemma pow_mono' (A B : Matrix S S ℝ) (hB : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) (n : ℕ) :
    ∀ i j, (B ^ n) i j ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; exact le_rfl
  | succ n ih =>
    intro i j; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul (ih i k) (hBA k j) (hB k j) (le_trans (pow_nonneg' B hB n i k) (ih i k))

lemma exists_pos_of_stoch (P : Matrix S S ℝ) (hP : IsStochastic P) (x : S) : ∃ y, 0 < P x y := by
  by_contra h
  push Not at h
  have : ∑ y, P x y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hP.1 x y)
  rw [hP.2 x] at this; norm_num at this

end mat

/-! ## The joint chain of states and assignments -/

section joint
variable {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (a : ℝ)

/-- The kernel of the joint chain `(X_i, Z_i)`. -/
def J : Matrix (S × Bool) (S × Bool) ℝ :=
  Matrix.of fun p q => E.Pz p.2 p.1 q.1 * bernPmf a q.2

lemma bern_sum (z : Bool → ℝ) : ∑ w, bernPmf a w * z w = a * z true + (1 - a) * z false := by
  simp [bernPmf]

lemma Pa_apply (x y : S) : E.Pa a x y = a * E.P1 x y + (1 - a) * E.P0 x y := by
  simp [MarkovAB.Pa]

lemma sum_bern_Pz (y y' : S) : ∑ w, bernPmf a w * E.Pz w y y' = E.Pa a y y' := by
  rw [bern_sum, Pa_apply]; simp [MarkovAB.Pz]

lemma J_pow (n : ℕ) (p q : S × Bool) :
    (J E a ^ (n + 1)) p q = (E.Pz p.2 * E.Pa a ^ n) p.1 q.1 * bernPmf a q.2 := by
  induction n generalizing q with
  | zero => simp [J]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [ih]
    simp only [J, Matrix.of_apply]
    rw [pow_succ, ← mul_assoc, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sum_bern_Pz E a y q.1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

variable {E a}

lemma Pa_stoch (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsStochastic (E.Pa a) := by
  obtain ⟨_, h0, h1, _, _⟩ := hE
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [Pa_apply]
    have := h1.1 x y; have := h0.1 x y
    nlinarith
  · simp only [Pa_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h1.2 x, h0.2 x]; ring

lemma Pz_stoch (hE : E.Valid) (z : Bool) : IsStochastic (E.Pz z) := by
  obtain ⟨_, h0, h1, _, _⟩ := hE
  cases z <;> simpa [MarkovAB.Pz]

lemma bern_pos (ha0 : 0 < a) (ha1 : a < 1) (z : Bool) : 0 < bernPmf a z := by
  cases z <;> simp [bernPmf] <;> linarith

lemma Pa_irred (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsIrreducible (E.Pa a) := by
  obtain ⟨_, h0, h1, _, hi1⟩ := hE
  intro x x'
  obtain ⟨n, hn⟩ := hi1 x x'
  refine ⟨n, lt_of_lt_of_le ?_ (pow_mono' (E.Pa a) (a • E.P1) ?_ ?_ n x x')⟩
  · rw [smul_pow, Matrix.smul_apply, smul_eq_mul]; positivity
  · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg ha0.le (h1.1 i j)
  · intro i j; simp only [Matrix.smul_apply, smul_eq_mul, Pa_apply]
    have := h0.1 i j; nlinarith

lemma J_stoch (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsStochastic (J E a) := by
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · simp only [J, Matrix.of_apply]
    exact mul_nonneg ((Pz_stoch hE p.2).1 _ _) (bern_pos ha0 ha1 _).le
  · simp only [J, Matrix.of_apply, Fintype.sum_prod_type, ← Finset.mul_sum]
    have : ∑ w : Bool, bernPmf a w = 1 := by simp [bernPmf]
    simp only [this, mul_one, (Pz_stoch hE p.2).2]

lemma J_irred (hE : E.Valid) (ha0 : 0 < a) (ha1 : a < 1) : IsIrreducible (J E a) := by
  intro p q
  obtain ⟨y, hy⟩ := exists_pos_of_stoch _ (Pz_stoch hE p.2) p.1
  obtain ⟨m, hm⟩ := Pa_irred hE ha0 ha1 y q.1
  refine ⟨m + 1, ?_⟩
  rw [J_pow]
  refine mul_pos ?_ (bern_pos ha0 ha1 _)
  rw [Matrix.mul_apply]
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ E.Pz p.2 p.1 k * (E.Pa a ^ m) k q.1 := fun k _ =>
    mul_nonneg ((Pz_stoch hE p.2).1 _ _) (pow_nonneg' _ (Pa_stoch hE ha0 ha1).1 m k q.1)
  exact lt_of_lt_of_le (mul_pos hy hm) (Finset.single_le_sum hnn (Finset.mem_univ y))

/-- The product stationary law `φ_a ⊗ Bernoulli(a)`. -/
def psi (φ : S → ℝ) : S × Bool → ℝ := fun p => φ p.1 * bernPmf a p.2

lemma psi_stat (ha0 : 0 < a) (ha1 : a < 1) (φ : S → ℝ) (hφ : IsStationaryDist (E.Pa a) φ) :
    IsStationaryDist (J E a) (psi (a := a) φ) := by
  obtain ⟨h0, h1, h2⟩ := hφ
  refine ⟨fun p => mul_nonneg (h0 _) (bern_pos ha0 ha1 _).le, ?_, fun q => ?_⟩
  · simp only [psi, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp [bernPmf, h1]
  · simp only [psi, J, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← h2 q.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_bern_Pz E a x q.1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

end joint

/-! ## Generic finite-law helpers -/

section generic
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma probOf_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : Y ≃ X) (w : X → ℝ) (w' : Y → ℝ)
    (hw : ∀ y, w (e y) = w' y) (E : X → Prop) : probOf w E = probOf w' (fun y => E (e y)) := by
  classical
  unfold probOf
  rw [← Equiv.sum_comp e]
  simp only [hw]

lemma convInProb_equiv {Ω' : ℕ → Type*} [∀ N, Fintype (Ω' N)] (w : ∀ N, Ω N → ℝ)
    (w' : ∀ N, Ω' N → ℝ) (e : ∀ N, Ω' N ≃ Ω N) (hw : ∀ N s, w N (e N s) = w' N s)
    (f : ∀ N, Ω N → ℝ) (c : ℝ) (h : ConvInProb w' (fun N s => f N (e N s)) c) :
    ConvInProb w f c := by
  intro ε hε
  have := h ε hε
  simpa only [probOf_equiv (e _) (w _) (w' _) (hw _)] using this

lemma convInProb_eventually (w : ∀ N, Ω N → ℝ) (f g : ∀ N, Ω N → ℝ) (c : ℝ)
    (hfg : ∀ N, 0 < N → ∀ ω, f N ω = g N ω) (h : ConvInProb w f c) : ConvInProb w g c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [hfg N hN]

lemma convInProb_const' (w : ∀ N, Ω N → ℝ) : ConvInProb w (fun N _ => 1 / (N : ℝ)) 0 := by
  classical
  intro ε hε
  have hd : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hd) ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N0] with N hN
  have h1 := hN0 N hN
  rw [Real.dist_eq, sub_zero] at h1
  unfold probOf
  symm
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [if_neg]; rw [sub_zero]; exact not_lt.2 h1.le

/-- `G(t,u,v,e) = (v − u²/t)/(t(t − e))`: one arm of `N·V̂ar_N` in terms of sample averages. -/
noncomputable def G (t u v e : ℝ) : ℝ := (v - u ^ 2 / t) / (t * (t - e))

lemma convInProb_G (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (t u v : ∀ N, Ω N → ℝ)
    (t0 u0 v0 : ℝ) (ht0 : t0 ≠ 0) (ht : ConvInProb w t t0) (hu : ConvInProb w u u0)
    (hv : ConvInProb w v v0) :
    ConvInProb w (fun N ω => G (t N ω) (u N ω) (v N ω) (1 / (N : ℝ))) (G t0 u0 v0 0) := by
  have h1 := conv_inProb_comp2 w hw0 t u t0 u0 (fun x y => y ^ 2 / x)
    (show ContinuousAt (fun p : ℝ × ℝ => p.2 ^ 2 / p.1) (t0, u0) from
      ContinuousAt.div (continuous_snd.pow 2).continuousAt continuous_fst.continuousAt ht0) ht hu
  have h2 := conv_inProb_comp2 w hw0 v _ v0 _ (fun x y => x - y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 - p.2) _ from
      (continuous_fst.sub continuous_snd).continuousAt) hv h1
  have h3 := conv_inProb_comp2 w hw0 t _ t0 0 (fun x y => x * (x - y))
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 * (p.1 - p.2)) _ from
      (continuous_fst.mul (continuous_fst.sub continuous_snd)).continuousAt) ht
    (convInProb_const' w)
  have h4 := conv_inProb_comp2 w hw0 _ _ _ _ (fun x y => x / y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) _ from
      ContinuousAt.div continuous_fst.continuousAt continuous_snd.continuousAt
        (by simp only [sub_zero]; exact mul_ne_zero ht0 ht0)) h2 h3
  exact h4

lemma convInProb_add (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ)
    (c d : ℝ) (hf : ConvInProb w f c) (hg : ConvInProb w g d) :
    ConvInProb w (fun N ω => f N ω + g N ω) (c + d) :=
  conv_inProb_comp2 w hw0 f g c d (fun x y => x + y)
    (show ContinuousAt (fun p : ℝ × ℝ => p.1 + p.2) _ from
      (continuous_fst.add continuous_snd).continuousAt) hf hg

end generic

/-! ## Algebra of one arm of `V̂ar_N` -/

lemma alg (N n U W : ℝ) (hN : 0 < N) :
    N * ((W - 2 * (U / n) * U + (U / n) ^ 2 * n) / (n * (n - 1))) =
      G (n / N) (U / N) (W / N) (1 / N) := by
  unfold G
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hn1 : n = 1
  · subst hn1; simp
  have hn1' : n - 1 ≠ 0 := sub_ne_zero.2 hn1
  have hN' : N ≠ 0 := hN.ne'
  rw [show n / N - 1 / N = (n - 1) / N by ring]
  field_simp
  ring

lemma arm {N : ℕ} (hN : 0 < N) (c Y : Fin N → ℝ) :
    (N : ℝ) * ((∑ i, c i * (Y i - (∑ i, c i * Y i) / (∑ i, c i)) ^ 2) /
        ((∑ i, c i) * ((∑ i, c i) - 1))) =
      G ((∑ i, c i) / N) ((∑ i, c i * Y i) / N) ((∑ i, c i * Y i ^ 2) / N) (1 / N) := by
  have hexp : ∑ i, c i * (Y i - (∑ i, c i * Y i) / (∑ i, c i)) ^ 2 =
      (∑ i, c i * Y i ^ 2) - 2 * ((∑ i, c i * Y i) / (∑ i, c i)) * (∑ i, c i * Y i) +
        ((∑ i, c i * Y i) / (∑ i, c i)) ^ 2 * (∑ i, c i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hexp]
  exact alg _ _ _ _ (by exact_mod_cast hN)

lemma nTreat_eq {N : ℕ} (ζ : Fin N → Bool) : (nTreat ζ : ℝ) = ∑ i, zr (ζ i) := by
  unfold nTreat; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma nCtrl_eq {N : ℕ} (ζ : Fin N → Bool) : (nCtrl ζ : ℝ) = ∑ i, (1 - zr (ζ i)) := by
  unfold nCtrl; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma varHat_eq {N : ℕ} (hN : 0 < N) (Z : Fin N → Bool) (Y : Fin N → ℝ) :
    (N : ℝ) * varHat Z Y =
      G ((∑ i, zr (Z i)) / N) ((∑ i, zr (Z i) * Y i) / N) ((∑ i, zr (Z i) * Y i ^ 2) / N) (1 / N) +
      G ((∑ i, (1 - zr (Z i))) / N) ((∑ i, (1 - zr (Z i)) * Y i) / N)
        ((∑ i, (1 - zr (Z i)) * Y i ^ 2) / N) (1 / N) := by
  rw [← arm hN, ← arm hN, ← mul_add]
  unfold varHat ybar1 ybar0
  rw [nTreat_eq, nCtrl_eq]

/-! ## Transport of the trajectory law to the joint chain -/

section traj
variable {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (a : ℝ)

/-- `(Fin N → S × Bool) ≃ Outcome S N`. -/
def eqv (N : ℕ) : (Fin N → S × Bool) ≃ MarkovAB.Outcome S N where
  toFun s := (fun i => (s i).1, fun i => (s i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv s := rfl
  right_inv p := rfl

/-- Initial law of the joint chain. -/
def nu (μ : S → ℝ) : S × Bool → ℝ := fun p => μ p.1 * bernPmf a p.2

/-- The path weight of the joint chain. -/
noncomputable def pw (μ : S → ℝ) (N : ℕ) (s : Fin N → S × Bool) : ℝ :=
  (if h : 0 < N then nu a μ (s ⟨0, h⟩) else 1) *
    ∏ i : Fin N, if h : (i : ℕ) + 1 < N then J E a (s i) (s ⟨i + 1, h⟩) else 1

lemma traj_eq (μ : S → ℝ) (N : ℕ) (s : Fin N → S × Bool) :
    E.trajWeight a μ N (eqv N s) = pw E a μ N s := by
  cases N with
  | zero => simp [MarkovAB.trajWeight, pw, bernWeight]
  | succ n =>
    simp only [MarkovAB.trajWeight, pw, nu, J, Matrix.of_apply, eqv, Equiv.coe_fn_mk,
      dif_pos (Nat.succ_pos n), bernWeight]
    have split : (∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then
          E.Pz (s i).2 (s i).1 (s ⟨i + 1, h⟩).1 * bernPmf a (s ⟨i + 1, h⟩).2 else 1) =
        (∏ i : Fin (n + 1), if h : (i : ℕ) + 1 < n + 1 then
          E.Pz (s i).2 (s i).1 (s ⟨i + 1, h⟩).1 else 1) *
        ∏ i : Fin (n + 1), (if h : (i : ℕ) + 1 < n + 1 then bernPmf a (s ⟨i + 1, h⟩).2 else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hb : bernPmf a (s 0).2 * ∏ i : Fin (n + 1),
        (if h : (i : ℕ) + 1 < n + 1 then bernPmf a (s ⟨i + 1, h⟩).2 else 1) =
        ∏ i : Fin (n + 1), bernPmf a (s i).2 := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
      have h1 : ∀ i : Fin n, (if h : ((Fin.castSucc i : Fin (n + 1)) : ℕ) + 1 < n + 1 then
          bernPmf a (s ⟨(Fin.castSucc i : ℕ) + 1, h⟩).2 else 1) = bernPmf a (s i.succ).2 :=
        fun i => by rw [dif_pos (by simp)]; rfl
      simp only [h1]
      rw [dif_neg (by simp), mul_one]
    rw [split, ← hb]
    show μ (s ⟨0, _⟩).1 * _ * _ = _
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0]
    ring

end traj

lemma V_eq {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (a : ℝ)
    (h1 : ∑ x, E.phiA a x = 1) (z : Bool) :
    E.V a z = (∑ x, E.phiA a x * E.g x z ^ 2) - (∑ x, E.phiA a x * E.g x z) ^ 2 := by
  unfold MarkovAB.V MarkovAB.meanA
  have : ∀ x, E.phiA a x * (E.g x z - ∑ x', E.phiA a x' * E.g x' z) ^ 2 =
      E.phiA a x * E.g x z ^ 2 - 2 * (∑ x', E.phiA a x' * E.g x' z) * (E.phiA a x * E.g x z) +
        (∑ x', E.phiA a x' * E.g x' z) ^ 2 * E.phiA a x := fun x => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

lemma G_val (t m s : ℝ) (ht : t ≠ 0) : G t (t * m) (t * s) 0 = (s - m ^ 2) / t := by
  unfold G; field_simp; ring

lemma pw_nonneg {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (hE : E.Valid) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (μ : S → ℝ) (hμ : IsProbVec μ) (N : ℕ) (s : Fin N → S × Bool) :
    0 ≤ pw E a μ N s := by
  unfold pw
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i _ => ?_)
  · split_ifs
    · exact mul_nonneg (hμ.1 _) (bern_pos ha0 ha1 _).le
    · norm_num
  · split_ifs
    · exact (J_stoch hE ha0 ha1).1 _ _
    · norm_num

end A2p

open InterferenceDecision A2p

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S) (hE : E.Valid) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (μ : S → ℝ) (hμ : IsProbVec μ) :
    ConvInProb (Ω := fun N => MarkovAB.Outcome S N) (fun N => E.trajWeight a μ N)
      (fun N ω => (N : ℝ) * E.var ω) (1 / a * E.V a true + 1 / (1 - a) * E.V a false) := by
  haveI : Nonempty S := hE.1
  have hφ : IsStationaryDist (E.Pa a) (E.phiA a) :=
    (fmc_lln_irred (E.Pa a) (Pa_stoch hE ha0 ha1) (Pa_irred hE ha0 ha1) μ hμ (fun _ => 0)).1
  have h1 : ∑ x, E.phiA a x = 1 := hφ.2.1
  have hν : IsProbVec (nu a μ) := by
    refine ⟨fun p => mul_nonneg (hμ.1 _) (bern_pos ha0 ha1 _).le, ?_⟩
    simp only [nu, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp [bernPmf, hμ.2]
  have hJs := J_stoch hE ha0 ha1
  have hJi := J_irred hE ha0 ha1
  have hstat : stationaryDist (J E a) = psi (a := a) (E.phiA a) :=
    ((fmc_lln_irred (J E a) hJs hJi (nu a μ) hν (fun _ => 0)).2.1 _
      (psi_stat ha0 ha1 _ hφ)).symm
  have hw0 : ∀ N s, 0 ≤ pw E a μ N s := pw_nonneg E hE a ha0 ha1 μ hμ
  have lln : ∀ f : S × Bool → ℝ, ConvInProb (Ω := fun N => Fin N → S × Bool) (pw E a μ)
      (fun N s => (∑ i, f (s i)) / N)
      (∑ x, E.phiA a x * (a * f (x, true) + (1 - a) * f (x, false))) := by
    intro f
    have := (fmc_lln_irred (J E a) hJs hJi (nu a μ) hν f).2.2
    rw [hstat] at this
    convert this using 1
    · rfl
    simp only [psi, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [bernPmf]; ring
  set m1 := ∑ x, E.phiA a x * E.g x true
  set s1 := ∑ x, E.phiA a x * E.g x true ^ 2
  set m0 := ∑ x, E.phiA a x * E.g x false
  set s0 := ∑ x, E.phiA a x * E.g x false ^ 2
  have hz1 : ConvInProb (Ω := fun N => Fin N → S × Bool) (pw E a μ)
      (fun N s => (∑ i, zr (s i).2) / N) a := by
    convert lln (fun p => zr p.2) using 1
    simp [zr, ← Finset.sum_mul, h1]
  have hz0 : ConvInProb (Ω := fun N => Fin N → S × Bool) (pw E a μ)
      (fun N s => (∑ i, (1 - zr (s i).2)) / N) (1 - a) := by
    convert lln (fun p => 1 - zr p.2) using 1
    simp [zr, ← Finset.sum_mul, h1]
  have hu1 : ConvInProb (Ω := fun N => Fin N → S × Bool) (pw E a μ)
      (fun N s => (∑ i, zr (s i).2 * E.g (s i).1 true) / N) (a * m1) := by
    convert lln (fun p => zr p.2 * E.g p.1 true) using 1
    simp only [zr, m1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp; ring
  have hw1 : ConvInProb (Ω := fun N => Fin N → S × Bool) (pw E a μ)
      (fun N s => (∑ i, zr (s i).2 * E.g (s i).1 true ^ 2) / N) (a * s1) := by
    convert lln (fun p => zr p.2 * E.g p.1 true ^ 2) using 1
    simp only [zr, s1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp; ring
  have hu0 : ConvInProb (Ω := fun N => Fin N → S × Bool) (pw E a μ)
      (fun N s => (∑ i, (1 - zr (s i).2) * E.g (s i).1 false) / N) ((1 - a) * m0) := by
    convert lln (fun p => (1 - zr p.2) * E.g p.1 false) using 1
    simp only [zr, m0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp; ring
  have hw0' : ConvInProb (Ω := fun N => Fin N → S × Bool) (pw E a μ)
      (fun N s => (∑ i, (1 - zr (s i).2) * E.g (s i).1 false ^ 2) / N) ((1 - a) * s0) := by
    convert lln (fun p => (1 - zr p.2) * E.g p.1 false ^ 2) using 1
    simp only [zr, s0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; simp; ring
  have hG1 := convInProb_G (pw E a μ) hw0 _ _ _ _ _ _ ha0.ne' hz1 hu1 hw1
  have hG0 := convInProb_G (pw E a μ) hw0 _ _ _ _ _ _ (by linarith : (1 - a) ≠ 0) hz0 hu0 hw0'
  have hsum := convInProb_add (pw E a μ) hw0 _ _ _ _ hG1 hG0
  rw [G_val _ _ _ ha0.ne', G_val _ _ _ (by linarith : (1 - a) ≠ 0)] at hsum
  have hval : (s1 - m1 ^ 2) / a + (s0 - m0 ^ 2) / (1 - a) =
      1 / a * E.V a true + 1 / (1 - a) * E.V a false := by
    rw [V_eq E a h1, V_eq E a h1]; ring
  rw [hval] at hsum
  refine convInProb_equiv (fun N => E.trajWeight a μ N) (pw E a μ) eqv (traj_eq E a μ) _ _ ?_
  refine convInProb_eventually _ _ _ _ (fun N hN s => ?_) hsum
  show _ = (N : ℝ) * varHat (fun i => (s i).2) (fun i => E.g (s i).1 (s i).2)
  rw [varHat_eq hN]
  have e1 : ∀ i, zr (s i).2 * E.g (s i).1 (s i).2 = zr (s i).2 * E.g (s i).1 true := fun i => by
    cases (s i).2 <;> simp [zr]
  have e2 : ∀ i, (1 - zr (s i).2) * E.g (s i).1 (s i).2 = (1 - zr (s i).2) * E.g (s i).1 false :=
    fun i => by cases (s i).2 <;> simp [zr]
  have e3 : ∀ i, zr (s i).2 * E.g (s i).1 (s i).2 ^ 2 = zr (s i).2 * E.g (s i).1 true ^ 2 :=
    fun i => by cases (s i).2 <;> simp [zr]
  have e4 : ∀ i, (1 - zr (s i).2) * E.g (s i).1 (s i).2 ^ 2 =
      (1 - zr (s i).2) * E.g (s i).1 false ^ 2 := fun i => by cases (s i).2 <;> simp [zr]
  simp only [e1, e2, e3, e4]
