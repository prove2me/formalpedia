-- Prove2me | solution 1 for FuchsThesis.Chernoff.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T14:51:49.144449+00:00
-- url     : https://prove2.me/submissions/90c59c3d-49b9-47e6-9c52-4f20e5f1c861

import Mathlib
import Definitions.hex_dd.hex_6b.Def_CalibratedCE_Forecast_IsDist
import Definitions.hex_2b.hex_7b.Def_FuchsThesis_Chernoff_errorProbN
import Definitions.hex_9f.hex_a4.Def_FuchsThesis_Chernoff_chernoffConst
import Theorems.hex_0a.hex_cd.Thm_FuchsThesis_Chernoff_eq_2_28

open CalibratedCE.Forecast Filter Topology
open FuchsThesis.Chernoff

namespace ChernoffSol

/-- The exponential sum `G(β) = ∑_b c(b) e^{β ℓ(b)}`. -/
noncomputable def G {B : Type} [Fintype B] (c ℓ : B → ℝ) (β : ℝ) : ℝ :=
  ∑ b, c b * Real.exp (β * ℓ b)

theorem G_nonneg {B : Type} [Fintype B] (c ℓ : B → ℝ) (hc : ∀ b, 0 ≤ c b) (β : ℝ) :
    0 ≤ G c ℓ β :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hc b) (Real.exp_pos _).le

theorem G_continuous {B : Type} [Fintype B] (c ℓ : B → ℝ) : Continuous (G c ℓ) := by
  unfold G
  fun_prop

/-- Sum over strings of a product is a power. -/
theorem sum_strings {B : Type} [Fintype B] (f : B → ℝ) (N : ℕ) :
    ∑ s : Fin N → B, ∏ k, f (s k) = (∑ b, f b) ^ N := by
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset B)) (fun _ b => f b)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h
  exact h.symm

/-- Symmetric second-order control of `G` around a point. -/
theorem G_sym {B : Type} [Fintype B] (c ℓ : B → ℝ) (hc : ∀ b, 0 ≤ c b) (α γ t : ℝ)
    (hγ : |γ| ≤ 1) :
    G c ℓ (α + t * γ) + G c ℓ (α - t * γ) ≤
      2 * Real.exp ((∑ b, ℓ b ^ 2) / 2 * t ^ 2) * G c ℓ α := by
  unfold G
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hu : Real.exp (t * γ * ℓ b) + Real.exp (-(t * γ * ℓ b)) ≤
      2 * Real.exp ((∑ b, ℓ b ^ 2) / 2 * t ^ 2) := by
    have h1 := Real.cosh_le_exp_half_sq (t * γ * ℓ b)
    rw [Real.cosh_eq] at h1
    have h2 : (t * γ * ℓ b) ^ 2 / 2 ≤ (∑ b, ℓ b ^ 2) / 2 * t ^ 2 := by
      have hγ2 : γ ^ 2 ≤ 1 := by
        have := sq_le_one_iff_abs_le_one γ
        exact this.2 hγ
      have hb : ℓ b ^ 2 ≤ ∑ b, ℓ b ^ 2 :=
        Finset.single_le_sum (f := fun b => ℓ b ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ b)
      have h3 : (t * γ * ℓ b) ^ 2 = t ^ 2 * (γ ^ 2 * ℓ b ^ 2) := by ring
      have h4 : γ ^ 2 * ℓ b ^ 2 ≤ ∑ b, ℓ b ^ 2 := by
        nlinarith [sq_nonneg (ℓ b), sq_nonneg γ]
      rw [h3]
      nlinarith [sq_nonneg t]
    have h5 := Real.exp_le_exp.2 h2
    linarith
  have e1 : Real.exp ((α + t * γ) * ℓ b) = Real.exp (α * ℓ b) * Real.exp (t * γ * ℓ b) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((α - t * γ) * ℓ b) = Real.exp (α * ℓ b) * Real.exp (-(t * γ * ℓ b)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  have hpos : 0 ≤ c b * Real.exp (α * ℓ b) := mul_nonneg (hc b) (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hu hpos]

/-- One-sided bound from minimality: `G(α + tγ) ≤ m (2 e^{K t²} - 1)`. -/
theorem G_side {B : Type} [Fintype B] (c ℓ : B → ℝ) (hc : ∀ b, 0 ≤ c b) (α γ t : ℝ)
    (hγ : |γ| ≤ 1)
    (hmin : ∀ β ∈ Set.Icc (0 : ℝ) 1, G c ℓ α ≤ G c ℓ β)
    (hmem : α - t * γ ∈ Set.Icc (0 : ℝ) 1) :
    G c ℓ (α + t * γ) ≤ G c ℓ α * (2 * Real.exp ((∑ b, ℓ b ^ 2) / 2 * t ^ 2) - 1) := by
  have h1 := G_sym c ℓ hc α γ t hγ
  have h2 := hmin _ hmem
  linarith

theorem two_exp_sub_one (y : ℝ) : 2 * Real.exp y - 1 ≤ Real.exp (2 * y) := by
  have : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add]; ring_nf
  rw [this]
  nlinarith [sq_nonneg (Real.exp y - 1)]

/-- The core lower bound. -/
theorem core {B : Type} [Fintype B] (c ℓ : B → ℝ) (hc : ∀ b, 0 ≤ c b) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hmin : ∀ β ∈ Set.Icc (0 : ℝ) 1, G c ℓ α ≤ G c ℓ β) (hm : 0 < G c ℓ α)
    (N : ℕ) (hN : 0 < N) :
    G c ℓ α ^ N * Real.exp (-((Real.log 2 + ∑ b, ℓ b ^ 2) * Real.sqrt N)) ≤
      ∑ s : Fin N → B, (∏ k, c (s k)) * min (Real.exp (∑ k, ℓ (s k))) 1 := by
  set m := G c ℓ α with hmdef
  set K2 : ℝ := ∑ b, ℓ b ^ 2 with hK2
  have hK2nn : 0 ≤ K2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hmN : 0 < m ^ N := pow_pos hm N
  let w : (Fin N → B) → ℝ := fun s => ∏ k, (c (s k) * Real.exp (α * ℓ (s k)))
  let x : (Fin N → B) → ℝ := fun s => ∑ k, ℓ (s k)
  let φ : (Fin N → B) → ℝ := fun s => α * max (x s) 0 + (1 - α) * max (-(x s)) 0
  have hw_nn : ∀ s, 0 ≤ w s := fun s =>
    Finset.prod_nonneg fun k _ => mul_nonneg (hc _) (Real.exp_pos _).le
  have hw_eq : ∀ s, w s = (∏ k, c (s k)) * Real.exp (α * x s) := by
    intro s
    simp only [w, x]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  have hW : ∑ s, w s = m ^ N := by
    simp only [w]
    rw [sum_strings (fun b => c b * Real.exp (α * ℓ b)) N]
    rfl
  -- tilted exponential moments
  have hmom : ∀ θ : ℝ, ∑ s, w s * Real.exp (θ * x s) = G c ℓ (α + θ) ^ N := by
    intro θ
    have : ∀ s, w s * Real.exp (θ * x s) = ∏ k, (c (s k) * Real.exp ((α + θ) * ℓ (s k))) := by
      intro s
      simp only [w, x]
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    simp only [this]
    rw [sum_strings (fun b => c b * Real.exp ((α + θ) * ℓ b)) N]
    rfl
  -- weights
  have hwt_nn : ∀ s ∈ (Finset.univ : Finset (Fin N → B)), 0 ≤ w s / m ^ N := fun s _ =>
    div_nonneg (hw_nn s) hmN.le
  have hwt_sum : ∑ s, w s / m ^ N = 1 := by
    rw [← Finset.sum_div, hW, div_self hmN.ne']
  set A : ℝ := ∑ s, w s / m ^ N * φ s with hA
  -- first Jensen
  have hJ1 : Real.exp (-A) ≤ ∑ s, w s / m ^ N * Real.exp (-(φ s)) := by
    have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin N → B)))
      (w := fun s => w s / m ^ N) (p := fun s => -(φ s)) hwt_nn hwt_sum
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    have h' : ∑ s, w s / m ^ N * -(φ s) = -A := by
      rw [hA, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h'] at h
    exact h
  -- termwise comparison
  have hterm : ∀ s, w s * Real.exp (-(φ s)) ≤
      (∏ k, c (s k)) * min (Real.exp (∑ k, ℓ (s k))) 1 := by
    intro s
    rw [hw_eq s, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => hc _)
    rw [← Real.exp_add]
    have hx : (∑ k, ℓ (s k)) = x s := rfl
    rw [hx]
    refine le_min (Real.exp_le_exp.2 ?_) ?_
    · simp only [φ]
      rcases le_total 0 (x s) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_right h, max_eq_left (by linarith)]
        nlinarith
    · rw [← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      simp only [φ]
      rcases le_total 0 (x s) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        nlinarith
      · rw [max_eq_right h, max_eq_left (by linarith)]
        nlinarith
  have hlow : m ^ N * Real.exp (-A) ≤
      ∑ s : Fin N → B, (∏ k, c (s k)) * min (Real.exp (∑ k, ℓ (s k))) 1 := by
    calc m ^ N * Real.exp (-A)
        ≤ m ^ N * ∑ s, w s / m ^ N * Real.exp (-(φ s)) :=
          mul_le_mul_of_nonneg_left hJ1 hmN.le
      _ = ∑ s, w s * Real.exp (-(φ s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          field_simp
      _ ≤ _ := Finset.sum_le_sum fun s _ => hterm s
  -- second Jensen: control of A
  have hA_bound : ∀ t : ℝ, 0 < t → t ≤ 1 → t * A ≤ Real.log 2 + K2 * t ^ 2 * N := by
    intro t ht0 ht1
    have hJ2 : Real.exp (t * A) ≤ ∑ s, w s / m ^ N * Real.exp (t * φ s) := by
      have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin N → B)))
        (w := fun s => w s / m ^ N) (p := fun s => t * φ s) hwt_nn hwt_sum
        (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at h
      have h' : ∑ s, w s / m ^ N * (t * φ s) = t * A := by
        rw [hA, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h'] at h
      exact h
    have hφ : ∀ s, Real.exp (t * φ s) ≤
        Real.exp (t * α * x s) + Real.exp (-(t * (1 - α)) * x s) := by
      intro s
      simp only [φ]
      rcases le_total 0 (x s) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        have : t * (α * x s + (1 - α) * 0) = t * α * x s := by ring
        rw [this]
        linarith [Real.exp_pos (-(t * (1 - α)) * x s)]
      · rw [max_eq_right h, max_eq_left (by linarith)]
        have : t * (α * 0 + (1 - α) * -x s) = -(t * (1 - α)) * x s := by ring
        rw [this]
        linarith [Real.exp_pos (t * α * x s)]
    have hsum : ∑ s, w s / m ^ N * Real.exp (t * φ s) ≤
        (G c ℓ (α + t * α) ^ N + G c ℓ (α + -(t * (1 - α))) ^ N) / m ^ N := by
      rw [← hmom (t * α), ← hmom (-(t * (1 - α))), ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [div_mul_eq_mul_div, ← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ s) (hw_nn s)) hmN.le
    set E : ℝ := 2 * Real.exp (K2 / 2 * t ^ 2) - 1 with hE
    have hE1 : 1 ≤ E := by
      have : 1 ≤ Real.exp (K2 / 2 * t ^ 2) := Real.one_le_exp (by positivity)
      linarith
    have hEle : E ≤ Real.exp (K2 * t ^ 2) := by
      have := two_exp_sub_one (K2 / 2 * t ^ 2)
      have h2 : 2 * (K2 / 2 * t ^ 2) = K2 * t ^ 2 := by ring
      rw [h2] at this
      exact this
    have hG1 : G c ℓ (α + t * α) ≤ m * E := by
      refine G_side c ℓ hc α α t (by rw [abs_le]; constructor <;> linarith) hmin ?_
      constructor <;> nlinarith
    have hG2 : G c ℓ (α + -(t * (1 - α))) ≤ m * E := by
      have h := G_side c ℓ hc α (-(1 - α)) t (by rw [abs_le]; constructor <;> linarith) hmin
        (by constructor <;> nlinarith)
      have e : α + t * -(1 - α) = α + -(t * (1 - α)) := by ring
      rw [e] at h
      exact h
    have hpow1 : G c ℓ (α + t * α) ^ N ≤ (m * E) ^ N :=
      pow_le_pow_left₀ (G_nonneg c ℓ hc _) hG1 N
    have hpow2 : G c ℓ (α + -(t * (1 - α))) ^ N ≤ (m * E) ^ N :=
      pow_le_pow_left₀ (G_nonneg c ℓ hc _) hG2 N
    have hEN : E ^ N ≤ Real.exp (K2 * t ^ 2 * N) := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ E) hEle N
      rw [← Real.exp_nat_mul] at this
      have e : (N : ℝ) * (K2 * t ^ 2) = K2 * t ^ 2 * N := by ring
      rw [e] at this
      exact this
    have hfin : Real.exp (t * A) ≤ 2 * Real.exp (K2 * t ^ 2 * N) := by
      calc Real.exp (t * A) ≤ _ := hJ2
        _ ≤ (G c ℓ (α + t * α) ^ N + G c ℓ (α + -(t * (1 - α))) ^ N) / m ^ N := hsum
        _ ≤ ((m * E) ^ N + (m * E) ^ N) / m ^ N :=
            div_le_div_of_nonneg_right (add_le_add hpow1 hpow2) hmN.le
        _ = 2 * E ^ N := by
            rw [mul_pow]
            field_simp
            ring
        _ ≤ 2 * Real.exp (K2 * t ^ 2 * N) := by linarith
    have := Real.log_le_log (Real.exp_pos _) hfin
    rw [Real.log_exp, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    exact this
  -- choose t = 1 / sqrt N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hsq1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hAle : A ≤ (Real.log 2 + K2) * Real.sqrt N := by
    have h := hA_bound (1 / Real.sqrt N) (by positivity)
      (by rw [div_le_one hsq]; exact hsq1)
    have e1 : K2 * (1 / Real.sqrt N) ^ 2 * N = K2 := by
      field_simp
      nlinarith
    rw [e1] at h
    have h2 : A = Real.sqrt N * (1 / Real.sqrt N * A) := by field_simp
    rw [h2]
    nlinarith
  calc m ^ N * Real.exp (-((Real.log 2 + K2) * Real.sqrt N))
      ≤ m ^ N * Real.exp (-A) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hmN.le
    _ ≤ _ := hlow

end ChernoffSol

open ChernoffSol

theorem solution {B : Type} [Fintype B] (π0 π1 : ℝ) (p0 p1 : B → ℝ)
    (hp0 : IsDist p0) (hp1 : IsDist p1) (hπ0 : 0 ≤ π0) (hπ1 : 0 ≤ π1) (hπ : π0 + π1 = 1) :
    (∀ N : ℕ, errorProbN π0 π1 p0 p1 N ≤ chernoffConst p0 p1 ^ N) ∧
      (0 < π0 → 0 < π1 →
        Tendsto (fun N : ℕ => errorProbN π0 π1 p0 p1 N ^ (1 / (N : ℝ))) atTop
          (𝓝 (chernoffConst p0 p1))) := by
  classical
  -- basic facts
  have hP0nn : ∀ N (s : Fin N → B), 0 ≤ productDist p0 N s := fun N s =>
    Finset.prod_nonneg fun k _ => hp0.1 _
  have hP1nn : ∀ N (s : Fin N → B), 0 ≤ productDist p1 N s := fun N s =>
    Finset.prod_nonneg fun k _ => hp1.1 _
  have hPe_nn : ∀ N, 0 ≤ errorProbN π0 π1 p0 p1 N := fun N =>
    Finset.sum_nonneg fun s _ =>
      le_min (mul_nonneg hπ0 (hP0nn N s)) (mul_nonneg hπ1 (hP1nn N s))
  have hF_nn : ∀ β, 0 ≤ renyiOverlap p0 p1 β := fun β =>
    Finset.sum_nonneg fun b _ =>
      mul_nonneg (Real.rpow_nonneg (hp0.1 b) _) (Real.rpow_nonneg (hp1.1 b) _)
  have hlam_nn : 0 ≤ chernoffConst p0 p1 := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨β, _, rfl⟩
    exact hF_nn β
  have hlam_le : ∀ β ∈ Set.Icc (0 : ℝ) 1, chernoffConst p0 p1 ≤ renyiOverlap p0 p1 β := by
    intro β hβ
    refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hβ)
    rintro _ ⟨β', _, rfl⟩
    exact hF_nn β'
  have hPe_F : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ N,
      errorProbN π0 π1 p0 p1 N ≤ renyiOverlap p0 p1 β ^ N := by
    intro β hβ N
    obtain ⟨h1, h2, h3, h4, h5⟩ := eq_2_28 π0 π1 p0 p1 hp0 hp1 hπ0 hπ1 hπ β hβ.1 hβ.2 N
    rw [h2, h3, h4] at h1
    exact h1.trans h5
  -- root form of the upper bound
  have hroot : ∀ N : ℕ, 0 < N →
      errorProbN π0 π1 p0 p1 N ^ (1 / (N : ℝ)) ≤ chernoffConst p0 p1 := by
    intro N hN
    refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.2 zero_le_one)⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    have h := Real.rpow_le_rpow (hPe_nn N) (hPe_F β hβ N)
      (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast (hF_nn β) hN.ne'] at h
    rw [one_div]
    exact h
  have part1 : ∀ N : ℕ, errorProbN π0 π1 p0 p1 N ≤ chernoffConst p0 p1 ^ N := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have := hPe_F 0 (Set.left_mem_Icc.2 zero_le_one) 0
      simpa using this
    · have h := pow_le_pow_left₀ (Real.rpow_nonneg (hPe_nn N) _) (hroot N hN) N
      rw [one_div, Real.rpow_inv_natCast_pow (hPe_nn N) hN.ne'] at h
      exact h
  refine ⟨part1, ?_⟩
  intro hπ0pos hπ1pos
  -- tilting data
  set c : B → ℝ := fun b => if p0 b = 0 then 0 else p1 b with hcdef
  set ℓ : B → ℝ := fun b => Real.log (p0 b) - Real.log (p1 b) with hℓdef
  have hc : ∀ b, 0 ≤ c b := by
    intro b
    simp only [hcdef]
    split_ifs
    · exact le_rfl
    · exact hp1.1 b
  have hc_le1 : ∀ b, c b ≤ p1 b := by
    intro b
    simp only [hcdef]
    split_ifs
    · exact hp1.1 b
    · exact le_rfl
  have hc_le0 : ∀ b, c b * Real.exp (ℓ b) ≤ p0 b := by
    intro b
    simp only [hcdef, hℓdef]
    split_ifs with h0
    · simp [h0]
    · have hp0pos : 0 < p0 b := lt_of_le_of_ne (hp0.1 b) (Ne.symm h0)
      rcases eq_or_lt_of_le (hp1.1 b) with h1 | h1
      · rw [← h1]; simpa using hp0pos.le
      · rw [Real.exp_sub, Real.exp_log hp0pos, Real.exp_log h1]
        field_simp
        exact le_rfl
  have hFG : ∀ β ∈ Set.Ioo (0 : ℝ) 1, renyiOverlap p0 p1 β = G c ℓ β := by
    intro β hβ
    unfold renyiOverlap G
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hcdef, hℓdef]
    split_ifs with h0
    · rw [h0, Real.zero_rpow hβ.1.ne']; simp
    · have hp0pos : 0 < p0 b := lt_of_le_of_ne (hp0.1 b) (Ne.symm h0)
      rcases eq_or_lt_of_le (hp1.1 b) with h1 | h1
      · rw [← h1, Real.zero_rpow (by linarith [hβ.2] : (1 - β) ≠ 0)]; simp
      · rw [Real.rpow_def_of_pos hp0pos, Real.rpow_def_of_pos h1, ← Real.exp_add]
        nth_rewrite 2 [← Real.exp_log h1]
        rw [← Real.exp_add]
        congr 1
        ring
  have hGcont := G_continuous c ℓ
  have hlamG : ∀ β ∈ Set.Icc (0 : ℝ) 1, chernoffConst p0 p1 ≤ G c ℓ β := by
    have hcl : IsClosed {β : ℝ | chernoffConst p0 p1 ≤ G c ℓ β} :=
      isClosed_le continuous_const hGcont
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {β : ℝ | chernoffConst p0 p1 ≤ G c ℓ β} := by
      intro β hβ
      show chernoffConst p0 p1 ≤ G c ℓ β
      rw [← hFG β hβ]
      exact hlam_le β (Set.Ioo_subset_Icc_self hβ)
    have := closure_minimal hsub hcl
    rw [closure_Ioo (zero_ne_one' ℝ)] at this
    exact this
  obtain ⟨α, hα, hαmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (zero_le_one' ℝ)) hGcont.continuousOn
  have hmin : ∀ β ∈ Set.Icc (0 : ℝ) 1, G c ℓ α ≤ G c ℓ β := fun β hβ => hαmin hβ
  have hlam_m : chernoffConst p0 p1 ≤ G c ℓ α := hlamG α hα
  -- eventual upper bound
  have hupper : ∀ᶠ N : ℕ in atTop,
      errorProbN π0 π1 p0 p1 N ^ (1 / (N : ℝ)) ≤ chernoffConst p0 p1 := by
    filter_upwards [eventually_gt_atTop 0] with N hN using hroot N hN
  rcases eq_or_lt_of_le (G_nonneg c ℓ hc α) with hm0 | hm
  · -- degenerate case: the constant is zero
    have hlam0 : chernoffConst p0 p1 = 0 := le_antisymm (hm0 ▸ hlam_m) hlam_nn
    rw [hlam0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h1 := hroot N hN
    rw [hlam0] at h1
    exact (le_antisymm h1 (Real.rpow_nonneg (hPe_nn N) _)).symm
  · -- main case
    set m := G c ℓ α with hmdef
    set πm : ℝ := min π0 π1 with hπm
    have hπmpos : 0 < πm := lt_min hπ0pos hπ1pos
    set D : ℝ := Real.log 2 + ∑ b, ℓ b ^ 2 with hD
    -- lower bound on the error probability
    have hlower : ∀ N : ℕ, 0 < N →
        πm * (m ^ N * Real.exp (-(D * Real.sqrt N))) ≤ errorProbN π0 π1 p0 p1 N := by
      intro N hN
      have hcore := core c ℓ hc α hα.1 hα.2 hmin hm N hN
      refine (mul_le_mul_of_nonneg_left hcore hπmpos.le).trans ?_
      rw [Finset.mul_sum]
      unfold errorProbN bayesError
      refine Finset.sum_le_sum fun s _ => ?_
      have hC : 0 ≤ ∏ k, c (s k) := Finset.prod_nonneg fun k _ => hc _
      have hprod0 : (∏ k, c (s k)) * Real.exp (∑ k, ℓ (s k)) ≤ productDist p0 N s := by
        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod (fun k _ => mul_nonneg (hc _) (Real.exp_pos _).le)
          (fun k _ => hc_le0 _)
      have hprod1 : (∏ k, c (s k)) ≤ productDist p1 N s :=
        Finset.prod_le_prod (fun k _ => hc _) (fun k _ => hc_le1 _)
      refine le_min ?_ ?_
      · calc πm * ((∏ k, c (s k)) * min (Real.exp (∑ k, ℓ (s k))) 1)
            ≤ πm * ((∏ k, c (s k)) * Real.exp (∑ k, ℓ (s k))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (min_le_left _ _) hC) hπmpos.le
          _ ≤ πm * productDist p0 N s := mul_le_mul_of_nonneg_left hprod0 hπmpos.le
          _ ≤ π0 * productDist p0 N s :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (hP0nn N s)
      · calc πm * ((∏ k, c (s k)) * min (Real.exp (∑ k, ℓ (s k))) 1)
            ≤ πm * ((∏ k, c (s k)) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hC) hπmpos.le
          _ ≤ πm * productDist p1 N s := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod1 hπmpos.le
          _ ≤ π1 * productDist p1 N s :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (hP1nn N s)
    -- the lower sequence and its limit
    let L : ℕ → ℝ := fun N =>
      Real.exp (Real.log πm * (1 / (N : ℝ)) + Real.log m - D * (1 / Real.sqrt N))
    have hLlim : Tendsto L atTop (𝓝 m) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / Real.sqrt N) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h3 : Tendsto (fun N : ℕ =>
          Real.log πm * (1 / (N : ℝ)) + Real.log m - D * (1 / Real.sqrt N)) atTop
          (𝓝 (Real.log πm * 0 + Real.log m - D * 0)) :=
        ((h1.const_mul _).add tendsto_const_nhds).sub (h2.const_mul _)
      have h4 := (Real.continuous_exp.tendsto _).comp h3
      simp only [mul_zero, zero_add, sub_zero, Real.exp_log hm] at h4
      exact h4
    have hLle : ∀ N : ℕ, 0 < N → L N ≤ errorProbN π0 π1 p0 p1 N ^ (1 / (N : ℝ)) := by
      intro N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hRpos : 0 < πm * (m ^ N * Real.exp (-(D * Real.sqrt N))) := by positivity
      have h := Real.rpow_le_rpow hRpos.le (hlower N hN)
        (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      refine le_trans (le_of_eq ?_) h
      rw [Real.rpow_def_of_pos hRpos]
      simp only [L]
      congr 1
      rw [Real.log_mul hπmpos.ne' (by positivity),
        Real.log_mul (pow_pos hm N).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
      have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
      have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
      field_simp
      linear_combination D * hss
    have hlowerev : ∀ᶠ N : ℕ in atTop, L N ≤ errorProbN π0 π1 p0 p1 N ^ (1 / (N : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with N hN using hLle N hN
    have hm_le : m ≤ chernoffConst p0 p1 := by
      refine le_of_tendsto hLlim ?_
      filter_upwards [eventually_gt_atTop 0] with N hN using (hLle N hN).trans (hroot N hN)
    have hmeq : chernoffConst p0 p1 = m := le_antisymm hlam_m hm_le
    rw [hmeq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLlim tendsto_const_nhds hlowerev ?_
    rw [← hmeq]
    exact hupper
