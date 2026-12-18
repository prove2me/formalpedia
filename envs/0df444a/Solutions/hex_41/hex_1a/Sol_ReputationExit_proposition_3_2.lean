-- Prove2me | solution 2 for ReputationExit.proposition_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:42:48.440052+00:00
-- url     : https://prove2.me/submissions/2d6979f6-1032-4c46-9eb1-eaa6dffd95e3

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

-- ===== part L3A =====


namespace ReputationExit.ValueAux

open Filter Topology Finset

lemma pmf_summable {C : Type*} (τ : PMF C) : Summable (fun c => (τ c).toReal) :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

lemma pmf_tsum_toReal {C : Type*} (τ : PMF C) : ∑' c, (τ c).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top τ c), PMF.tsum_coe]; simp

lemma w_summable {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    Summable (fun c => (τ c).toReal * g c) :=
  Summable.of_norm_bounded ((pmf_summable τ).mul_right K) (fun c => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg c) ENNReal.toReal_nonneg)

lemma w_const {C : Type*} (τ : PMF C) (k : ℝ) : ∑' c, (τ c).toReal * k = k := by
  rw [(pmf_summable τ).tsum_mul_right, pmf_tsum_toReal, one_mul]

lemma w_mono {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') (hle : ∀ c, g c ≤ g' c) :
    ∑' c, (τ c).toReal * g c ≤ ∑' c, (τ c).toReal * g' c :=
  Summable.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (hle c) ENNReal.toReal_nonneg)
    (w_summable τ g K hg) (w_summable τ g' K' hg')

lemma w_le_const {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, g c ≤ k) : ∑' c, (τ c).toReal * g c ≤ k := by
  calc _ ≤ ∑' c, (τ c).toReal * k := w_mono τ g (fun _ => k) K |k| hg (fun _ => le_refl _) hle
    _ = k := w_const τ k

lemma const_le_w {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, k ≤ g c) : k ≤ ∑' c, (τ c).toReal * g c := by
  calc k = ∑' c, (τ c).toReal * k := (w_const τ k).symm
    _ ≤ _ := w_mono τ (fun _ => k) g |k| K (fun _ => le_refl _) hg hle

lemma w_abs_le {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    |∑' c, (τ c).toReal * g c| ≤ K := by
  rw [abs_le]; constructor
  · exact const_le_w τ g K (-K) hg (fun c => (abs_le.mp (hg c)).1)
  · exact w_le_const τ g K K hg (fun c => (abs_le.mp (hg c)).2)

lemma w_add {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') :
    ∑' c, (τ c).toReal * (g c + g' c) = ∑' c, (τ c).toReal * g c + ∑' c, (τ c).toReal * g' c := by
  simp_rw [mul_add]; exact (w_summable τ g K hg).tsum_add (w_summable τ g' K' hg')

lemma w_pure {C : Type*} (c0 : C) (g : C → ℝ) : ∑' c, ((PMF.pure c0) c).toReal * g c = g c0 := by
  rw [tsum_eq_single c0]
  · simp
  · intro c hc; simp [PMF.pure_apply, hc]

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Standing bounds on an environment used by the value estimates. -/
structure Bounds (δ q B : ℝ) : Prop where
  hδ : 0 ≤ δ
  hq : 0 ≤ q
  hB : 0 ≤ B
  hss : ∀ r c y, 0 ≤ E.survSig r c y
  hsum : ∀ r c, ∑ y, E.survSig r c y ≤ q
  hpay : ∀ r c, |E.pay r c| ≤ B

lemma depth_succ (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (t : ℕ)
    (h : E.History) :
    E.depthValue δ τ σS (t + 1) h = δ * ∑' c, (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]) := by
  simp only [Env.depthValue, Finset.mul_sum, mul_assoc]

lemma sum_ss_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (c : E.C) (g : Y → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hg : ∀ y, |g y| ≤ K) : |∑ y, E.survSig r c y * g y| ≤ q * K := by
  calc |∑ y, E.survSig r c y * g y| ≤ ∑ y, |E.survSig r c y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, E.survSig r c y * K := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (hb.hss r c y)]
        exact mul_le_mul_of_nonneg_left (hg y) (hb.hss r c y)
    _ = (∑ y, E.survSig r c y) * K := by rw [Finset.sum_mul]
    _ ≤ q * K := mul_le_mul_of_nonneg_right (hb.hsum r c) hK

lemma depth_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) : ∀ t h, |E.depthValue δ τ σS t h| ≤ B * (δ * q) ^ t := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Env.depthValue, Env.stageValue, pow_zero, mul_one]
    exact w_abs_le (τ h) _ B (fun c => hb.hpay _ c)
  | succ t ih =>
    intro h
    rw [depth_succ, abs_mul, abs_of_nonneg hb.hδ]
    have hK : 0 ≤ B * (δ * q) ^ t := mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
    have := w_abs_le (τ h)
      (fun c => ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]))
      (q * (B * (δ * q) ^ t))
      (fun c => sum_ss_abs E hb (σS h) c (fun y => E.depthValue δ τ σS t (h ++ [(y, c)])) _ hK
        (fun y => ih _))
    calc δ * |_| ≤ δ * (q * (B * (δ * q) ^ t)) := mul_le_mul_of_nonneg_left this hb.hδ
      _ = B * (δ * q) ^ (t + 1) := by ring

/-- Partial sums of the continuation value. -/
noncomputable def psum (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ)
    (h : E.History) : ℝ :=
  ∑ t ∈ Finset.range T, E.depthValue δ τ σS t h

lemma psum_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑ t ∈ Finset.range T, B * (δ * q) ^ t :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => depth_abs_le E hb τ σS t h)

lemma psum_succ {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    psum E δ τ σS (T + 1) h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])) := by
  set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
  have hM : 0 ≤ M := Finset.sum_nonneg fun t _ =>
    mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have hpb : ∀ c, |E.pay (σS h) c| ≤ B := fun c => hb.hpay _ c
  have hrest : ∀ c, |δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])|
      ≤ δ * (q * M) := fun c => by
    rw [abs_mul, abs_of_nonneg hb.hδ]
    exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb _ c
      (fun y => psum E δ τ σS T (h ++ [(y, c)])) M hM
      (fun y => psum_abs_le E hb τ σS T _)) hb.hδ
  rw [w_add (τ h) _ _ B (δ * (q * M)) hpb hrest]
  unfold psum
  rw [Finset.sum_range_succ']
  simp only [depth_succ]
  rw [add_comm]
  congr 1
  have hsum : ∀ x ∈ Finset.range T, Summable (fun c => (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)])) := fun x _ =>
    w_summable (τ h) _ (q * (B * (δ * q) ^ x)) (fun c => sum_ss_abs E hb (σS h) c
      (fun y => E.depthValue δ τ σS x (h ++ [(y, c)])) _
      (mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
      (fun y => depth_abs_le E hb τ σS x _))
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsum, ← tsum_mul_left]
  congr 1; funext c
  rw [← Finset.mul_sum]
  have : ∑ y, E.survSig (σS h) c y * ∑ t ∈ range T, E.depthValue δ τ σS t (h ++ [(y, c)]) =
      ∑ x ∈ range T, ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)]) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [this]; ring

lemma bell_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (W : E.History → ℝ) (h : E.History)
    (K : ℝ) (hK : 0 ≤ K) (hW : ∀ h', |W h'| ≤ K) (c : E.C) :
    |E.pay r c + δ * ∑ y, E.survSig r c y * W (h ++ [(y, c)])| ≤ B + δ * (q * K) := by
  refine (abs_add_le _ _).trans (add_le_add (hb.hpay r c) ?_)
  rw [abs_mul, abs_of_nonneg hb.hδ]
  exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb r c _ K hK (fun y => hW _)) hb.hδ

lemma psum_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) :
    ∀ T h, psum E δ τ σS T h ≤ V h + K * (δ * q) ^ T := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).1]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' + k| ≤ K + k := fun h' =>
      (abs_add_le _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * M)) (B + δ * (q * (K + k)))
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (bell_abs E hb (σS h) (fun h' => V h' + k) h (K + k) (add_nonneg hK hk) hVk)
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine h1.trans ?_
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) + k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          δ * ((∑ y, E.survSig (σS h) c y) * k) := fun c => by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |δ * ((∑ y, E.survSig (σS h) c y) * k)| ≤ δ * (q * k) := fun c => by
      rw [abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := w_le_const (τ h) _ (δ * (q * k)) (δ * (q * k)) hkb
      (fun c => le_trans (le_abs_self _) (hkb c))
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma V_le_psum {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) :
    ∀ T h, V h - K * (δ * q) ^ T ≤ psum E δ τ σS T h := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).2]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' - k| ≤ K + k := fun h' =>
      (abs_sub _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * (K + k))) (B + δ * (q * M))
      (bell_abs E hb (σS h) (fun h' => V h' - k) h (K + k) (add_nonneg hK hk) hVk)
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine le_trans ?_ h1
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) - k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          (-(δ * ((∑ y, E.survSig (σS h) c y) * k))) := fun c => by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |-(δ * ((∑ y, E.survSig (σS h) c y) * k))| ≤ δ * (q * k) := fun c => by
      rw [abs_neg, abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := const_le_w (τ h) _ (δ * (q * k)) (-(δ * (q * k))) hkb
      (fun c => by have := hkb c; rw [abs_le] at this; exact this.1)
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma depth_summable {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Summable (fun t => E.depthValue δ τ σS t h) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)
    (fun t => by rw [Real.norm_eq_abs]; exact depth_abs_le E hb τ σS t h)

lemma psum_tendsto {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Tendsto (fun T => psum E δ τ σS T h) atTop (𝓝 (E.contValue δ τ σS h)) :=
  (depth_summable E hb hdq τ σS h).hasSum.tendsto_sum_nat

/-- Verification theorem (upper bound): a bounded supersolution of the Bellman equation bounds
the continuation value. -/
theorem cont_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) (h : E.History) :
    E.contValue δ τ σS h ≤ V h := by
  have hlim : Tendsto (fun T : ℕ => V h + K * (δ * q) ^ T) atTop (𝓝 (V h + K * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' (psum_tendsto E hb hdq τ σS h) hlim
    (fun T => psum_le_V E hb τ σS V K hK hV hbell T h)

/-- Verification theorem (lower bound). -/
theorem V_le_cont {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) (h : E.History) :
    V h ≤ E.contValue δ τ σS h := by
  have hlim : Tendsto (fun T : ℕ => V h - K * (δ * q) ^ T) atTop (𝓝 (V h - K * 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hlim (psum_tendsto E hb hdq τ σS h)
    (fun T => V_le_psum E hb τ σS V K hK hV hbell T h)

lemma psum_abs_le' {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  refine (psum_abs_le E hb τ σS T h).trans ?_
  exact Summable.sum_le_tsum _ (fun t _ => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)

lemma cont_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    |E.contValue δ τ σS h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  have hlim := psum_tendsto E hb hdq τ σS h
  have := (continuous_abs.tendsto _).comp hlim
  exact le_of_tendsto' this (fun T => psum_abs_le' E hb hdq τ σS T h)

/-- Bellman decomposition of the continuation value. -/
theorem cont_eq {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    E.contValue δ τ σS h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])) := by
  set M := ∑' t : ℕ, B * (δ * q) ^ t
  have hM : 0 ≤ M := tsum_nonneg fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have h1 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (E.contValue δ τ σS h)) :=
    (psum_tendsto E hb hdq τ σS h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (∑' c, (τ h c).toReal *
      (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])))) := by
    simp_rw [psum_succ E hb]
    apply tendsto_tsum_of_dominated_convergence (bound := fun c => (τ h c).toReal * (B + δ * (q * M)))
      ((pmf_summable (τ h)).mul_right _)
    · intro c
      apply Tendsto.const_mul
      apply Tendsto.const_add
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro y _
      exact (psum_tendsto E hb hdq τ σS _).const_mul _
    · apply Eventually.of_forall
      intro T c
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM
        (fun h' => psum_abs_le' E hb hdq τ σS T h') c) ENNReal.toReal_nonneg
  exact tendsto_nhds_unique h1 h2



lemma depth_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS t (h ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, ih]

lemma cont_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS h := by
  unfold Env.contValue
  have := depth_congr_ext E δ τ τ' σS h hτ
  congr 1; funext t; simpa using this t []

/-- Lemma 1: consistency forces the belief `1` after any action other than `cstar`. -/
lemma belief_one (cstar : E.C) (p : ℝ) (hp : 0 < p) (σ : E.Strategy) (μ : E.History → ℝ)
    (hc : E.IsConsistent cstar p σ μ) (h : E.History) (hh : ∃ yc ∈ h, yc.2 ≠ cstar) :
    μ h = 1 := by
  obtain ⟨yc, hyc, hne⟩ := hh
  obtain ⟨τn, hpos, -, hlim⟩ := hc
  have hcom : E.actionLik (Env.committed cstar) h = 0 := by
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hyc
    unfold Env.actionLik
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Env.committed, hs]
    rw [PMF.pure_apply, if_neg hne]
    simp
  have hL : ∀ k, 0 < E.actionLik (τn k) h := by
    intro k
    unfold Env.actionLik
    apply Finset.prod_pos
    intro s _
    exact ENNReal.toReal_pos (hpos k _ _).ne' (PMF.apply_ne_top _ _)
  have hconst : ∀ k, E.actionPosterior p (τn k) cstar h = 1 := by
    intro k
    unfold Env.actionPosterior
    rw [hcom, mul_zero, add_zero]
    exact div_self (mul_pos hp (hL k)).ne'
  have := hlim h
  simp only [hconst] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

lemma cont_nonneg {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (hpay : ∀ r c, 0 ≤ E.pay r c) (τ : E.History → PMF E.C) (σS : E.History → R)
    (h : E.History) : 0 ≤ E.contValue δ τ σS h := by
  have := V_le_cont E hb hdq τ σS (fun _ => 0) 0 le_rfl (fun _ => by simp)
    (fun h => by
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      exact const_le_w (τ h) _ B 0 (fun c => hb.hpay _ c) (fun c => hpay _ c)) h
  simpa using this


lemma depth_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS' t (h' ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g, hs g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g, hs g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, List.append_assoc, ih]

lemma cont_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS' h' := by
  unfold Env.contValue
  have := depth_shift E δ τ τ' σS σS' h h' hτ hs
  congr 1; funext t; simpa using this t []


end ReputationExit.ValueAux

-- ===== part L3B =====


namespace ReputationExit.ValueAux

open Filter Topology

noncomputable section

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Equilibrium continuation value (`δ = 1`). -/
def Wg (σ : E.Strategy) (h : E.History) : ℝ := E.contValue 1 σ.long σ.short h

/-- Value of taking `c` at `h` and then following `σ`. -/
def Qg (σ : E.Strategy) (h : E.History) (c : E.C) : ℝ :=
  E.pay (σ.short h) c + 1 * ∑ y, E.survSig (σ.short h) c y * Wg E σ (h ++ [(y, c)])

/-- Histories containing an action other than `cstar`. -/
def Rev (cstar : E.C) (h : E.History) : Prop := ∃ x ∈ h, x.2 ≠ cstar

variable {E}

lemma Rev_ext {cstar : E.C} {h : E.History} (hr : Rev E cstar h) (g : E.History) :
    Rev E cstar (h ++ g) := by
  obtain ⟨x, hx, hne⟩ := hr; exact ⟨x, List.mem_append_left _ hx, hne⟩

lemma Rev_snoc {cstar : E.C} (h : E.History) (y : Y) {c : E.C} (hc : c ≠ cstar) :
    Rev E cstar (h ++ [(y, c)]) := ⟨(y, c), by simp, hc⟩

section Bounded

variable {q B : ℝ} (hb : Bounds E 1 q B) (hq : 1 * q < 1)

include hb hq

lemma Wg_abs (σ : E.Strategy) (h : E.History) :
    |Wg E σ h| ≤ ∑' t : ℕ, B * (1 * q) ^ t := cont_abs_le E hb hq _ _ h

lemma bound_nonneg : 0 ≤ ∑' t : ℕ, B * (1 * q) ^ t :=
  tsum_nonneg (fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg zero_le_one hb.hq) _))

lemma Qg_abs (σ : E.Strategy) (h : E.History) (c : E.C) :
    |Qg E σ h c| ≤ B + 1 * (q * ∑' t : ℕ, B * (1 * q) ^ t) :=
  bell_abs E hb (σ.short h) (Wg E σ) h _ (bound_nonneg hb hq) (Wg_abs hb hq σ) c

lemma bellman_gen (σ : E.Strategy) (h : E.History) :
    Wg E σ h = ∑' c, (σ.long h c).toReal * Qg E σ h c :=
  cont_eq E hb hq σ.long σ.short h

lemma one_shot_gen (σ : E.Strategy)
    (hseq : ∀ h (τ : E.History → PMF E.C),
      E.contValue 1 τ σ.short h ≤ E.contValue 1 σ.long σ.short h)
    (h : E.History) (c : E.C) : Qg E σ h c ≤ Wg E σ h := by
  classical
  let τ : E.History → PMF E.C := fun g => if g = h then PMF.pure c else σ.long g
  have hext : ∀ y, E.contValue 1 τ σ.short (h ++ [(y, c)]) = Wg E σ (h ++ [(y, c)]) := by
    intro y
    unfold Wg
    apply cont_congr_ext
    intro g
    have : h ++ [(y, c)] ++ g ≠ h := by
      intro e; have := congrArg List.length e; simp at this
    simp [τ, this]
  have h1 := hseq h τ
  rw [cont_eq E hb hq τ σ.short h] at h1
  have hτ : τ h = PMF.pure c := by simp [τ]
  rw [hτ, w_pure] at h1
  unfold Qg
  have e : ∑ y, E.survSig (σ.short h) c y * E.contValue 1 τ σ.short (h ++ [(y, c)]) =
      ∑ y, E.survSig (σ.short h) c y * Wg E σ (h ++ [(y, c)]) :=
    Finset.sum_congr rfl (fun y _ => by rw [hext y])
  rw [e] at h1
  exact h1

lemma pos_eq (σ : E.Strategy)
    (hseq : ∀ h (τ : E.History → PMF E.C),
      E.contValue 1 τ σ.short h ≤ E.contValue 1 σ.long σ.short h)
    (h : E.History) (c : E.C) (hpos : 0 < (σ.long h c).toReal) : Qg E σ h c = Wg E σ h := by
  set K := B + 1 * (q * ∑' t : ℕ, B * (1 * q) ^ t)
  have hQ := Qg_abs hb hq σ h
  have hW := Wg_abs hb hq σ h
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hQ c)
  set Wh := Wg E σ h
  have hs : Summable (fun c' => (σ.long h c').toReal * (Wh - Qg E σ h c')) :=
    w_summable _ _ (|Wh| + K) (fun c' => (abs_sub _ _).trans (by linarith [hQ c']))
  have hsum : ∑' c', (σ.long h c').toReal * (Wh - Qg E σ h c') = 0 := by
    have e1 : ∀ c', (σ.long h c').toReal * (Wh - Qg E σ h c') =
        (σ.long h c').toReal * Wh - (σ.long h c').toReal * Qg E σ h c' := fun c' => by ring
    rw [tsum_congr e1, Summable.tsum_sub (w_summable _ _ |Wh| (fun _ => le_rfl))
      (w_summable _ _ K hQ), w_const, ← bellman_gen hb hq σ h]
    ring
  have hnn : ∀ c', 0 ≤ (σ.long h c').toReal * (Wh - Qg E σ h c') := fun c' =>
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (one_shot_gen hb hq σ hseq h c'))
  have hz := (hasSum_zero_iff_of_nonneg hnn).1 (hsum ▸ hs.hasSum)
  have := congrFun hz c
  simp only [Pi.zero_apply] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

end Bounded

section Markov

variable {cstar : E.C} {p : ℝ} {σ : E.Strategy} {μ : E.History → ℝ}

lemma mu_rev (hp : 0 < p) (hm : E.IsMarkovPerfect cstar 1 p σ μ) {h : E.History}
    (hr : Rev E cstar h) : μ h = 1 :=
  belief_one E cstar p hp σ μ hm.1.2.2.2.2 h hr

lemma strat_rev (hp : 0 < p) (hm : E.IsMarkovPerfect cstar 1 p σ μ) {g g' : E.History}
    (hg : Rev E cstar g) (hg' : Rev E cstar g') :
    σ.long g = σ.long g' ∧ σ.short g = σ.short g' :=
  hm.2 _ _ (by rw [mu_rev hp hm hg, mu_rev hp hm hg'])

lemma W_rev_const (hp : 0 < p) (hm : E.IsMarkovPerfect cstar 1 p σ μ) {g g' : E.History}
    (hg : Rev E cstar g) (hg' : Rev E cstar g') : Wg E σ g = Wg E σ g' := by
  unfold Wg
  exact cont_shift E 1 _ _ _ _ g g'
    (fun k => (strat_rev hp hm (Rev_ext hg k) (Rev_ext hg' k)).1)
    (fun k => (strat_rev hp hm (Rev_ext hg k) (Rev_ext hg' k)).2)

end Markov

end

end ReputationExit.ValueAux

-- ===== part L3C =====


namespace ReputationExit.TopAux

open MeasureTheory Filter Topology

noncomputable section

lemma int_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (g : X → ℝ) (hg : Continuous g) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable g μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable μ

/-- Joint continuity of `z ↦ ∫ F z d(m z)` for a continuous family of integrands on a compact
space and a weakly continuous family of probability measures. -/
lemma cont_int {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (m : Z → ProbabilityMeasure X) (hm : Continuous m) (F : Z → X → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun z => ∫ x, F z x ∂(m z : Measure X)) := by
  have hFz : ∀ z, Continuous (F z) := fun z => hF.comp (Continuous.prodMk_right z)
  rw [continuous_iff_continuousAt]
  intro z0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Fc : C(Z, C(X, ℝ)) := ContinuousMap.curry ⟨Function.uncurry F, hF⟩
  have hu := (ContinuousMap.tendsto_iff_tendstoUniformly).1 (Fc.continuous.tendsto z0)
  rw [Metric.tendstoUniformly_iff] at hu
  have h1 := hu (ε / 2) (by linarith)
  let g : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨F z0, hFz z0⟩
  have hw : Continuous (fun z => ∫ x, g x ∂(m z : Measure X)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hm
  have h2 := Metric.tendsto_nhds.1 (hw.tendsto z0) (ε / 2) (by linarith)
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [Fc, ContinuousMap.curry_apply, ContinuousMap.coe_mk, Function.uncurry_apply_pair]
    at hz1
  have hg : ∀ x, g x = F z0 x := fun x => rfl
  simp only [hg] at hz2
  rw [Real.dist_eq] at hz2 ⊢
  have hint : ∀ z', Integrable (F z') (m z : Measure X) := fun z' =>
    int_of_cont _ (hFz z') _
  have hdiff : |∫ x, F z x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z : Measure X)| ≤ ε / 2 := by
    rw [← integral_sub (hint z) (hint z0)]
    have := norm_integral_le_of_norm_le_const (μ := (m z : Measure X))
      (f := fun x => F z x - F z0 x) (C := ε / 2)
      (Filter.Eventually.of_forall (fun x => by
        have := hz1 x
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs, abs_sub_comm]; exact this.le))
    simpa using this
  calc |∫ x, F z x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z0 : Measure X)|
      ≤ |∫ x, F z x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z : Measure X)| +
        |∫ x, F z0 x ∂(m z : Measure X) - ∫ x, F z0 x ∂(m z0 : Measure X)| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end

end ReputationExit.TopAux

-- ===== part L3D =====


namespace ReputationExit.L3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]

/-- The product law as a probability measure. -/
def pm (α : MixedProfile A) : ProbabilityMeasure (∀ i, A i) := ProbabilityMeasure.pi α

omit [∀ i, CompactSpace (A i)] [∀ i, TopologicalSpace.MetrizableSpace (A i)]
  [∀ i, BorelSpace (A i)] in
lemma pm_coe (α : MixedProfile A) : (pm α : Measure (∀ i, A i)) = profileMeasure α := rfl

lemma pm_cont : Continuous (pm (A := A)) := ProbabilityMeasure.continuous_pi

instance (α : MixedProfile A) : IsProbabilityMeasure (profileMeasure α) := by
  rw [← pm_coe]; infer_instance

lemma expect_cont (g : (∀ i, A i) → ℝ) (hg : Continuous g) :
    Continuous (fun α : MixedProfile A => StageGame.expect α g) := by
  have := cont_int (Z := MixedProfile A) pm pm_cont (fun _ a => g a)
    (hg.comp continuous_snd)
  simpa [StageGame.expect, pm_coe] using this

lemma int_cont (α : MixedProfile A) (g : (∀ i, A i) → ℝ) (hg : Continuous g) :
    Integrable g (profileMeasure α) := int_of_cont g hg _

lemma int_pos (α : MixedProfile A) (g : (∀ i, A i) → ℝ) (hg : Continuous g)
    (hpos : ∀ a, 0 < g a) : 0 < StageGame.expect α g := by
  have hne : Nonempty (∀ i, A i) := by
    by_contra hc; rw [not_nonempty_iff] at hc
    have := measure_univ (μ := profileMeasure α)
    rw [Set.univ_eq_empty_iff.2 hc, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨a0, -, ha0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have : StageGame.expect α (fun _ => g a0) ≤ StageGame.expect α g :=
    integral_mono (integrable_const _) (int_cont α g hg) (fun a => ha0 (Set.mem_univ a))
  have e : StageGame.expect α (fun _ => g a0) = g a0 := by simp [StageGame.expect]
  rw [e] at this; linarith [hpos a0]

lemma int_lt (α : MixedProfile A) (g₁ g₂ : (∀ i, A i) → ℝ) (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (hlt : ∀ a, g₁ a < g₂ a) :
    StageGame.expect α g₁ < StageGame.expect α g₂ := by
  have := int_pos α (fun a => g₂ a - g₁ a) (h₂.sub h₁) (fun a => sub_pos.2 (hlt a))
  unfold StageGame.expect at this ⊢
  rw [integral_sub (int_cont α _ h₂) (int_cont α _ h₁)] at this
  linarith

/-- Unpacked standing assumptions. -/
structure SA (G : StageGame n A Y) (ξ Bv : ℝ) : Prop where
  hξ : 0 < ξ
  hξ1 : ξ < 1
  hBv : 0 ≤ Bv
  hu : ∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2
  hv : Continuous fun x : (∀ j, A j) × G.C => G.v x.1 x.2
  hvb : ∀ a, ∀ c ∈ G.C, |G.v a c| ≤ Bv
  hv0 : ∀ a, ∀ c ∈ G.C, 0 ≤ G.v a c
  hρ0 : ∀ a, ∀ c ∈ G.C, ∀ y, 0 ≤ G.ρ a c y
  hρm : ∀ c ∈ G.C, ∀ y, Measurable fun a => G.ρ a c y
  hρ1 : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1
  hf : Continuous fun x : (∀ j, A j) × G.C => G.f x.1 x.2
  hfpos : ∀ a, ∀ c ∈ G.C, 0 < G.f a c
  hfle : ∀ a, ∀ c ∈ G.C, G.f a c ≤ 1 - ξ

lemma sa_of (G : StageGame n A Y) (hG : G.Standing) [Nonempty (∀ i, A i)] :
    ∃ ξ Bv, SA G ξ Bv := by
  obtain ⟨⟨-, hu, -, hv, ⟨Bv, hvb⟩, hv0, hρ0, hρm⟩, hρ1, ξ, hξ, hf, hfb⟩ := hG
  have a0 : ∀ i, A i := Classical.arbitrary _
  have hξ1 : ξ < 1 := by
    have := hfb a0 0 G.zero_mem; linarith [this.1, this.2]
  exact ⟨ξ, Bv, ⟨hξ, hξ1, (abs_nonneg _).trans (hvb a0 0 G.zero_mem), hu, hv, hvb, hv0, hρ0,
    hρm, hρ1, hf, fun a c hc => (hfb a c hc).1, fun a c hc => (hfb a c hc).2⟩⟩

variable {G : StageGame n A Y} {ξ Bv : ℝ}

lemma f_cont (h : SA G ξ Bv) (c : G.C) : Continuous fun a : (∀ i, A i) => G.f a c :=
  h.hf.comp (Continuous.prodMk_left c)

lemma v_cont (h : SA G ξ Bv) (c : G.C) : Continuous fun a : (∀ i, A i) => G.v a c :=
  h.hv.comp (Continuous.prodMk_left c)

lemma fρ_int (h : SA G ξ Bv) (α : MixedProfile A) (c : G.C) (y : Y) :
    Integrable (fun a => G.f a c * G.ρ a c y) (profileMeasure α) := by
  refine Integrable.of_bound (((f_cont h c).measurable.mul (h.hρm c c.2 y)).aestronglyMeasurable)
    1 (Filter.Eventually.of_forall (fun a => ?_))
  have h1 := h.hfpos a c c.2; have h2 := h.hfle a c c.2
  have h3 := h.hρ0 a c c.2 y
  have h4 : G.ρ a c y ≤ 1 := by
    have := h.hρ1 a c c.2
    rw [← this]
    exact Finset.single_le_sum (fun y' _ => h.hρ0 a c c.2 y') (Finset.mem_univ y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.le h3)]
  nlinarith [h.hξ]

lemma surv_eq_sum (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.surv α c = ∑ y, G.toEnv.survSig α c y := by
  show StageGame.expect α (fun a => G.f a c) = ∑ y, StageGame.expect α (fun a => G.f a c * G.ρ a c y)
  unfold StageGame.expect
  rw [← integral_finsetSum _ (fun y _ => fρ_int h α c y)]
  congr 1; funext a
  rw [← Finset.mul_sum, h.hρ1 a c c.2, mul_one]

lemma surv_le (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.surv α c ≤ 1 - ξ := by
  show StageGame.expect α (fun a => G.f a c) ≤ 1 - ξ
  have := integral_mono (μ := profileMeasure α) (int_cont α _ (f_cont h c))
    (integrable_const (1 - ξ)) (fun a => h.hfle a c c.2)
  simpa [StageGame.expect] using this

lemma surv_pos (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    0 < G.toEnv.surv α c :=
  int_pos α _ (f_cont h c) (fun a => h.hfpos a c c.2)

lemma pay_nonneg (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    0 ≤ G.toEnv.pay α c :=
  integral_nonneg (fun a => mul_nonneg (h.hfpos a c c.2).le (h.hv0 a c c.2))

lemma pay_abs (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    |G.toEnv.pay α c| ≤ Bv := by
  show |∫ a, G.f a c * G.v a c ∂(profileMeasure α)| ≤ Bv
  have := norm_integral_le_of_norm_le_const (μ := profileMeasure α)
    (f := fun a => G.f a c * G.v a c) (C := Bv) (Filter.Eventually.of_forall (fun a => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.hfpos a c c.2)]
      have := h.hvb a c c.2
      have := h.hfle a c c.2
      have := h.hξ
      nlinarith [abs_nonneg (G.v a c), h.hfpos a c c.2]))
  simpa using this

lemma bounds (h : SA G ξ Bv) : Bounds G.toEnv 1 (1 - ξ) Bv where
  hδ := zero_le_one
  hq := by linarith [h.hξ1]
  hB := h.hBv
  hss r c y := integral_nonneg (fun a => mul_nonneg (h.hfpos a c c.2).le (h.hρ0 a c c.2 y))
  hsum r c := by rw [← surv_eq_sum h]; exact surv_le h r c
  hpay r c := pay_abs h r c

lemma hdq (h : SA G ξ Bv) : 1 * (1 - ξ) < 1 := by linarith [h.hξ]

lemma surv_lt_one (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.surv α c < 1 := by linarith [surv_le h α c, h.hξ]

end

end ReputationExit.L3

-- ===== part L3E =====


namespace ReputationExit.L3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux

noncomputable section

lemma mixBelief_apply' {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c x : C) :
    (mixBelief μ τ c x) = ENNReal.ofReal (clip01 μ) * τ x +
      ENNReal.ofReal (1 - clip01 μ) * (PMF.pure c x) := by
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin]

lemma mixBelief_one {C : Set ℝ} (τ : PMF C) (c : C) : mixBelief 1 τ c = τ := by
  ext x; rw [mixBelief_apply']; simp [clip01]

lemma supp_single {C : Type*} (τ : PMF C) (c0 : C) (h : ∀ c, c ≠ c0 → τ c = 0) :
    τ.support = {c0} := by
  apply Set.Subset.antisymm
  · intro c hc; by_contra hne; exact hc (h c hne)
  · intro c hc
    rw [Set.mem_singleton_iff] at hc; subst hc
    obtain ⟨d, hd⟩ := τ.support_nonempty
    by_contra hne
    have : d = c := by by_contra hdc; exact hd (h d hdc)
    exact hne (this ▸ hd)

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ}

/-- `Q` at a history whose children all have value `w`. -/
lemma Q_const (h : SA G ξ Bv) (σ : G.toEnv.Strategy) (g : G.toEnv.History) (c : G.toEnv.C)
    (w : ℝ) (hw : ∀ y, Wg G.toEnv σ (g ++ [(y, c)]) = w) :
    Qg G.toEnv σ g c = StageGame.expect (σ.short g) (fun a => G.f a c * (G.v a c + w)) := by
  unfold Qg
  simp only [hw, one_mul]
  rw [← Finset.sum_mul, ← surv_eq_sum h]
  show StageGame.expect (σ.short g) (fun a => G.f a c * G.v a c) +
    StageGame.expect (σ.short g) (fun a => G.f a c) * w = _
  unfold StageGame.expect
  have e : (fun a => G.f a c * (G.v a c + w)) = fun a => G.f a c * G.v a c + G.f a c * w := by
    funext a; ring
  rw [e, integral_add (f := fun a => G.f a c * G.v a c) (g := fun a => G.f a c * w)
    (int_cont _ _ ((f_cont h c).mul (v_cont h c)))
    ((int_cont _ _ (f_cont h c)).mul_const w), integral_mul_const]

lemma A1_strict (hA1 : G.Assumption1) (a : ∀ i, A i) (m : ℝ) (hm : 0 ≤ m) (c : G.C)
    (hc : (c : ℝ) ≠ 0) :
    G.f a c * (G.v a c + m) < G.f a 0 * (G.v a 0 + m) := by
  have h1 := (hA1 a m hm).1
  have h0 : (0 : ℝ) ∈ {c ∈ G.C | ∀ d ∈ G.C, G.f a d * (G.v a d + m) ≤ G.f a c * (G.v a c + m)} := by
    rw [h1]; rfl
  have hcn : (c : ℝ) ∉ {c ∈ G.C | ∀ d ∈ G.C, G.f a d * (G.v a d + m) ≤ G.f a c * (G.v a c + m)} := by
    rw [h1]; exact hc
  simp only [Set.mem_setOf_eq, not_and, not_forall, not_le] at hcn h0
  obtain ⟨d, hd, hlt⟩ := hcn c.2
  exact lt_of_lt_of_le hlt (h0.2 d hd)

variable {cstar : G.toEnv.C} {p : ℝ} {σ : G.toEnv.Strategy} {μ : G.toEnv.History → ℝ}

lemma W_nonneg (h : SA G ξ Bv) (σ : G.toEnv.Strategy) (g : G.toEnv.History) :
    0 ≤ Wg G.toEnv σ g :=
  cont_nonneg G.toEnv (bounds h) (hdq h) (pay_nonneg h) _ _ _

/-- After a revealing history the rational type plays `0`. -/
lemma long_rev (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) (c : G.toEnv.C) (hc : c ≠ G.toEnv.zero) : σ.long g c = 0 := by
  have hseq := hm.1.2.1
  have hw : ∀ (d : G.toEnv.C) y, Wg G.toEnv σ (g ++ [(y, d)]) = Wg G.toEnv σ g :=
    fun d y => W_rev_const hp hm (Rev_ext hg _) hg
  by_contra hne
  have hpos : 0 < (σ.long g c).toReal :=
    ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have e1 := pos_eq (bounds h) (hdq h) σ hseq g c hpos
  have e2 := one_shot_gen (bounds h) (hdq h) σ hseq g G.toEnv.zero
  rw [Q_const h σ g c _ (hw c)] at e1
  rw [Q_const h σ g _ _ (hw _)] at e2
  have hc' : (c : ℝ) ≠ 0 := fun e => hc (Subtype.ext e)
  have hlt := int_lt (σ.short g) (fun a => G.f a c * (G.v a c + Wg G.toEnv σ g))
    (fun a => G.f a G.toEnv.zero * (G.v a G.toEnv.zero + Wg G.toEnv σ g))
    ((f_cont h c).mul ((v_cont h c).add continuous_const))
    ((f_cont h G.toEnv.zero).mul ((v_cont h G.toEnv.zero).add continuous_const))
    (fun a => A1_strict hA1 a _ (W_nonneg h σ g) c hc')
  have : (G.toEnv.zero : ℝ) = 0 := rfl
  simp only [this] at hlt e2
  linarith

lemma nash_rev (hp : 0 < p) (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ)
    {g : G.toEnv.History} (hg : Rev G.toEnv cstar g) (hl : σ.long g = PMF.pure G.toEnv.zero) :
    σ.short g ∈ G.toEnv.resp (PMF.pure G.toEnv.zero) := by
  have := hm.1.2.2.1 g
  rwa [mu_rev hp hm hg, mixBelief_one, hl] at this

lemma long_rev_pure (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) : σ.long g = PMF.pure G.toEnv.zero := by
  ext c
  by_cases hc : c = G.toEnv.zero
  · subst hc
    rw [PMF.pure_apply, if_pos rfl]
    have hs := supp_single (σ.long g) G.toEnv.zero (long_rev h hA1 hp hm hg)
    have := (σ.long g).tsum_coe
    rw [tsum_eq_single G.toEnv.zero (fun c hc => long_rev h hA1 hp hm hg c hc)] at this
    exact this
  · rw [long_rev h hA1 hp hm hg c hc, PMF.pure_apply, if_neg hc]

/-- Repeated value bound. -/
lemma rv_le (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    G.toEnv.repeatedValue 1 α c ≤ Bv / ξ := by
  unfold Env.repeatedValue
  have h1 := surv_le h α c
  have h2 := pay_abs h α c
  have hξ := h.hξ
  rw [div_le_div_iff₀ (by linarith) hξ]
  have := (abs_le.1 h2).2
  nlinarith [pay_nonneg h α c]

lemma rv_nonneg (h : SA G ξ Bv) (α : MixedProfile A) (c : G.toEnv.C) :
    0 ≤ G.toEnv.repeatedValue 1 α c := by
  unfold Env.repeatedValue
  exact div_nonneg (pay_nonneg h α c) (by linarith [surv_lt_one h α c])

lemma rv_bdd_above (h : SA G ξ Bv) (c : G.toEnv.C) (S : Set (MixedProfile A)) :
    BddAbove ((fun r => G.toEnv.repeatedValue 1 r c) '' S) :=
  ⟨Bv / ξ, by rintro _ ⟨r, -, rfl⟩; exact rv_le h r c⟩

lemma rv_bdd_below (h : SA G ξ Bv) (c : G.toEnv.C) (S : Set (MixedProfile A)) :
    BddBelow ((fun r => G.toEnv.repeatedValue 1 r c) '' S) :=
  ⟨0, by rintro _ ⟨r, -, rfl⟩; exact rv_nonneg h r c⟩

/-- The value after a revealing history is at most `\bar V_0`. -/
lemma W_rev_le (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) {g : G.toEnv.History}
    (hg : Rev G.toEnv cstar g) : Wg G.toEnv σ g ≤ G.toEnv.upperStatic 1 := by
  have hseq := hm.1.2.1
  have hl := long_rev_pure h hA1 hp hm hg
  have hw : ∀ (d : G.toEnv.C) y, Wg G.toEnv σ (g ++ [(y, d)]) = Wg G.toEnv σ g :=
    fun d y => W_rev_const hp hm (Rev_ext hg _) hg
  have e := bellman_gen (bounds h) (hdq h) σ g
  rw [hl, w_pure] at e
  unfold Qg at e
  simp only [hw, one_mul] at e
  rw [← Finset.sum_mul, ← surv_eq_sum h] at e
  have hrv : G.toEnv.repeatedValue 1 (σ.short g) G.toEnv.zero = Wg G.toEnv σ g := by
    unfold Env.repeatedValue
    have := surv_lt_one h (σ.short g) G.toEnv.zero
    rw [div_eq_iff (by linarith)]; linarith
  rw [← hrv]
  exact le_csSup (rv_bdd_above h _ _) ⟨σ.short g, nash_rev hp hm hg hl, rfl⟩

end

end ReputationExit.L3

-- ===== part L3F =====


namespace ReputationExit.L3

open MeasureTheory Filter Topology ReputationExit.ValueAux ReputationExit.TopAux

noncomputable section

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    {G : StageGame n A Y} {ξ Bv : ℝ}

lemma lowerResp_le (h : SA G ξ Bv) (d : G.toEnv.C) : G.toEnv.lowerResp 1 d ≤ Bv / ξ := by
  unfold Env.lowerResp
  rcases Set.eq_empty_or_nonempty (G.toEnv.resp (PMF.pure d)) with he | ⟨r, hr⟩
  · rw [he, Set.image_empty, Real.sInf_empty]; exact div_nonneg h.hBv h.hξ.le
  · exact (csInf_le (rv_bdd_below h d _) ⟨r, hr, rfl⟩).trans (rv_le h r d)

lemma Vstar_eq (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) :
    G.toEnv.lowerStackelberg 1 = G.toEnv.lowerResp 1 cstar := by
  unfold Env.lowerStackelberg
  apply le_antisymm
  · exact csSup_le ⟨_, cstar, rfl⟩ (by rintro _ ⟨d, rfl⟩; exact hcs d)
  · exact le_csSup ⟨Bv / ξ, by rintro _ ⟨d, rfl⟩; exact lowerResp_le h d⟩ ⟨cstar, rfl⟩

lemma rv_ge_Vstar (h : SA G ξ Bv) {cstar : G.toEnv.C}
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) (r : MixedProfile A)
    (hr : r ∈ G.toEnv.resp (PMF.pure cstar)) :
    G.toEnv.lowerStackelberg 1 ≤ G.toEnv.repeatedValue 1 r cstar := by
  rw [Vstar_eq h hcs]
  exact csInf_le (rv_bdd_below h cstar _) ⟨r, hr, rfl⟩

lemma binary_zero_zero {C : Set ℝ} (β : ℝ) (z : C) : mixTwo β z z = PMF.pure z := by
  unfold mixTwo
  ext x
  rw [PMF.map_apply]
  simp only [ite_self]
  rw [tsum_fintype, Fintype.sum_bool]
  by_cases hx : x = z
  · subst hx
    have := (coin β).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at this
    simpa using this
  · simp [hx]

variable {cstar : G.toEnv.C} {p : ℝ} {σ : G.toEnv.Strategy} {μ : G.toEnv.History → ℝ}

/-- `c* ≠ 0` under strict IC, as soon as some revealing history exists. -/
lemma cstar_ne_zero (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ)
    (hcs : G.toEnv.IsLowerStackelbergAction 1 cstar) (hIC : G.toEnv.StrictIC 1 cstar)
    {g : G.toEnv.History} (hg : Rev G.toEnv cstar g) : cstar ≠ G.toEnv.zero := by
  intro hz
  have hl := long_rev_pure h hA1 hp hm hg
  set r := σ.short g
  have hr : r ∈ G.toEnv.resp (PMF.pure G.toEnv.zero) := nash_rev hp hm hg hl
  have hr' : r ∈ G.toEnv.resp (G.toEnv.binary 0 cstar) := by
    unfold Env.binary; rw [hz, binary_zero_zero]; exact hr
  have hic := hIC 0 ⟨le_rfl, zero_le_one⟩ r hr'
  rw [hz] at hic
  have hpos := surv_pos h r G.toEnv.zero
  have h1 : G.toEnv.repeatedValue 1 r G.toEnv.zero ≤ G.toEnv.upperStatic 1 :=
    le_csSup (rv_bdd_above h _ _) ⟨r, hr, rfl⟩
  have h2 : G.toEnv.lowerStackelberg 1 ≤ G.toEnv.repeatedValue 1 r G.toEnv.zero := by
    have := rv_ge_Vstar h hcs r (hz ▸ hr); rwa [hz] at this
  nlinarith

/-- Lemma 2 under `c* ≠ 0`: no action outside `{0, c*}` is ever played. -/
lemma long_other (h : SA G ξ Bv) (hA1 : G.Assumption1) (hp : 0 < p)
    (hm : G.toEnv.IsMarkovPerfect cstar 1 p σ μ) (hz : cstar ≠ G.toEnv.zero)
    (g : G.toEnv.History) (c : G.toEnv.C) (hc0 : c ≠ G.toEnv.zero) (hcs : c ≠ cstar) :
    σ.long g c = 0 := by
  have hseq := hm.1.2.1
  have hYne : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    have : Nonempty (∀ i, A i) := by
      by_contra hc; rw [not_nonempty_iff] at hc
      have := measure_univ (μ := profileMeasure (σ.short []))
      rw [Set.univ_eq_empty_iff.2 hc, measure_empty] at this
      exact zero_ne_one this
    obtain ⟨a⟩ := this
    have := h.hρ1 a 0 G.zero_mem
    simp at this
  obtain ⟨y0⟩ := hYne
  have hR : Rev G.toEnv cstar (g ++ [(y0, G.toEnv.zero)]) := Rev_snoc g y0 (Ne.symm hz)
  set w := Wg G.toEnv σ (g ++ [(y0, G.toEnv.zero)])
  have hw : ∀ (d : G.toEnv.C), d ≠ cstar → ∀ y, Wg G.toEnv σ (g ++ [(y, d)]) = w :=
    fun d hd y => W_rev_const hp hm (Rev_snoc g y hd) hR
  by_contra hne
  have hpos : 0 < (σ.long g c).toReal := ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have e1 := pos_eq (bounds h) (hdq h) σ hseq g c hpos
  have e2 := one_shot_gen (bounds h) (hdq h) σ hseq g G.toEnv.zero
  rw [Q_const h σ g c _ (hw c hcs)] at e1
  rw [Q_const h σ g _ _ (hw _ (Ne.symm hz))] at e2
  have hc' : (c : ℝ) ≠ 0 := fun e => hc0 (Subtype.ext e)
  have hlt := int_lt (σ.short g) (fun a => G.f a c * (G.v a c + w))
    (fun a => G.f a G.toEnv.zero * (G.v a G.toEnv.zero + w))
    ((f_cont h c).mul ((v_cont h c).add continuous_const))
    ((f_cont h G.toEnv.zero).mul ((v_cont h G.toEnv.zero).add continuous_const))
    (fun a => A1_strict hA1 a _ (W_nonneg h σ _) c hc')
  linarith

/-! ## Beliefs at clean histories -/

def Clean (cstar : G.toEnv.C) (g : G.toEnv.History) : Prop := ∀ x ∈ g, x.2 = cstar

lemma clean_lik (cstar : G.toEnv.C) {g : G.toEnv.History} (hc : Clean cstar g) :
    G.toEnv.actionLik (Env.committed cstar) g = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := hc _ (List.get_mem g s)
  rw [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_tendsto (τn : ℕ → G.toEnv.History → PMF G.toEnv.C) (τ : G.toEnv.History → PMF G.toEnv.C)
    (hτ : ∀ h c, Tendsto (fun n => (τn n h c).toReal) atTop (𝓝 (τ h c).toReal))
    (g : G.toEnv.History) :
    Tendsto (fun n => G.toEnv.actionLik (τn n) g) atTop (𝓝 (G.toEnv.actionLik τ g)) := by
  unfold Env.actionLik
  exact tendsto_finsetProd _ (fun s _ => hτ _ _)

lemma lik_nonneg (τ : G.toEnv.History → PMF G.toEnv.C) (g : G.toEnv.History) :
    0 ≤ G.toEnv.actionLik τ g :=
  Finset.prod_nonneg (fun s _ => ENNReal.toReal_nonneg)

lemma lik_le_one (τ : G.toEnv.History → PMF G.toEnv.C) (g : G.toEnv.History) :
    G.toEnv.actionLik τ g ≤ 1 :=
  Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg)
    (fun s _ => ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _))

lemma mu_clean (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hse : G.toEnv.IsSequentialEquilibrium cstar 1 p σ μ) {g : G.toEnv.History}
    (hc : Clean cstar g) :
    μ g = p * G.toEnv.actionLik σ.long g / (p * G.toEnv.actionLik σ.long g + (1 - p)) := by
  obtain ⟨τn, -, hτ, hlim⟩ := hse.2.2.2.2
  have hL := lik_tendsto τn σ.long hτ g
  have hden : p * G.toEnv.actionLik σ.long g + (1 - p) ≠ 0 := by
    have := lik_nonneg σ.long g; nlinarith [hp.1, hp.2]
  have h2 : Tendsto (fun n => G.toEnv.actionPosterior p (τn n) cstar g) atTop
      (𝓝 (p * G.toEnv.actionLik σ.long g / (p * G.toEnv.actionLik σ.long g + (1 - p)))) := by
    unfold Env.actionPosterior
    simp only [clean_lik cstar hc, mul_one]
    exact (hL.const_mul p).div ((hL.const_mul p).add_const _) hden
  exact tendsto_nhds_unique (hlim g) h2

lemma mu_one_p (hse : G.toEnv.IsSequentialEquilibrium cstar 1 1 σ μ) (g : G.toEnv.History) :
    μ g = 1 := by
  obtain ⟨τn, hpos, -, hlim⟩ := hse.2.2.2.2
  have hc : ∀ n, G.toEnv.actionPosterior 1 (τn n) cstar g = 1 := by
    intro n
    unfold Env.actionPosterior
    have : 0 < G.toEnv.actionLik (τn n) g := by
      unfold Env.actionLik
      exact Finset.prod_pos (fun s _ => ENNReal.toReal_pos (hpos n _ _).ne' (PMF.apply_ne_top _ _))
    simp only [sub_self, zero_mul, add_zero, one_mul]
    exact div_self this.ne'
  have := hlim g
  simp only [hc] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

end

end ReputationExit.L3

-- ===== part PX1 =====


namespace ReputationExit.PX

open MeasureTheory Filter Topology Set ReputationExit.L3 ReputationExit.TopAux

noncomputable section

/-- Action set `{0} ∪ {2^{-j} : j ∈ ℕ}`. -/
def KS : Set ℝ := insert 0 (range fun j : ℕ => (1 / 2 : ℝ) ^ j)

lemma KS_compact : IsCompact KS :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).isCompact_insert_range

abbrev X : Type := ↥KS

instance : CompactSpace X := isCompact_iff_compactSpace.mp KS_compact

lemma X_nonneg (x : X) : 0 ≤ (x : ℝ) := by
  rcases x.2 with h | ⟨j, hj⟩
  · rw [h]
  · rw [← hj]; positivity

lemma X_le_one (x : X) : (x : ℝ) ≤ 1 := by
  rcases x.2 with h | ⟨j, hj⟩
  · rw [h]; norm_num
  · rw [← hj]; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma X_cases (x : X) : (x : ℝ) = 0 ∨ ∃ j : ℕ, (x : ℝ) = (1 / 2 : ℝ) ^ j := by
  rcases x.2 with h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj.symm⟩

def x0 : X := ⟨0, mem_insert _ _⟩
def x1 : X := ⟨1, mem_insert_of_mem _ ⟨0, by simp⟩⟩
def xp (j : ℕ) : X := ⟨(1 / 2 : ℝ) ^ j, mem_insert_of_mem _ ⟨j, rfl⟩⟩

lemma x0_val : (x0 : ℝ) = 0 := rfl
lemma x1_val : (x1 : ℝ) = 1 := rfl

lemma eq_x0 {x : X} (h : (x : ℝ) = 0) : x = x0 := Subtype.ext h
lemma eq_x1 {x : X} (h : (x : ℝ) = 1) : x = x1 := Subtype.ext h

abbrev AA : Fin 2 → Type := fun _ => X

def wt (c : ℝ) : ℝ := min 1 (max 0 c)

lemma wt_cont : Continuous wt := continuous_const.min (continuous_const.max continuous_id)
lemma wt_zero : wt 0 = 0 := by simp [wt]
lemma wt_of_ge {c : ℝ} (h : 1 ≤ c) : wt c = 1 := by
  unfold wt; rw [max_eq_right (by linarith), min_eq_left h]
lemma wt_nonneg (c : ℝ) : 0 ≤ wt c := le_min zero_le_one (le_max_left _ _)
lemma wt_le_one (c : ℝ) : wt c ≤ 1 := min_le_left _ _

/-- `ψ(t,c) = √t · sin²(π c / 2t)`. -/
def psi (t c : ℝ) : ℝ := Real.sqrt t * Real.sin (Real.pi * c / (2 * t)) ^ 2

lemma psi_nonneg (t c : ℝ) : 0 ≤ psi t c := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

lemma psi_le_sqrt (t c : ℝ) : psi t c ≤ Real.sqrt t :=
  mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sin_sq_le_one _)

lemma psi_zero (c : ℝ) : psi 0 c = 0 := by simp [psi]

lemma psi_cont : Continuous (fun p : ℝ × ℝ => psi p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, c⟩
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, psi_zero]
    have hs : Tendsto (fun p : ℝ × ℝ => Real.sqrt p.1) (𝓝 ((0 : ℝ), c)) (𝓝 0) := by
      have := (Real.continuous_sqrt.comp continuous_fst).tendsto ((0 : ℝ), c)
      simp only [Function.comp_def, Real.sqrt_zero] at this
      exact this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun p => psi_nonneg p.1 p.2) (fun p => psi_le_sqrt p.1 p.2)
  · apply ContinuousAt.mul
    · exact (Real.continuous_sqrt.comp continuous_fst).continuousAt
    · apply ContinuousAt.pow
      apply Real.continuous_sin.continuousAt.comp
      apply ContinuousAt.div
      · exact (continuous_const.mul continuous_snd).continuousAt
      · exact (continuous_const.mul continuous_fst).continuousAt
      · simpa using ht

/-- Dyadic costs `1 + q / 2^k`. -/
def D : Set ℝ := range fun km : ℕ × ℕ => 1 + (km.2 : ℝ) / 2 ^ km.1

def CC : Set ℝ := insert 0 D

lemma D_ge {c : ℝ} (hc : c ∈ D) : 1 ≤ c := by
  obtain ⟨⟨k, q⟩, rfl⟩ := hc
  have : 0 ≤ (q : ℝ) / 2 ^ k := by positivity
  simp only; linarith

lemma CC_countable : CC.Countable := (countable_range _).insert 0

def u0 (a : ∀ i, AA i) (c : ℝ) : ℝ :=
  (1 - wt c) * (-((a 0 : X) : ℝ)) +
    wt c * (-(((a 0 : X) : ℝ) * (1 - ((a 0 : X) : ℝ))) - ((a 1 : X) : ℝ) * ((a 0 : X) : ℝ))

def u1 (a : ∀ i, AA i) (c : ℝ) : ℝ :=
  (1 - wt c) * ((a 1 : X) : ℝ) +
    wt c * (-((a 1 : X) : ℝ) + ((a 0 : X) : ℝ) * psi ((a 1 : X) : ℝ) c)

def vv (a : ∀ i, AA i) (c : ℝ) : ℝ := 2 * (1 - wt c) + wt c * (1 - ((a 0 : X) : ℝ))

lemma coord_cont (i : Fin 2) :
    Continuous fun p : (∀ j, AA j) × ℝ => ((p.1 i : X) : ℝ) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)

lemma u0_cont : Continuous fun p : (∀ j, AA j) × ℝ => u0 p.1 p.2 := by
  unfold u0
  have h0 := coord_cont 0
  have h1 := coord_cont 1
  have hw : Continuous fun p : (∀ j, AA j) × ℝ => wt p.2 := wt_cont.comp continuous_snd
  fun_prop

lemma u1_cont : Continuous fun p : (∀ j, AA j) × ℝ => u1 p.1 p.2 := by
  unfold u1
  have h0 := coord_cont 0
  have h1 := coord_cont 1
  have hw : Continuous fun p : (∀ j, AA j) × ℝ => wt p.2 := wt_cont.comp continuous_snd
  have hp : Continuous fun p : (∀ j, AA j) × ℝ => psi ((p.1 1 : X) : ℝ) p.2 :=
    psi_cont.comp (h1.prodMk continuous_snd)
  fun_prop

lemma vv_cont : Continuous fun p : (∀ j, AA j) × ℝ => vv p.1 p.2 := by
  unfold vv
  have h0 := coord_cont 0
  have hw : Continuous fun p : (∀ j, AA j) × ℝ => wt p.2 := wt_cont.comp continuous_snd
  fun_prop

/-- The counterexample stage game (`f` is a placeholder; the designer replaces it). -/
def G0 : StageGame 2 AA Unit where
  C := CC
  zero_mem := mem_insert _ _
  u := ![u0, u1]
  v := vv
  f := fun _ _ => 1 / 2
  ρ := fun _ _ _ => 1

end

end ReputationExit.PX

-- ===== part PX2 =====


namespace ReputationExit.PX

open MeasureTheory Filter Topology Set ReputationExit.L3 ReputationExit.TopAux

noncomputable section

lemma int_eval (α : MixedProfile AA) (i : Fin 2) (g : X → ℝ) (hg : Continuous g) :
    ∫ a, g (a i) ∂(profileMeasure α) = ∫ x, g x ∂(α i : Measure X) :=
  integral_comp_eval (μ := fun i => (α i : Measure (AA i))) hg.aestronglyMeasurable

lemma ae_eval (α : MixedProfile AA) (i : Fin 2) {P : X → Prop}
    (h : ∀ᵐ x ∂(α i : Measure X), P x) : ∀ᵐ a ∂(profileMeasure α), P (a i) :=
  (measurePreserving_eval (fun i => (α i : Measure (AA i))) i).quasiMeasurePreserving.ae h

def mean (μ : ProbabilityMeasure X) : ℝ := ∫ x, (x : ℝ) ∂(μ : Measure X)

lemma val_int (μ : ProbabilityMeasure X) : Integrable (fun x : X => (x : ℝ)) (μ : Measure X) :=
  int_of_cont _ continuous_subtype_val _

lemma mean_nonneg (μ : ProbabilityMeasure X) : 0 ≤ mean μ :=
  integral_nonneg fun x => X_nonneg x

lemma mean_le_one (μ : ProbabilityMeasure X) : mean μ ≤ 1 := by
  have : mean μ ≤ ∫ _x, (1 : ℝ) ∂(μ : Measure X) :=
    integral_mono (val_int μ) (integrable_const _) fun x => X_le_one x
  simpa using this

lemma int_affine (μ : ProbabilityMeasure X) (κ l : ℝ) :
    ∫ x, (κ + l * (x : ℝ)) ∂(μ : Measure X) = κ + l * mean μ := by
  rw [integral_add (integrable_const _) ((val_int μ).const_mul l), integral_const_mul]
  simp [mean]

lemma int_eval_affine (α : MixedProfile AA) (i : Fin 2) (κ l : ℝ) :
    ∫ a, (κ + l * ((a i : X) : ℝ)) ∂(profileMeasure α) = κ + l * mean (α i) := by
  rw [int_eval α i (fun x => κ + l * (x : ℝ)) (by fun_prop)]
  exact int_affine _ κ l

lemma mean_eq_zero_of_ae {μ : ProbabilityMeasure X} (h : ∀ᵐ x ∂(μ : Measure X), x = x0) :
    mean μ = 0 := by
  unfold mean
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (h.mono fun x hx => by rw [hx]; rfl)]
  simp

lemma ae_x0_of_mean {μ : ProbabilityMeasure X} (h : mean μ = 0) :
    ∀ᵐ x ∂(μ : Measure X), x = x0 := by
  have := (integral_eq_zero_iff_of_nonneg (fun x => X_nonneg x) (val_int μ)).1 h
  exact this.mono fun x hx => eq_x0 hx

lemma dev_pure {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    (G : StageGame n A Y) (i : Fin n) (α : MixedProfile A) (c : G.C) (b : A i) :
    G.devPayoff i α (PMF.pure c) b =
      ∫ a, G.u i (Function.update a i b) c ∂(profileMeasure α) := by
  unfold StageGame.devPayoff
  rw [tsum_eq_single c (fun c' hc' => by simp [PMF.pure_apply, hc'])]
  simp [PMF.pure_apply]

lemma dev0 (α : MixedProfile AA) (c : G0.C) (b : X) :
    G0.devPayoff 0 α (PMF.pure c) b =
      ((1 - wt c) * (-(b : ℝ)) + wt c * (-((b : ℝ) * (1 - b)))) +
        (-(wt c * b)) * mean (α 1) := by
  rw [dev_pure, ← int_eval_affine α 1]
  congr 1
  funext a
  change u0 (Function.update a 0 b) c = _
  simp only [u0]
  rw [Function.update_self, Function.update_of_ne (by decide)]
  ring

lemma dev1 (α : MixedProfile AA) (c : G0.C) (t : X) :
    G0.devPayoff 1 α (PMF.pure c) t =
      ((1 - wt c) * (t : ℝ) + wt c * (-(t : ℝ))) + (wt c * psi t c) * mean (α 0) := by
  rw [dev_pure, ← int_eval_affine α 0]
  congr 1
  funext a
  change u1 (Function.update a 1 t) c = _
  simp only [u1]
  rw [Function.update_self, Function.update_of_ne (by decide)]
  ring

lemma bestReplies_iff (α : MixedProfile AA) (γ : PMF G0.C) (i : Fin 2) (b : X) :
    b ∈ G0.bestReplies i α γ ↔ ∀ b' : X, G0.devPayoff i α γ b' ≤ G0.devPayoff i α γ b :=
  Iff.rfl

lemma ae_best (α : MixedProfile AA) (γ : PMF G0.C) (hα : α ∈ G0.nash γ) (i : Fin 2) :
    ∀ᵐ x ∂(α i : Measure X), x ∈ G0.bestReplies i α γ :=
  Filter.mem_of_superset Measure.support_mem_ae (hα i)

def p00 : ∀ i, AA i := ![x0, x0]
def p10 : ∀ i, AA i := ![x1, x0]
def p01 : ∀ i, AA i := ![x0, x1]

lemma eq_two (a : ∀ i, AA i) : a = ![a 0, a 1] := by
  funext i; fin_cases i <;> rfl

lemma int_two (α : MixedProfile AA) (h1 : ∀ᵐ x ∂(α 1 : Measure X), x = x0)
    (h0 : ∀ᵐ x ∂(α 0 : Measure X), x = x0 ∨ x = x1) (h : (∀ i, AA i) → ℝ) :
    ∫ a, h a ∂(profileMeasure α) = h p00 + (h p10 - h p00) * mean (α 0) := by
  have hae : ∀ᵐ a ∂(profileMeasure α),
      h a = h p00 + (h p10 - h p00) * ((a 0 : X) : ℝ) := by
    filter_upwards [ae_eval α 1 h1, ae_eval α 0 h0] with a ha1 ha0
    rw [eq_two a, ha1]
    rcases ha0 with ha0 | ha0
    · rw [ha0]; simp [p00, x0_val]
    · rw [ha0]; simp [p10, x1_val]
  rw [integral_congr_ae hae]
  have := int_eval_affine α 0 (h p00) (h p10 - h p00)
  rw [← this]

lemma int_pt (α : MixedProfile AA) {q0 q1 : X} (h0 : ∀ᵐ x ∂(α 0 : Measure X), x = q0)
    (h1 : ∀ᵐ x ∂(α 1 : Measure X), x = q1) (h : (∀ i, AA i) → ℝ) :
    ∫ a, h a ∂(profileMeasure α) = h ![q0, q1] := by
  have hae : ∀ᵐ a ∂(profileMeasure α), h a = h ![q0, q1] := by
    filter_upwards [ae_eval α 1 h1, ae_eval α 0 h0] with a ha1 ha0
    rw [eq_two a, ha1, ha0]
  rw [integral_congr_ae hae]
  simp

end

end ReputationExit.PX

-- ===== part PX3 =====


namespace ReputationExit.PX

open MeasureTheory Filter Topology Set ReputationExit.L3 ReputationExit.TopAux

noncomputable section

lemma wt_D {c : ℝ} (hc : c ∈ D) : wt c = 1 := wt_of_ge (D_ge hc)

lemma nashD {c : G0.C} (hc : (c : ℝ) ∈ D) {α : MixedProfile AA}
    (hα : α ∈ G0.nash (PMF.pure c)) :
    (∀ᵐ x ∂(α 1 : Measure X), x = x0) ∧ (∀ᵐ x ∂(α 0 : Measure X), x = x0 ∨ x = x1) ∧
      ∀ t : X, -(t : ℝ) + mean (α 0) * psi t c ≤ 0 := by
  have hw := wt_D hc
  have B0 := ae_best α _ hα 0
  have B1 := ae_best α _ hα 1
  have d0 : ∀ b : X, G0.devPayoff 0 α (PMF.pure c) b =
      -((b : ℝ) * (1 - b)) - b * mean (α 1) := by
    intro b; rw [dev0, hw]; ring
  have d1 : ∀ t : X, G0.devPayoff 1 α (PMF.pure c) t = -(t : ℝ) + mean (α 0) * psi t c := by
    intro t; rw [dev1, hw]; ring
  have hm1 : mean (α 1) = 0 := by
    by_contra hne
    have hpos : 0 < mean (α 1) := lt_of_le_of_ne (mean_nonneg _) (Ne.symm hne)
    have a0 : ∀ᵐ x ∂(α 0 : Measure X), x = x0 := by
      filter_upwards [B0] with x hx
      have := hx x0
      simp only [d0, x0_val] at this
      have h0 := X_nonneg x
      have h1 := X_le_one x
      have hxm : (x : ℝ) * mean (α 1) ≤ 0 * mean (α 1) := by
        nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
      exact eq_x0 (le_antisymm (le_of_mul_le_mul_right hxm hpos) h0)
    have hm0 := mean_eq_zero_of_ae a0
    have a1 : ∀ᵐ x ∂(α 1 : Measure X), x = x0 := by
      filter_upwards [B1] with x hx
      have := hx x0
      simp only [d1, x0_val, hm0, psi_zero] at this
      exact eq_x0 (le_antisymm (by linarith) (X_nonneg x))
    exact hne (mean_eq_zero_of_ae a1)
  have a1 := ae_x0_of_mean hm1
  refine ⟨a1, ?_, ?_⟩
  · filter_upwards [B0] with x hx
    have := hx x0
    simp only [d0, x0_val, hm1] at this
    have h0 := X_nonneg x
    have h1 := X_le_one x
    have : (x : ℝ) * (1 - x) = 0 := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (eq_x0 h)
    · exact Or.inr (eq_x1 (by linarith))
  · haveI : (ae (α 1 : Measure X)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨x, hxB, hx0⟩ := (B1.and a1).exists
    subst hx0
    intro t
    have := hxB t
    simp only [d1, x0_val, psi_zero] at this
    linarith

lemma nash0 {α : MixedProfile AA} (hα : α ∈ G0.nash (PMF.pure G0.toEnv.zero)) :
    ∀ᵐ x ∂(α 1 : Measure X), x = x1 := by
  have B1 := ae_best α _ hα 1
  filter_upwards [B1] with x hx
  have := hx x1
  have hz : wt ((G0.toEnv.zero : G0.C) : ℝ) = 0 := wt_zero
  erw [dev1, dev1] at this
  rw [hz, x1_val] at this
  exact eq_x1 (le_antisymm (X_le_one x) (by linarith))

def dirX (x : X) : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩

def mixX (m : ℝ) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (1 - clip01 m) • Measure.dirac x0 + ENNReal.ofReal (clip01 m) • Measure.dirac x1, by
    constructor
    have h0 : 0 ≤ clip01 m := le_max_left _ _
    have h1 : clip01 m ≤ 1 := max_le zero_le_one (min_le_left _ _)
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0]
    simp⟩

lemma clip_eq {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : clip01 m = m := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma mean_mixX {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) : mean (mixX m) = m := by
  unfold mean mixX
  simp only [ProbabilityMeasure.coe_mk]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, clip_eq h0 h1, x0_val, x1_val]
  · rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]; ring
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma mixX_ae (m : ℝ) : ∀ᵐ x ∂(mixX m : Measure X), x = x0 ∨ x = x1 := by
  unfold mixX
  simp only [ProbabilityMeasure.coe_mk]
  rw [ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (ae_dirac_iff (measurableSet_singleton _ |>.union (measurableSet_singleton _)) |>.2 (Or.inl rfl)) _
  · exact Measure.ae_smul_measure (ae_dirac_iff (measurableSet_singleton _ |>.union (measurableSet_singleton _)) |>.2 (Or.inr rfl)) _

lemma dirX_ae (x : X) : ∀ᵐ y ∂(dirX x : Measure X), y = x :=
  (ae_dirac_iff (measurableSet_singleton x)).2 rfl

lemma mean_dirX (x : X) : mean (dirX x) = x := by
  unfold mean dirX; simp only [ProbabilityMeasure.coe_mk]; rw [integral_dirac]

def prof (m : ℝ) : MixedProfile AA := ![mixX m, dirX x0]

lemma supp_sub {μ : ProbabilityMeasure X} {S : Set X} (hS : IsClosed S) (h : ∀ᵐ x ∂(μ : Measure X), x ∈ S) :
    (μ : Measure X).support ⊆ S :=
  Measure.support_subset_of_isClosed hS h

lemma two_closed : IsClosed ({x | x = x0 ∨ x = x1} : Set X) := by
  have : ({x | x = x0 ∨ x = x1} : Set X) = {x0, x1} := by ext; simp
  rw [this]; exact (Set.toFinite _).isClosed

lemma prof_nash {c : G0.C} (hc : (c : ℝ) ∈ D) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1)
    (ht : ∀ t : X, -(t : ℝ) + m * psi t c ≤ 0) : prof m ∈ G0.nash (PMF.pure c) := by
  have hw := wt_D hc
  intro i
  fin_cases i
  · refine (supp_sub two_closed (mixX_ae m)).trans ?_
    intro x hx b'
    change G0.devPayoff 0 (prof m) (PMF.pure c) b' ≤ G0.devPayoff 0 (prof m) (PMF.pure c) x
    rw [dev0, dev0, hw]
    have : mean ((prof m) 1) = 0 := by
      change mean (dirX x0) = 0; rw [mean_dirX]; rfl
    rw [this]
    have hb0 := X_nonneg b'
    have hb1 := X_le_one b'
    rcases hx with hx | hx <;> rw [hx] <;> simp [x0_val, x1_val] <;> nlinarith
  · refine (supp_sub (isClosed_singleton (x := x0)) (dirX_ae x0)).trans ?_
    intro x hx t
    rw [Set.mem_singleton_iff.1 hx]
    change G0.devPayoff 1 (prof m) (PMF.pure c) t ≤ G0.devPayoff 1 (prof m) (PMF.pure c) x0
    rw [dev1, dev1, hw]
    have : mean ((prof m) 0) = m := mean_mixX h0 h1
    rw [this, x0_val, psi_zero]
    have := ht t
    linarith

def r0 : MixedProfile AA := ![dirX x0, dirX x1]

lemma r0_nash : r0 ∈ G0.nash (PMF.pure G0.toEnv.zero) := by
  have hz : wt ((G0.toEnv.zero : G0.C) : ℝ) = 0 := wt_zero
  intro i
  fin_cases i
  · refine (supp_sub (isClosed_singleton (x := x0)) (dirX_ae x0)).trans ?_
    intro x hx b'
    rw [Set.mem_singleton_iff.1 hx]
    change G0.devPayoff 0 r0 (PMF.pure G0.toEnv.zero) b' ≤ G0.devPayoff 0 r0 (PMF.pure G0.toEnv.zero) x0
    erw [dev0, dev0]
    rw [hz, x0_val]
    have := X_nonneg b'
    linarith
  · refine (supp_sub (isClosed_singleton (x := x1)) (dirX_ae x1)).trans ?_
    intro x hx t
    rw [Set.mem_singleton_iff.1 hx]
    change G0.devPayoff 1 r0 (PMF.pure G0.toEnv.zero) t ≤ G0.devPayoff 1 r0 (PMF.pure G0.toEnv.zero) x1
    erw [dev1, dev1]
    rw [hz, x1_val]
    have := X_le_one t
    linarith

end

end ReputationExit.PX

-- ===== part PX4 =====


namespace ReputationExit.PX

open MeasureTheory Filter Topology Set ReputationExit.L3 ReputationExit.TopAux

noncomputable section

lemma half_pow (n : ℕ) : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [one_div_pow]

lemma arg_eq (k q i : ℕ) :
    Real.pi * (1 + (q : ℝ) / 2 ^ k) / (2 * (1 / 2 : ℝ) ^ (k + 1 + i)) =
      ((2 ^ (k + i) + q * 2 ^ i : ℕ) : ℝ) * Real.pi := by
  rw [half_pow]
  push_cast
  field_simp
  ring

lemma sin_dyadic (k q i : ℕ) :
    Real.sin (Real.pi * (1 + (q : ℝ) / 2 ^ k) / (2 * (1 / 2 : ℝ) ^ (k + 1 + i))) ^ 2 = 0 := by
  rw [arg_eq, Real.sin_nat_mul_pi]; ring

lemma arg_eq' (k q i : ℕ) :
    Real.pi * (1 + (q : ℝ) / 2 ^ k + (1 / 2 : ℝ) ^ (k + 1 + i)) / (2 * (1 / 2 : ℝ) ^ (k + 1 + i)) =
      ((2 ^ (k + i) + q * 2 ^ i : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
  rw [half_pow]
  push_cast
  field_simp
  ring

lemma sin_dyadic' (k q i : ℕ) :
    Real.sin (Real.pi * (1 + (q : ℝ) / 2 ^ k + (1 / 2 : ℝ) ^ (k + 1 + i)) /
      (2 * (1 / 2 : ℝ) ^ (k + 1 + i))) ^ 2 = 1 := by
  rw [arg_eq', Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm,
    pow_mul]; simp

lemma approx_mem (k q i : ℕ) : 1 + (q : ℝ) / 2 ^ k + (1 / 2 : ℝ) ^ (k + 1 + i) ∈ D := by
  refine ⟨⟨k + 1 + i, q * 2 ^ (i + 1) + 1⟩, ?_⟩
  simp only
  rw [half_pow]
  push_cast
  field_simp
  ring

/-- Low equilibrium threshold at a dyadic point. -/
lemma low_cond (k q : ℕ) (t : X) :
    -(t : ℝ) + Real.sqrt ((1 / 2 : ℝ) ^ k) * psi t (1 + (q : ℝ) / 2 ^ k) ≤ 0 := by
  rcases X_cases t with ht | ⟨j, ht⟩
  · rw [ht, psi_zero]; simp
  · rw [ht]
    unfold psi
    have hs : 0 < Real.sqrt ((1 / 2 : ℝ) ^ j) := Real.sqrt_pos.2 (by positivity)
    have hsq : Real.sqrt ((1 / 2 : ℝ) ^ j) * Real.sqrt ((1 / 2 : ℝ) ^ j) = (1 / 2 : ℝ) ^ j :=
      Real.mul_self_sqrt (by positivity)
    rcases le_or_gt j k with hjk | hjk
    · have hm : Real.sqrt ((1 / 2 : ℝ) ^ k) ≤ Real.sqrt ((1 / 2 : ℝ) ^ j) :=
        Real.sqrt_le_sqrt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk)
      have h1 := Real.sin_sq_le_one (Real.pi * (1 + (q : ℝ) / 2 ^ k) / (2 * (1 / 2 : ℝ) ^ j))
      have h0 := sq_nonneg (Real.sin (Real.pi * (1 + (q : ℝ) / 2 ^ k) / (2 * (1 / 2 : ℝ) ^ j)))
      have hk0 := Real.sqrt_nonneg ((1 / 2 : ℝ) ^ k)
      nlinarith [mul_le_mul hm h1 h0 hs.le, mul_nonneg hk0 h0]
    · obtain ⟨i, rfl⟩ : ∃ i, j = k + 1 + i := ⟨j - (k + 1), by omega⟩
      rw [sin_dyadic]
      simp

/-- Upper bound on the mean at an approximating point. -/
lemma approx_bound (k q i : ℕ) {m : ℝ}
    (h : -((xp (k + 1 + i) : X) : ℝ) + m * psi (xp (k + 1 + i))
      (1 + (q : ℝ) / 2 ^ k + (1 / 2 : ℝ) ^ (k + 1 + i)) ≤ 0) :
    m ≤ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1 + i)) := by
  change -((1 / 2 : ℝ) ^ (k + 1 + i)) + m * (Real.sqrt ((1 / 2 : ℝ) ^ (k + 1 + i)) *
    Real.sin (Real.pi * (1 + (q : ℝ) / 2 ^ k + (1 / 2 : ℝ) ^ (k + 1 + i)) /
      (2 * (1 / 2 : ℝ) ^ (k + 1 + i))) ^ 2) ≤ 0 at h
  rw [sin_dyadic'] at h
  have hs : 0 < Real.sqrt ((1 / 2 : ℝ) ^ (k + 1 + i)) := Real.sqrt_pos.2 (by positivity)
  have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1 + i) by positivity)
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_right hc hs]

/-- The repeated value along the pooling segment. -/
def Val (F0 F1 m : ℝ) : ℝ := F0 * (1 - m) / (1 - (F0 + (F1 - F0) * m))

lemma den_pos {F0 F1 m : ℝ} (h0 : F0 < 1) (h1 : F1 < 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    0 < 1 - (F0 + (F1 - F0) * m) := by
  have e : 1 - (F0 + (F1 - F0) * m) = (1 - F0) * (1 - m) + (1 - F1) * m := by ring
  rw [e]
  rcases le_or_gt m (1 / 2) with hm | hm
  · nlinarith [mul_nonneg (sub_nonneg.2 h1.le) hm0]
  · nlinarith [mul_nonneg (sub_nonneg.2 h0.le) (sub_nonneg.2 hm1)]

lemma Val_anti {F0 F1 m m' : ℝ} (hF0 : 0 < F0) (h0 : F0 < 1) (h1 : F1 < 1) (hm0 : 0 ≤ m)
    (hmm : m ≤ m') (hm1 : m' ≤ 1) : Val F0 F1 m' ≤ Val F0 F1 m := by
  unfold Val
  rw [div_le_div_iff₀ (den_pos h0 h1 (hm0.trans hmm) hm1) (den_pos h0 h1 hm0 (hmm.trans hm1))]
  have key : F0 * (1 - m) * (1 - (F0 + (F1 - F0) * m')) -
      F0 * (1 - m') * (1 - (F0 + (F1 - F0) * m)) = F0 * (1 - F1) * (m' - m) := by ring
  nlinarith [mul_nonneg (mul_nonneg hF0.le (sub_nonneg.2 h1.le)) (sub_nonneg.2 hmm)]

lemma Val_strict {F0 F1 m : ℝ} (hF0 : 0 < F0) (h0 : F0 < 1) (h1 : F1 < 1) (hm0 : 0 < m)
    (hm1 : m ≤ 1) : Val F0 F1 m < Val F0 F1 0 := by
  unfold Val
  rw [div_lt_div_iff₀ (den_pos h0 h1 hm0.le hm1) (den_pos h0 h1 le_rfl zero_le_one)]
  have key : F0 * (1 - 0) * (1 - (F0 + (F1 - F0) * m)) -
      F0 * (1 - m) * (1 - (F0 + (F1 - F0) * 0)) = F0 * (1 - F1) * (m - 0) := by ring
  nlinarith [mul_pos (mul_pos hF0 (sub_pos.2 h1)) hm0]

end

end ReputationExit.PX

-- ===== part PX5 =====


namespace ReputationExit.PX

open MeasureTheory Filter Topology Set ReputationExit.L3 ReputationExit.TopAux

noncomputable section

def Gf (f' : (∀ i, AA i) → ℝ → ℝ) : StageGame 2 AA Unit := { G0 with f := f' }

instance : Nonempty (∀ i, AA i) := ⟨p00⟩

lemma vv_p00 {c : ℝ} (hc : c ∈ D) : vv p00 c = 1 := by
  simp [vv, wt_D hc, p00, x0_val]

lemma vv_p10 {c : ℝ} (hc : c ∈ D) : vv p10 c = 0 := by
  simp [vv, wt_D hc, p10, x1_val]

lemma rv_D (f' : (∀ i, AA i) → ℝ → ℝ) {c : (Gf f').toEnv.C} (hc : (c : ℝ) ∈ D)
    {α : MixedProfile AA} (hα : α ∈ G0.nash (PMF.pure c)) :
    (Gf f').toEnv.repeatedValue 1 α c = Val (f' p00 c) (f' p10 c) (mean (α 0)) := by
  obtain ⟨h1, h0, -⟩ := nashD hc hα
  unfold Env.repeatedValue Val
  have hp : (Gf f').toEnv.pay α c = f' p00 c * (1 - mean (α 0)) := by
    change ∫ a, f' a c * vv a c ∂(profileMeasure α) = _
    rw [int_two α h1 h0, vv_p00 hc, vv_p10 hc]; ring
  have hs : (Gf f').toEnv.surv α c = f' p00 c + (f' p10 c - f' p00 c) * mean (α 0) := by
    change ∫ a, f' a c ∂(profileMeasure α) = _
    rw [int_two α h1 h0]
  rw [hp, hs, one_mul]

theorem no_design (hUV : G0.StandingUV) (ξ : ℝ) (f' : (∀ i, AA i) → ℝ → ℝ)
    (cstar : (Gf f').toEnv.C) (hF : (Gf f').StandingF ξ)
    (hS : (Gf f').toEnv.IsLowerStackelbergAction 1 cstar)
    (hIC : (Gf f').toEnv.StrictIC 1 cstar) : False := by
  have hSt : (Gf f').Standing := ⟨hUV, fun _ _ _ => by simp [Gf, G0], ξ, hF⟩
  obtain ⟨ξ', Bv, hsa⟩ := sa_of (Gf f') hSt
  have hfb := hF.2.2
  have hξ := hF.1
  rcases cstar.2 with h0 | hD
  · -- `c* = 0`
    have hz : cstar = (Gf f').toEnv.zero := Subtype.ext h0
    subst hz
    have hr0 : r0 ∈ (Gf f').toEnv.resp ((Gf f').toEnv.binary 0 (Gf f').toEnv.zero) := by
      unfold Env.binary
      rw [binary_zero_zero]
      exact r0_nash
    have hr0' : r0 ∈ (Gf f').toEnv.resp (PMF.pure (Gf f').toEnv.zero) := r0_nash
    have hb := hIC 0 ⟨le_rfl, zero_le_one⟩ r0 hr0
    rw [Vstar_eq hsa hS] at hb
    have hlo : (Gf f').toEnv.lowerResp 1 (Gf f').toEnv.zero ≤
        (Gf f').toEnv.repeatedValue 1 r0 (Gf f').toEnv.zero :=
      csInf_le (rv_bdd_below hsa _ _) ⟨r0, hr0', rfl⟩
    have hup : (Gf f').toEnv.repeatedValue 1 r0 (Gf f').toEnv.zero ≤
        (Gf f').toEnv.upperStatic 1 :=
      le_csSup (rv_bdd_above hsa _ _) ⟨r0, hr0', rfl⟩
    have hsv := surv_pos hsa r0 (Gf f').toEnv.zero
    nlinarith
  · obtain ⟨⟨k, q⟩, hkq⟩ := hD
    simp only at hkq
    have hDc : (cstar : ℝ) ∈ D := ⟨⟨k, q⟩, hkq⟩
    set mk := Real.sqrt ((1 / 2 : ℝ) ^ k) with hmk
    have hmk0 : 0 < mk := Real.sqrt_pos.2 (by positivity)
    have hmk1 : mk ≤ 1 := by
      rw [hmk, Real.sqrt_le_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hF0 : ∀ c : (Gf f').toEnv.C, 0 < f' p00 c ∧ f' p00 c < 1 := fun c => by
      have h := hfb p00 c c.2
      change 0 < f' p00 c ∧ f' p00 c ≤ 1 - ξ at h
      exact ⟨h.1, by linarith [h.2]⟩
    have hF1 : ∀ c : (Gf f').toEnv.C, f' p10 c < 1 := fun c => by
      have h := hfb p10 c c.2
      change 0 < f' p10 c ∧ f' p10 c ≤ 1 - ξ at h
      linarith [h.2]
    -- upper bound at `c*`
    have hn : prof mk ∈ G0.nash (PMF.pure cstar) :=
      prof_nash hDc hmk0.le hmk1 (fun t => by rw [← hkq]; exact low_cond k q t)
    have hup : (Gf f').toEnv.lowerResp 1 cstar ≤ Val (f' p00 cstar) (f' p10 cstar) mk := by
      refine (csInf_le (rv_bdd_below hsa cstar _) ⟨prof mk, hn, rfl⟩).trans (le_of_eq ?_)
      show (Gf f').toEnv.repeatedValue 1 (prof mk) cstar = _
      rw [rv_D f' hDc hn]
      rw [show mean ((prof mk) 0) = mk from mean_mixX hmk0.le hmk1]
    -- approximating points
    let d : ℕ → (Gf f').toEnv.C := fun i =>
      ⟨1 + (q : ℝ) / 2 ^ k + (1 / 2 : ℝ) ^ (k + 1 + i), mem_insert_of_mem _ (approx_mem k q i)⟩
    let s : ℕ → ℝ := fun i => Real.sqrt ((1 / 2 : ℝ) ^ (k + 1 + i))
    have hlo : ∀ i, Val (f' p00 (d i)) (f' p10 (d i)) (s i) ≤ (Gf f').toEnv.lowerResp 1 (d i) := by
      intro i
      have hDi : ((d i : (Gf f').toEnv.C) : ℝ) ∈ D := approx_mem k q i
      have hs1 : s i ≤ 1 := by
        rw [Real.sqrt_le_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
      have hn0 : prof 0 ∈ G0.nash (PMF.pure (d i)) :=
        prof_nash hDi le_rfl zero_le_one (fun t => by simp [X_nonneg t])
      unfold Env.lowerResp
      refine le_csInf ⟨(Gf f').toEnv.repeatedValue 1 (prof 0) (d i), prof 0, hn0, rfl⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      show _ ≤ (Gf f').toEnv.repeatedValue 1 α (d i)
      rw [rv_D f' hDi hα]
      have hb := approx_bound k q i ((nashD hDi hα).2.2 (xp (k + 1 + i)))
      exact Val_anti (hF0 _).1 (hF0 _).2 (hF1 _) (mean_nonneg _) hb hs1
    -- limits
    have hpow : Tendsto (fun i : ℕ => (1 / 2 : ℝ) ^ (k + 1 + i)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul ((1 / 2 : ℝ) ^ (k + 1))
      rw [mul_zero] at this
      refine this.congr fun i => ?_
      rw [← pow_add]
    have hd : Tendsto (fun i => ((d i : (Gf f').toEnv.C) : ℝ)) atTop (𝓝 (cstar : ℝ)) := by
      have := hpow.const_add (cstar : ℝ)
      rw [add_zero] at this
      refine this.congr fun i => ?_
      show (cstar : ℝ) + _ = 1 + (q : ℝ) / 2 ^ k + _
      rw [← hkq]
    have hdC : Tendsto d atTop (𝓝 cstar) := tendsto_subtype_rng.2 hd
    have hfc := hF.2.1
    have hc0 : Tendsto (fun i => f' p00 (d i)) atTop (𝓝 (f' p00 cstar)) :=
      (hfc.tendsto (p00, cstar)).comp (tendsto_const_nhds.prodMk_nhds hdC)
    have hc1 : Tendsto (fun i => f' p10 (d i)) atTop (𝓝 (f' p10 cstar)) :=
      (hfc.tendsto (p10, cstar)).comp (tendsto_const_nhds.prodMk_nhds hdC)
    have hs : Tendsto s atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hpow
      rw [Real.sqrt_zero] at this
      exact this
    have hV : Tendsto (fun i => Val (f' p00 (d i)) (f' p10 (d i)) (s i)) atTop
        (𝓝 (Val (f' p00 cstar) (f' p10 cstar) 0)) := by
      unfold Val
      apply Tendsto.div (hc0.mul (tendsto_const_nhds.sub hs))
        (tendsto_const_nhds.sub (hc0.add ((hc1.sub hc0).mul hs)))
      have := den_pos (hF0 cstar).2 (hF1 cstar) le_rfl zero_le_one (F0 := f' p00 cstar)
      exact this.ne'
    have hstr := Val_strict (hF0 cstar).1 (hF0 cstar).2 (hF1 cstar) hmk0 hmk1
    obtain ⟨i, hi⟩ := (hV.eventually (lt_mem_nhds hstr)).exists
    have := hS (d i)
    linarith [hlo i]

end

end ReputationExit.PX

-- ===== part PX6 =====


namespace ReputationExit.PX

open MeasureTheory Filter Topology Set ReputationExit.L3 ReputationExit.TopAux

noncomputable section

lemma u_cont (i : Fin 2) : Continuous fun x : (∀ j, AA j) × G0.C => G0.u i x.1 x.2 := by
  have hm : Continuous fun x : (∀ j, AA j) × G0.C => (x.1, (x.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  fin_cases i
  · exact u0_cont.comp hm
  · exact u1_cont.comp hm

lemma u_bdd (i : Fin 2) (a : ∀ j, AA j) (c : ℝ) : |G0.u i a c| ≤ 4 := by
  have hw0 := wt_nonneg c
  have hw1 := wt_le_one c
  have h00 := X_nonneg (a 0)
  have h01 := X_le_one (a 0)
  have h10 := X_nonneg (a 1)
  have h11 := X_le_one (a 1)
  have hp0 := psi_nonneg ((a 1 : X) : ℝ) c
  have hp1 : psi ((a 1 : X) : ℝ) c ≤ 1 :=
    (psi_le_sqrt _ _).trans (Real.sqrt_le_one.2 h11)
  rw [abs_le]
  fin_cases i
  · change -4 ≤ u0 a c ∧ u0 a c ≤ 4
    unfold u0
    have e1 := mul_nonneg (sub_nonneg.2 hw1) h00
    have e2 := mul_nonneg h00 (sub_nonneg.2 h01)
    have e3 := mul_nonneg h10 h00
    have e4 : ((a 0 : X) : ℝ) * (1 - ((a 0 : X) : ℝ)) ≤ 1 := by nlinarith
    have e5 : ((a 1 : X) : ℝ) * ((a 0 : X) : ℝ) ≤ 1 := by nlinarith
    constructor <;> nlinarith [mul_nonneg hw0 e2, mul_nonneg hw0 e3, mul_le_mul_of_nonneg_left e4 hw0,
      mul_le_mul_of_nonneg_left e5 hw0, mul_le_mul_of_nonneg_left h01 (sub_nonneg.2 hw1)]
  · change -4 ≤ u1 a c ∧ u1 a c ≤ 4
    unfold u1
    have e1 := mul_nonneg h00 hp0
    have e2 : ((a 0 : X) : ℝ) * psi ((a 1 : X) : ℝ) c ≤ 1 := by nlinarith
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hw1) h10, mul_nonneg hw0 h10,
      mul_nonneg hw0 e1, mul_le_mul_of_nonneg_left e2 hw0, mul_le_mul_of_nonneg_left h11 hw0,
      mul_le_mul_of_nonneg_left h11 (sub_nonneg.2 hw1)]

lemma vv_bounds (a : ∀ j, AA j) (c : ℝ) : 0 ≤ vv a c ∧ vv a c ≤ 2 := by
  have hw0 := wt_nonneg c
  have hw1 := wt_le_one c
  have h00 := X_nonneg (a 0)
  have h01 := X_le_one (a 0)
  unfold vv
  constructor <;> nlinarith [mul_nonneg hw0 (sub_nonneg.2 h01), mul_le_mul_of_nonneg_left h00 hw0]

lemma G0_UV : G0.StandingUV := by
  refine ⟨CC_countable, u_cont, ⟨4, fun i a c _ => u_bdd i a c⟩, ?_, ⟨2, fun a c _ => ?_⟩,
    fun a c _ => (vv_bounds a c).1, fun _ _ _ _ => zero_le_one, fun _ _ _ => measurable_const⟩
  · exact vv_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · change |vv a c| ≤ 2
    rw [abs_le]; have := vv_bounds a c; constructor <;> linarith [this.1, this.2]

lemma G0_ρ : ∀ a, ∀ c ∈ G0.C, ∑ y, G0.ρ a c y = 1 := fun _ _ _ => by simp [G0]

lemma G0_dom : ∀ a, {c ∈ G0.C | ∀ d ∈ G0.C, G0.v a d ≤ G0.v a c} = {0} := by
  intro a
  have hv0 : G0.v a 0 = 2 := by simp [G0, vv, wt_zero]
  have hvD : ∀ d ∈ D, G0.v a d ≤ 1 := fun d hd => by
    change vv a d ≤ 1
    simp only [vv, wt_D hd]; linarith [X_nonneg (a 0)]
  ext c
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc, hmax⟩
    rcases hc with h | h
    · exact h
    · have := hmax 0 G0.zero_mem
      linarith [hvD c h]
  · rintro rfl
    refine ⟨G0.zero_mem, fun d hd => ?_⟩
    rw [hv0]
    rcases hd with h | h
    · rw [h, hv0]
    · linarith [hvD d h]

def chat : G0.toEnv.C :=
  ⟨1 + ((0 : ℕ) : ℝ) / 2 ^ 0 + (1 / 2 : ℝ) ^ (0 + 1 + 0), mem_insert_of_mem _ (approx_mem 0 0 0)⟩

lemma chat_D : ((chat : G0.toEnv.C) : ℝ) ∈ D := approx_mem 0 0 0

lemma G0_sep : closure (⋃ α ∈ G0.toEnv.resp (PMF.pure G0.toEnv.zero), (profileMeasure α).support) ∩
    closure (⋃ α ∈ G0.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅ := by
  have c1 : IsClosed {a : ∀ i, AA i | a 1 = x1} := isClosed_eq (continuous_apply 1) continuous_const
  have c0 : IsClosed {a : ∀ i, AA i | a 1 = x0} := isClosed_eq (continuous_apply 1) continuous_const
  have s1 : closure (⋃ α ∈ G0.toEnv.resp (PMF.pure G0.toEnv.zero), (profileMeasure α).support) ⊆
      {a | a 1 = x1} := by
    refine closure_minimal (iUnion₂_subset fun α hα => ?_) c1
    exact Measure.support_subset_of_isClosed c1 (ae_eval α 1 (nash0 hα))
  have s0 : closure (⋃ α ∈ G0.toEnv.resp (PMF.pure chat), (profileMeasure α).support) ⊆
      {a | a 1 = x0} := by
    refine closure_minimal (iUnion₂_subset fun α hα => ?_) c0
    exact Measure.support_subset_of_isClosed c0 (ae_eval α 1 (nashD chat_D hα).1)
  apply Set.eq_empty_of_forall_notMem
  intro a ha
  have h1 : a 1 = x1 := s1 ha.1
  have h0 : a 1 = x0 := s0 ha.2
  have : (x1 : ℝ) = x0 := by rw [← h1, ← h0]
  rw [x0_val, x1_val] at this
  exact one_ne_zero this

lemma G0_pos : 0 < sInf ((fun α => StageGame.expect α (fun a => G0.v a chat)) ''
      G0.toEnv.resp (PMF.pure chat)) := by
  have hb : Real.sqrt ((1 / 2 : ℝ) ^ (0 + 1 + 0)) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hn0 : prof 0 ∈ G0.nash (PMF.pure chat) :=
    prof_nash chat_D le_rfl zero_le_one (fun t => by simp [X_nonneg t])
  refine lt_of_lt_of_le (sub_pos.2 hb) (le_csInf ⟨_, prof 0, hn0, rfl⟩ ?_)
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨h1, h0, ht⟩ := nashD chat_D hα
  have hm := approx_bound 0 0 0 (ht (xp (0 + 1 + 0)))
  show _ ≤ ∫ a, vv a chat ∂(profileMeasure α)
  rw [int_two α h1 h0, vv_p00 chat_D, vv_p10 chat_D]
  linarith

end

end ReputationExit.PX

open Filter Set Topology ReputationExit ReputationExit.PX

theorem solution : ¬ (∀ {n : ℕ} {A : Fin n → Type} {Y : Type} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat))),

    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        -- (1) \bar U ≥ V_* ≥ M
        (∀ p ∈ Set.Ioo (0 : ℝ) 1, (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
          G'.toEnv.lowerStackelberg 1 ≤ G'.toEnv.upperSeq cstar 1 p) ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        -- (2) limsup_{μ₀(ω_R) → 1} \underline U ≤ ε
        ∀ ε' > ε, ∀ᶠ p in 𝓝[<] (1 : ℝ),
          (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧ G'.toEnv.lowerSeq cstar 1 p < ε') := by
  intro h
  obtain ⟨ξ, -, f', cstar, hF, -, hS, hIC, -⟩ := h G0 G0_UV G0_ρ G0_dom chat G0_sep G0_pos 1 1 one_pos one_pos
  exact no_design G0_UV ξ f' cstar hF hS hIC

