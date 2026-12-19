-- Prove2me | solution 1 for ReputationExit.chain_store_deterrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:37:50.313549+00:00
-- url     : https://prove2.me/submissions/a9969b21-747b-4419-a319-899c7d4a912a

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Theorems.hex_bb.hex_be.Thm_ReputationExit_theorem_1_forward

set_option autoImplicit false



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

end ReputationExit.ValueAux

namespace ReputationExit.CSAux

open MeasureTheory Filter Topology ChainStore

noncomputable section

abbrev EA := EntrantAction
abbrev A : Fin 1 → Type := fun _ => EA

instance : MeasurableSingletonClass EA := ⟨fun _ => trivial⟩

lemma univ_EA : (Finset.univ : Finset EA) = {.in_, .out} := rfl

lemma compl_in : ({.in_}ᶜ : Set EA) = {.out} := by
  ext x; cases x <;> simp

instance probPM (r : MixedProfile A) : IsProbabilityMeasure (profileMeasure r) := by
  unfold profileMeasure; infer_instance

/-- Probability of entry. -/
def xIn (r : MixedProfile A) : ℝ := ((r 0 : Measure EA) {.in_}).toReal

lemma xIn_nonneg (r : MixedProfile A) : 0 ≤ xIn r := ENNReal.toReal_nonneg
lemma xIn_le_one (r : MixedProfile A) : xIn r ≤ 1 := by
  unfold xIn; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma out_toReal (r : MixedProfile A) : ((r 0 : Measure EA) {.out}).toReal = 1 - xIn r := by
  unfold xIn
  rw [← compl_in, prob_compl_eq_one_sub (measurableSet_singleton _),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

lemma pm_singleton (r : MixedProfile A) (x : ∀ i, A i) :
    (profileMeasure r) {x} = (r 0 : Measure EA) {x 0} := by
  unfold profileMeasure
  rw [← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_one]

lemma expect_eq (r : MixedProfile A) (g : (∀ i, A i) → ℝ) :
    StageGame.expect r g = xIn r * g (fun _ => .in_) + (1 - xIn r) * g (fun _ => .out) := by
  unfold StageGame.expect
  rw [integral_fintype _]
  swap; · exact Integrable.of_finite
  rw [← (Equiv.funUnique (Fin 1) EA).symm.sum_comp]
  rw [univ_EA, Finset.sum_pair (by decide)]
  simp only [Measure.real, Equiv.funUnique_symm_apply, smul_eq_mul]
  rw [pm_singleton, pm_singleton]
  simp only [uniqueElim_const]
  rw [out_toReal]; rfl

variable {δ ε η : ℝ}

abbrev G (δ ε η : ℝ) := game δ ε η
abbrev E (δ ε η : ℝ) := (game δ ε η).toEnv

def acc (δ ε η : ℝ) : (E δ ε η).C := (E δ ε η).zero

lemma mem_C (c : ℝ) : c ∈ (G δ ε η).C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _; simp

lemma C_cases (c : (E δ ε η).C) : c = acc δ ε η ∨ c = fight δ ε η := by
  obtain ⟨x, hx⟩ := c
  rcases (mem_C (δ := δ) (ε := ε) (η := η) x).1 hx with rfl | rfl
  · left; rfl
  · right; rfl

lemma acc_ne_fight : acc δ ε η ≠ fight δ ε η := by
  intro h; have := congrArg Subtype.val h; simp [acc, fight, Env.zero] at this

lemma inc_fight : incumbentOf ((fight δ ε η : (E δ ε η).C) : ℝ) = .fight := by
  simp [fight, incumbentOf]
lemma inc_acc : incumbentOf ((acc δ ε η : (E δ ε η).C) : ℝ) = .accommodate := by
  simp [acc, Env.zero, incumbentOf]

/-- Survival rate after no entry. -/
def sOut (η : ℝ) (c : IncumbentAction) : ℝ := survival ε η .out c

lemma surv_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).surv r c = xIn r * ε + (1 - xIn r) * survival ε η .out (incumbentOf c) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c) = _
  rw [expect_eq]; rfl

lemma survSig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) :
    (E δ ε η).survSig r c y = (E δ ε η).surv r c := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).ρ a c y) =
    StageGame.expect r (fun a => (G δ ε η).f a c)
  simp [G, game]

lemma sig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) : (E δ ε η).sig r c y = 1 := by
  show StageGame.expect r (fun a => (G δ ε η).ρ a c y) = _
  rw [expect_eq]; simp [G, game]

lemma pay_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).pay r c = xIn r * (ε * incumbentPayoff δ .in_ (incumbentOf c)) +
      (1 - xIn r) * (survival ε η .out (incumbentOf c) * incumbentPayoff δ .out (incumbentOf c)) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).v a c) = _
  rw [expect_eq]; rfl

lemma pay_fight (r : MixedProfile A) :
    (E δ ε η).pay r (fight δ ε η) = (1 - xIn r) * ((1 - η) * (2 - δ)) := by
  rw [pay_eq, inc_fight]; simp [incumbentPayoff, survival]

lemma pay_acc (r : MixedProfile A) :
    (E δ ε η).pay r (acc δ ε η) = xIn r * (2 * ε) + (1 - xIn r) * (2 * (1 - η / 2)) := by
  rw [pay_eq, inc_acc]; simp [incumbentPayoff, survival]; ring

lemma surv_fight (r : MixedProfile A) :
    (E δ ε η).surv r (fight δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η) := by
  rw [surv_eq, inc_fight]; rfl

lemma surv_acc (r : MixedProfile A) :
    (E δ ε η).surv r (acc δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η / 2) := by
  rw [surv_eq, inc_acc]; rfl

/-! ## The entrant's best replies -/

lemma tsum_C (g : (E δ ε η).C → ℝ) :
    ∑' c, g c = g (acc δ ε η) + g (fight δ ε η) := by
  rw [tsum_eq_sum (s := {acc δ ε η, fight δ ε η})]
  · rw [Finset.sum_pair acc_ne_fight]
  · intro c hc
    rcases C_cases c with rfl | rfl <;> simp at hc

/-- Probability the unconditional long-run action is Fight. -/
def gF (γ : PMF (E δ ε η).C) : ℝ := (γ (fight δ ε η)).toReal

lemma gacc (γ : PMF (E δ ε η).C) : (γ (acc δ ε η)).toReal = 1 - gF γ := by
  have h1 : ∑' c, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  rw [tsum_C] at h1
  unfold gF; linarith

lemma dev_eq (α : MixedProfile A) (γ : PMF (E δ ε η).C) (b : EA) :
    (G δ ε η).devPayoff 0 α γ b = (match b with | .in_ => 1 - 2 * gF γ | .out => 0) := by
  unfold StageGame.devPayoff
  show ∑' c : (E δ ε η).C, (γ c).toReal *
    ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α) = _
  rw [tsum_C]
  have hconst : ∀ c : (E δ ε η).C, ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α)
      = entrantPayoff b (incumbentOf c) := by
    intro c; simp [G, game]
  rw [hconst, hconst, gacc, inc_acc, inc_fight]
  unfold gF
  cases b <;> simp [entrantPayoff] <;> ring

lemma mem_support_iff (μ : Measure EA) (b : EA) : b ∈ μ.support ↔ 0 < μ {b} := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h; exact h {b} ((isOpen_discrete _).mem_nhds rfl)
  · intro h U hU
    exact lt_of_lt_of_le h (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))

lemma in_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.in_} ↔ 0 < xIn α := by
  unfold xIn
  constructor
  · intro h; exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  · intro h; exact (ENNReal.toReal_pos_iff.1 h).1

lemma out_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.out} ↔ xIn α < 1 := by
  have := out_toReal α
  constructor
  · intro h
    have : 0 < ((α 0 : Measure EA) {.out}).toReal := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
    linarith
  · intro h
    have h2 : 0 < ((α 0 : Measure EA) {.out}).toReal := by linarith
    exact (ENNReal.toReal_pos_iff.1 h2).1

lemma mem_nash (α : MixedProfile A) (γ : PMF (E δ ε η).C) :
    α ∈ (E δ ε η).resp γ ↔ (gF γ < 1 / 2 → xIn α = 1) ∧ (1 / 2 < gF γ → xIn α = 0) := by
  have hx0 := xIn_nonneg α
  have hx1 := xIn_le_one α
  constructor
  · intro h
    have h0 := h 0
    constructor
    · intro hg
      by_contra hne
      have hlt : xIn α < 1 := lt_of_le_of_ne hx1 hne
      have hmem : EntrantAction.out ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((out_pos α).2 hlt)
      have := h0 hmem .in_
      rw [dev_eq, dev_eq] at this; simp at this; linarith
    · intro hg
      by_contra hne
      have hlt : 0 < xIn α := lt_of_le_of_ne hx0 (Ne.symm hne)
      have hmem : EntrantAction.in_ ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((in_pos α).2 hlt)
      have := h0 hmem .out
      rw [dev_eq, dev_eq] at this; simp at this; linarith
  · rintro ⟨h1, h2⟩ i b hb b'
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [mem_support_iff] at hb
    cases b
    · have hx : 0 < xIn α := (in_pos α).1 hb
      have : gF γ ≤ 1 / 2 := by
        by_contra hc; push_neg at hc; have := h2 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith
    · have hx : xIn α < 1 := (out_pos α).1 hb
      have : 1 / 2 ≤ gF γ := by
        by_contra hc; push_neg at hc; have := h1 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith

/-! ## Pure profiles and static computations -/

def prof (b : EA) : MixedProfile A := fun _ => ⟨Measure.dirac b, inferInstance⟩

lemma xIn_prof_in : xIn (prof .in_) = 1 := by simp [xIn, prof]
lemma xIn_prof_out : xIn (prof .out) = 0 := by simp [xIn, prof]

lemma gF_pure_fight : @gF δ ε η (PMF.pure (fight δ ε η)) = 1 := by
  unfold gF; simp

lemma gF_pure_acc : @gF δ ε η (PMF.pure (acc δ ε η)) = 0 := by
  unfold gF
  rw [PMF.pure_apply, if_neg]
  · simp
  · intro h; exact acc_ne_fight h.symm

lemma nash_fight_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (fight δ ε η)) ↔ xIn α = 0 := by
  rw [mem_nash, gF_pure_fight]; constructor
  · rintro ⟨-, h⟩; exact h (by norm_num)
  · intro h; exact ⟨fun h' => by norm_num at h', fun _ => h⟩

lemma nash_acc_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (acc δ ε η)) ↔ xIn α = 1 := by
  rw [mem_nash, gF_pure_acc]; constructor
  · rintro ⟨h, -⟩; exact h (by norm_num)
  · intro h; exact ⟨fun _ => h, fun h' => by norm_num at h'⟩

lemma sInf_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sInf (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csInf_singleton]

lemma sSup_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sSup (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csSup_singleton]

/-- `V̄₀ = 2ε/(1-ε)`. -/
def V0 (ε : ℝ) : ℝ := 2 * ε / (1 - ε)

lemma rv_fight (r : MixedProfile A) (hr : xIn r = 0) (hη : 0 < η) :
    (E δ ε η).repeatedValue 1 r (fight δ ε η) = K δ η := by
  unfold Env.repeatedValue
  rw [pay_fight, surv_fight, hr, K]
  have : (1 : ℝ) - 1 * ((0 : ℝ) * ε + (1 - 0) * (1 - η)) = η := by ring
  rw [this]; ring

lemma rv_acc (r : MixedProfile A) (hr : xIn r = 1) :
    (E δ ε η).repeatedValue 1 r (acc δ ε η) = V0 ε := by
  unfold Env.repeatedValue
  rw [pay_acc, surv_acc, hr, V0]; ring_nf

lemma lowerResp_fight (hη : 0 < η) : (E δ ε η).lowerResp 1 (fight δ ε η) = K δ η :=
  sInf_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma upperResp_fight (hη : 0 < η) : (E δ ε η).upperResp 1 (fight δ ε η) = K δ η :=
  sSup_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma lowerResp_acc : (E δ ε η).lowerResp 1 (acc δ ε η) = V0 ε :=
  sInf_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

lemma upperResp_acc : (E δ ε η).upperResp 1 (acc δ ε η) = V0 ε :=
  sSup_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

/-- Standing parameter facts. -/
structure Params (δ ε η : ℝ) : Prop where
  hδ0 : 0 < δ
  hδ1 : δ < 1
  hε : 0 < ε
  hη : 0 < η
  hη3 : 2 / 3 ≤ 1 - η
  hεs : ε < epsilonS δ η

lemma Params.K_pos (h : Params δ ε η) : 0 < K δ η := by
  unfold K; have := h.hη; have := h.hδ1; have := h.hη3
  apply div_pos _ h.hη; apply mul_pos <;> linarith

lemma Params.eps_lt_one (h : Params δ ε η) : ε < 1 := by
  have hK := h.K_pos
  have : epsilonS δ η < 1 := by
    unfold epsilonS; rw [div_lt_one (by linarith)]; linarith
  linarith [h.hεs]

lemma Params.V0_lt_K (h : Params δ ε η) : V0 ε < K δ η := by
  have hK := h.K_pos
  have h1 := h.eps_lt_one
  have h2 := h.hεs
  unfold epsilonS at h2
  rw [lt_div_iff₀ (by linarith)] at h2
  unfold V0; rw [div_lt_iff₀ (by linarith)]; linarith

lemma Params.V0_nonneg (h : Params δ ε η) : 0 ≤ V0 ε := by
  unfold V0; have := h.eps_lt_one; have := h.hε; apply div_nonneg <;> linarith

lemma Params.eps_lt_surv (h : Params δ ε η) : ε < 1 - η := by
  -- ε < ε_s = K/(K+2) ≤ 1 - η
  have hK := h.K_pos
  have h2 := h.hεs
  have : epsilonS δ η ≤ 1 - η := by
    unfold epsilonS
    rw [div_le_iff₀ (by linarith)]
    unfold K
    have hη := h.hη
    have : (1 - η) * (2 - δ) / η * η = (1 - η) * (2 - δ) := by field_simp
    nlinarith [h.hδ0, h.hη3]
  linarith

/-- Part (a): the lower Stackelberg action is Fight. -/
theorem stackelberg (h : Params δ ε η) :
    (E δ ε η).stackelbergActions 1 = {fight δ ε η} := by
  ext c
  simp only [Env.stackelbergActions, Env.IsLowerStackelbergAction, Set.mem_setOf_eq,
    Set.mem_singleton_iff]
  constructor
  · intro hc
    rcases C_cases c with rfl | rfl
    · exfalso
      have := hc (fight δ ε η)
      rw [lowerResp_fight h.hη, lowerResp_acc] at this
      linarith [h.V0_lt_K]
    · rfl
  · rintro rfl d
    rcases C_cases d with rfl | rfl
    · rw [lowerResp_fight h.hη, lowerResp_acc]; exact h.V0_lt_K.le
    · exact le_refl _

/-! ## Part (b): monotonicity -/

lemma xIn_inj : Function.Injective (xIn : MixedProfile A → ℝ) := by
  intro α β h
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have := h; unfold xIn at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 this
  · have h2 : ((α 0 : Measure EA) {.out}).toReal = ((β 0 : Measure EA) {.out}).toReal := by
      rw [out_toReal, out_toReal, h]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 h2

def profOrder : LinearOrder (MixedProfile A) := LinearOrder.lift' xIn xIn_inj

lemma clip_mono {a b : ℝ} (h : a ≤ b) : clip01 a ≤ clip01 b := by
  unfold clip01; exact max_le_max (le_refl _) (min_le_min (le_refl _) h)

lemma coin_true (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma coin_false (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma clip_nonneg (β : ℝ) : 0 ≤ clip01 β := le_max_left _ _
lemma clip_le_one (β : ℝ) : clip01 β ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma gF_binary_fight (β : ℝ) :
    gF ((E δ ε η).binary β (fight δ ε η)) = clip01 β := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  rw [if_neg hne, coin_true, add_zero, ENNReal.toReal_ofReal (clip_nonneg β)]

lemma gF_binary_acc (β : ℝ) :
    gF ((E δ ε η).binary β (acc δ ε η)) = 0 := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  have hne' : (fight δ ε η) ≠ acc δ ε η := fun h => acc_ne_fight h.symm
  rw [if_neg hne', if_neg hne]; simp

lemma gF_binary_mono (c : (E δ ε η).C) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    gF ((E δ ε η).binary β₁ c) ≤ gF ((E δ ε η).binary β₂ c) := by
  rcases C_cases c with rfl | rfl
  · rw [gF_binary_acc, gF_binary_acc]
  · rw [gF_binary_fight, gF_binary_fight]; exact clip_mono h

theorem monotone (h : Params δ ε η) : (G δ ε η).Monotone := by
  refine ⟨profOrder.toLattice, ?_⟩
  let _ := profOrder
  intro c
  have hle : ∀ α β : MixedProfile A, α ≤ β ↔ xIn α ≤ xIn β := fun _ _ => Iff.rfl
  have hlt : ∀ α β : MixedProfile A, α < β ↔ xIn α < xIn β := fun _ _ => Iff.rfl
  have heps := h.eps_lt_surv
  refine ⟨?_, ?_, ?_⟩
  · intro α β hab
    rw [hlt] at hab
    show (E δ ε η).surv β c < (E δ ε η).surv α c
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · have : ε < 1 - η / 2 := by linarith [h.hη]
      rw [surv_acc, surv_acc]; nlinarith
    · rw [surv_fight, surv_fight]; nlinarith
  · intro α β hab
    rw [hle] at hab
    show StageGame.expect β _ ≤ StageGame.expect α _
    rw [expect_eq, expect_eq]
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · simp [G, game, inc_acc, incumbentPayoff]; linarith
    · simp [G, game, inc_fight, incumbentPayoff]
      nlinarith [h.hδ1]
  · intro β₁ _ β₂ _ hβ s hs t ht
    have hg := gF_binary_mono (δ := δ) (ε := ε) (η := η) c hβ
    rcases le_total s t with hst | hts
    · rw [inf_eq_left.2 hst, sup_eq_right.2 hst]; exact ⟨hs, ht⟩
    · rcases eq_or_lt_of_le hts with heq | hlt'
      · rw [heq, inf_idem, sup_idem]; exact ⟨hs, heq ▸ ht⟩
      · rw [inf_eq_right.2 hts, sup_eq_left.2 hts]
        rw [hlt] at hlt'
        have hs' := (mem_nash (δ := δ) (ε := ε) (η := η) s _).1 hs
        have ht' := (mem_nash (δ := δ) (ε := ε) (η := η) t _).1 ht
        have g2 : gF ((E δ ε η).binary β₂ c) ≤ 1 / 2 := by
          by_contra hc; push Not at hc; have := hs'.2 hc; linarith [xIn_nonneg t]
        have g1 : 1 / 2 ≤ gF ((E δ ε η).binary β₁ c) := by
          by_contra hc; push Not at hc; have := ht'.1 hc; linarith [xIn_le_one s]
        constructor
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith

end

end ReputationExit.CSAux



namespace ReputationExit.CSDAux

open MeasureTheory Filter Topology Set ChainStore ReputationExit.CSAux

noncomputable section

instance : CompactSpace EA := Finite.compactSpace
instance : BorelSpace EA := ⟨by rw [borel_eq_top_of_discrete]; rfl⟩
instance : Nonempty EA := ⟨.in_⟩

variable {δ ε η : ℝ}

instance finC : Finite (G δ ε η).C := by
  show Finite ↥({0, 1} : Set ℝ); infer_instance

instance discC : DiscreteTopology (G δ ε η).C := by
  show DiscreteTopology ↥({0, 1} : Set ℝ); infer_instance

lemma inc0 : incumbentOf 0 = .accommodate := by simp [incumbentOf]
lemma inc1 : incumbentOf 1 = .fight := by simp [incumbentOf]

lemma standing (h : Params δ ε η) : (G δ ε η).Standing := by
  have he1 := h.eps_lt_one
  have hη := h.hη
  have hδ0 := h.hδ0
  have hδ1 := h.hδ1
  refine ⟨⟨?_, fun i => continuous_of_discreteTopology, ⟨1, ?_⟩, continuous_of_discreteTopology,
    ⟨2, ?_⟩, ?_, ?_, fun _ _ _ => measurable_const⟩, ?_, ⟨min (1 - ε) (η / 2),
      lt_min (by linarith) (by linarith), continuous_of_discreteTopology, ?_⟩⟩
  · show ({0, 1} : Set ℝ).Countable
    exact (Set.countable_singleton _).insert _
  · intro i a c _
    show |entrantPayoff (a 0) (incumbentOf c)| ≤ 1
    generalize a 0 = b; generalize incumbentOf c = d
    cases b <;> cases d <;> norm_num [entrantPayoff]
  · intro a c _
    show |incumbentPayoff δ (a 0) (incumbentOf c)| ≤ 2
    generalize a 0 = b; generalize incumbentOf c = d
    cases b <;> cases d <;> simp [incumbentPayoff] <;> rw [abs_le] <;> constructor <;> linarith
  · intro a c _
    show 0 ≤ incumbentPayoff δ (a 0) (incumbentOf c)
    generalize a 0 = b; generalize incumbentOf c = d
    cases b <;> cases d <;> simp [incumbentPayoff] <;> linarith
  · intro a c _ y; show (0 : ℝ) ≤ 1; norm_num
  · intro a c _; show ∑ _y : Unit, (1 : ℝ) = 1; simp
  · intro a c _
    show 0 < survival ε η (a 0) (incumbentOf c) ∧
      survival ε η (a 0) (incumbentOf c) ≤ 1 - min (1 - ε) (η / 2)
    have m1 := min_le_left (1 - ε) (η / 2)
    have m2 := min_le_right (1 - ε) (η / 2)
    generalize a 0 = b; generalize incumbentOf c = d
    have h3 := h.hη3
    have hε := h.hε
    cases b <;> cases d <;> simp [survival] <;> constructor <;> linarith

lemma A1 (h : Params δ ε η) : (G δ ε η).Assumption1 := by
  intro a m hm
  have hC : ∀ c, c ∈ (G δ ε η).C ↔ c = 0 ∨ c = 1 := fun c => mem_C c
  have hη := h.hη
  have hδ0 := h.hδ0
  have hδ1 := h.hδ1
  have hε := h.hε
  have h3 := h.hη3
  have key1 : (G δ ε η).f a 1 * ((G δ ε η).v a 1 + m) <
      (G δ ε η).f a 0 * ((G δ ε η).v a 0 + m) := by
    show survival ε η (a 0) (incumbentOf 1) * (incumbentPayoff δ (a 0) (incumbentOf 1) + m) <
      survival ε η (a 0) (incumbentOf 0) * (incumbentPayoff δ (a 0) (incumbentOf 0) + m)
    rw [inc0, inc1]; generalize a 0 = b
    cases b <;> simp [survival, incumbentPayoff] <;> nlinarith
  have key2 : (G δ ε η).v a 1 < (G δ ε η).v a 0 := by
    show incumbentPayoff δ (a 0) (incumbentOf 1) < incumbentPayoff δ (a 0) (incumbentOf 0)
    rw [inc0, inc1]; generalize a 0 = b
    cases b <;> simp [incumbentPayoff] <;> linarith
  constructor
  · ext c
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hmax⟩
      rcases (hC c).1 hc with rfl | rfl
      · rfl
      · exfalso; have := hmax 0 ((hC 0).2 (Or.inl rfl)); linarith
    · rintro rfl
      refine ⟨(hC 0).2 (Or.inl rfl), fun d hd => ?_⟩
      rcases (hC d).1 hd with rfl | rfl
      · exact le_rfl
      · exact key1.le
  · ext c
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hmax⟩
      rcases (hC c).1 hc with rfl | rfl
      · rfl
      · exfalso; have := hmax 0 ((hC 0).2 (Or.inl rfl)); linarith
    · rintro rfl
      refine ⟨(hC 0).2 (Or.inl rfl), fun d hd => ?_⟩
      rcases (hC d).1 hd with rfl | rfl
      · exact le_rfl
      · exact key2.le

lemma lowerSt (h : Params δ ε η) : (E δ ε η).lowerStackelberg 1 = K δ η := by
  unfold Env.lowerStackelberg
  haveI : Nonempty (E δ ε η).C := ⟨acc δ ε η⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨c, rfl⟩
    rcases C_cases c with rfl | rfl
    · rw [lowerResp_acc]; exact h.V0_lt_K.le
    · rw [lowerResp_fight h.hη]
  · refine le_csSup ⟨K δ η, ?_⟩ ⟨fight δ ε η, lowerResp_fight h.hη⟩
    rintro _ ⟨c, rfl⟩
    rcases C_cases c with rfl | rfl
    · rw [lowerResp_acc]; exact h.V0_lt_K.le
    · rw [lowerResp_fight h.hη]

lemma strictIC (h : Params δ ε η) (hbar : ε < epsilonBar δ η) :
    (E δ ε η).StrictIC 1 (fight δ ε η) := by
  intro β _ r _
  have hup : (E δ ε η).upperStatic 1 = V0 ε := upperResp_acc
  rw [hup, lowerSt h]
  show (E δ ε η).pay r (acc δ ε η) + 1 * ((E δ ε η).surv r (acc δ ε η) * V0 ε) <
    (E δ ε η).pay r (fight δ ε η) + 1 * ((E δ ε η).surv r (fight δ ε η) * K δ η)
  rw [pay_acc, pay_fight, surv_acc, surv_fight]
  have hK := h.K_pos
  have he1 := h.eps_lt_one
  have hε := h.hε
  have hη := h.hη
  have hx0 := xIn_nonneg r
  have hx1 := xIn_le_one r
  have hV0 : V0 ε = 2 * ε / (1 - ε) := rfl
  -- `2 + V0 < K`
  have h2V : 2 + V0 ε < K δ η := by
    have : 2 / K δ η < 1 - ε := by unfold epsilonBar at hbar; linarith
    rw [div_lt_iff₀ hK] at this
    have hne : (1 - ε) ≠ 0 := by linarith
    rw [hV0, show 2 + 2 * ε / (1 - ε) = 2 / (1 - ε) by field_simp; ring_nf,
      div_lt_iff₀ (by linarith)]
    linarith
  have hV0n : 0 ≤ V0 ε := h.V0_nonneg
  have hKe : (1 - η) * (2 - δ) = η * K δ η := by
    unfold K; field_simp
  set x := xIn r
  have hA : 0 < ε * (K δ η - 2 - V0 ε) := mul_pos hε (by linarith)
  have hB : 0 < K δ η - (1 - η / 2) * (2 + V0 ε) := by nlinarith
  have key : (x * (2 * ε) + (1 - x) * (2 * (1 - η / 2)) + 1 * ((x * ε + (1 - x) * (1 - η / 2)) * V0 ε))
      + (x * (ε * (K δ η - 2 - V0 ε)) + (1 - x) * (K δ η - (1 - η / 2) * (2 + V0 ε))) =
      (1 - x) * ((1 - η) * (2 - δ)) + 1 * ((x * ε + (1 - x) * (1 - η)) * K δ η) := by
    rw [hKe]; ring
  rcases eq_or_lt_of_le hx0 with hx | hx
  · rw [← hx] at key ⊢; nlinarith
  · nlinarith [mul_pos hx hA, mul_nonneg (sub_nonneg.2 hx1) hB.le]

lemma mixBelief_pure_self {C : Set ℝ} (μ : ℝ) (c : C) : mixBelief μ (PMF.pure c) c = PMF.pure c := by
  unfold mixBelief
  simp only [ite_self]
  exact PMF.bind_const _ _

theorem deter_main (h : Params δ ε η) (hbar : ε < epsilonBar δ η) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ((E δ ε η).markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
    ∀ (σ : (E δ ε η).Strategy) (μ : (E δ ε η).History → ℝ),
      (E δ ε η).IsMarkovPerfect (fight δ ε η) 1 p σ μ →
      ∀ hist, 0 < (E δ ε η).histProb σ.long σ.short hist →
        σ.long hist = PMF.pure (fight δ ε η) ∧
        ((σ.short hist 0 : ProbabilityMeasure EA) : Measure EA) {EntrantAction.in_} = 0 := by
  have hcs : (E δ ε η).IsLowerStackelbergAction 1 (fight δ ε η) := by
    have := (stackelberg h).symm ▸ (Set.mem_singleton (fight δ ε η))
    exact this
  obtain ⟨hne, hpath, -⟩ := ReputationExit.theorem_1_forward (G δ ε η) (standing h) (A1 h)
    (fight δ ε η) hcs (strictIC h hbar) p hp
  refine ⟨hne, fun σ μ hm hist hpos => ?_⟩
  have h1 := hpath σ μ hm hist hpos
  refine ⟨h1, ?_⟩
  have h2 := hm.1.2.2.1 hist
  rw [h1, mixBelief_pure_self] at h2
  have h3 := (nash_fight_iff (δ := δ) (ε := ε) (η := η) _).1 h2
  unfold xIn at h3
  rcases (ENNReal.toReal_eq_zero_iff _).1 h3 with h4 | h4
  · exact h4
  · exact absurd h4 (measure_ne_top _ _)

end

end ReputationExit.CSDAux


open Set MeasureTheory ReputationExit ChainStore in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεs : ε < epsilonS δ η) (hbar : ε < epsilonBar δ η)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
    ∀ (σ : (game δ ε η).toEnv.Strategy) (μ : (game δ ε η).toEnv.History → ℝ),
      (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) 1 p σ μ →
      ∀ hist, 0 < (game δ ε η).toEnv.histProb σ.long σ.short hist →
        σ.long hist = PMF.pure (fight δ ε η) ∧
        ((σ.short hist 0 : ProbabilityMeasure EntrantAction) : Measure EntrantAction)
          {EntrantAction.in_} = 0 :=
  ReputationExit.CSDAux.deter_main ⟨hδ.1, hδ.2, hε, hη, hη3, hεs⟩ hbar p hp
