-- Prove2me | Definitions.hex_bb.hex_07.Def_AutobidSPPE_Lib_Ind
-- name    : AutobidSPPE_Lib_Ind
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:10:44.170014+00:00
-- url     : https://prove2.me/theorems/bb073e83-c432-5b56-8160-dc0e434ca250
-- title:
--   Autobidding SPPE library: conditional prefix equilibria
-- statement:
--   Supporting library (Chen–Morgenstern–Yang, Lemmas 2.11, 2.14, 2.15): conditional prefix equilibria for every prefix length.
--
--   For every $k\le n$ and every choice of the later endpoints in the box, the $k$-prefix conditional equilibrium exists and is unique; for $k<n$ it depends $L_p$-Lipschitz on the later endpoints in the maximum norm, $L_p=2/\gamma$, including at changes of the binding set and at weakly binding caps. The choice function `condEq` returns it, and the reduced scalar residual of each bidder satisfies the sector bound $\gamma\le q_i(t,v)/(t-h_i(v))\le b_0$.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_f6.hex_e8.Def_AutobidSPPE_condEq
import Definitions.hex_f3.hex_24.Def_AutobidSPPE_target
import Definitions.hex_ad.hex_59.Def_AutobidSPPE_Lib_LocalStep
section
namespace AutobidSPPE
namespace FIN
theorem subnorm_le {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, p j → |f j| ≤ c) : ‖fun j : {j : Fin n // p j} => f j‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).2 fun j => ?_
  rw [Real.norm_eq_abs]; exact h j.1 j.2
theorem abs_le_subnorm {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ) (j : Fin n) (hj : p j) :
    |f j| ≤ ‖fun j : {j : Fin n // p j} => f j‖ := by
  have := norm_le_pi_norm (fun j : {j : Fin n // p j} => f j) ⟨j, hj⟩
  rwa [Real.norm_eq_abs] at this
theorem norm_le_of_abs {n : ℕ} (f : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, |f j| ≤ c) :
    ‖f‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).2 fun j => ?_
  rw [Real.norm_eq_abs]; exact h j
theorem abs_le_norm' {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : |f j| ≤ ‖f‖ := by
  have := norm_le_pi_norm f j; rwa [Real.norm_eq_abs] at this
def EU {n : ℕ} (vbar ρ : Fin n → ℝ) (k : ℕ) : Prop :=
  ∀ v : Fin n → ℝ, (∀ j : Fin n, k ≤ j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) →
      ∃! z : Fin n → ℝ, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = v j
def LL {n : ℕ} (vbar vhat ρ : Fin n → ℝ) (k : ℕ) : Prop :=
  ∀ y z : Fin n → ℝ, IsCondEq vbar ρ k y → IsCondEq vbar ρ k z →
      ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
        Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖
theorem condEq_eq_of_EU {n : ℕ} {vbar ρ : Fin n → ℝ} {k : ℕ} (hEU : EU vbar ρ k)
    (y z : Fin n → ℝ) (hz : IsCondEq vbar ρ k z) (hyz : ∀ j : Fin n, k ≤ j.val → z j = y j) :
    condEq vbar ρ k y = z := by
  have h : ∃ z, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = y j := ⟨z, hz, hyz⟩
  have hv : ∀ j : Fin n, k ≤ j.val → endpointFloor vbar ρ j ≤ y j ∧ y j ≤ vbar j := by
    intro j hj; rw [← hyz j hj]; exact hz.1 j
  obtain ⟨w, -, hu⟩ := hEU y hv
  have e1 : condEq vbar ρ k y = Classical.choose h := by
    unfold condEq; rw [dif_pos h]
  rw [e1, hu _ (Classical.choose_spec h)]
  exact (hu z ⟨hz, hyz⟩).symm
theorem condEq_spec_of_EU {n : ℕ} {vbar ρ : Fin n → ℝ} {k : ℕ} (hEU : EU vbar ρ k)
    (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) :
    IsCondEq vbar ρ k (condEq vbar ρ k y) ∧ ∀ j : Fin n, k ≤ j.val → condEq vbar ρ k y j = y j := by
  obtain ⟨w, hw, -⟩ := hEU y (fun j _ => hy j)
  rw [condEq_eq_of_EU hEU y w hw.1 hw.2]; exact hw
theorem EU_zero {n : ℕ} (vbar ρ : Fin n → ℝ) : EU vbar ρ 0 := by
  intro v hv
  refine ⟨v, ⟨⟨fun j => hv j (Nat.zero_le _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
    fun j _ => rfl⟩, ?_⟩
  rintro z ⟨-, hz⟩; funext j; exact hz j (Nat.zero_le _)
theorem LL_zero {n : ℕ} (vbar vhat ρ : Fin n → ℝ) (hLp : 0 ≤ Lp vhat ρ) : LL vbar vhat ρ 0 := by
  intro y z _ _
  refine le_trans ?_ (mul_nonneg hLp (norm_nonneg _))
  exact subnorm_le (fun j : Fin n => j.val < 0) (fun j => y j - z j) le_rfl
    (fun j hj => absurd hj (Nat.not_lt_zero _))
theorem crude {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i) (i : Fin n)
    (hEU : EU vbar ρ i.val) (hL : LL vbar vhat ρ i.val)
    (x x' : Fin n → ℝ) (hx : IsCondEq vbar ρ (i.val + 1) x) (hx' : IsCondEq vbar ρ (i.val + 1) x') :
    ‖x - x'‖ ≤ Lp vhat ρ * (Lr vhat ρ * Lp vhat ρ / gammaLow vhat ρ + 1) *
      ‖fun j : {j : Fin n // i.val + 1 ≤ j.val} => x j - x' j‖ := by
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hLp2, -⟩ := Lp_spec hn1 vhat ρ hv hρ
  obtain ⟨hγ, -⟩ := gammaLow_spec hn1 vhat ρ hv hρ
  obtain ⟨hLr1, -⟩ := Lr_spec hn1 vhat ρ hv hρ
  set D := ‖fun j : {j : Fin n // i.val + 1 ≤ j.val} => x j - x' j‖ with hDdef
  have hD0 : 0 ≤ D := norm_nonneg _
  have hxk : IsCondEq vbar ρ i.val x := ⟨hx.1, fun j hj => hx.2 j (by omega)⟩
  have hxk' : IsCondEq vbar ρ i.val x' := ⟨hx'.1, fun j hj => hx'.2 j (by omega)⟩
  have hsuf : ∀ j : Fin n, i.val + 1 ≤ j.val → |x j - x' j| ≤ D := fun j hj =>
    abs_le_subnorm (fun j : Fin n => i.val + 1 ≤ j.val) (fun j => x j - x' j) j hj
  have hvbox : ∀ j : Fin n, i.val ≤ j.val →
      endpointFloor vbar ρ j ≤ Function.update x' i (x i) j ∧
        Function.update x' i (x i) j ≤ vbar j := by
    intro j _
    rcases eq_or_ne j i with h | h
    · subst h; simp only [Function.update_self]; exact hx.1 j
    · rw [Function.update_of_ne h]; exact hx'.1 j
  obtain ⟨yt, ⟨hyt, hytv⟩, -⟩ := hEU _ hvbox
  have hyti : yt i = x i := by rw [hytv i le_rfl]; simp
  have hytj : ∀ j : Fin n, i.val < j.val → yt j = x' j := by
    intro j hj
    have hne : j ≠ i := fun h => by rw [h] at hj; exact lt_irrefl _ hj
    rw [hytv j hj.le, Function.update_of_ne hne]
  have sec := (level_step hn vbar vhat ρ hvbar hρ i.val i.isLt hEU hL).2 x' hx' yt hyt hytj
  simp only [Fin.eta] at sec
  have hLpD : D ≤ Lp vhat ρ * D := le_mul_of_one_le_left hD0 (by linarith)
  have hsuf_xyt : ‖fun j : {j : Fin n // i.val ≤ j.val} => x j - yt j‖ ≤ D := by
    refine subnorm_le (fun j : Fin n => i.val ≤ j.val) (fun j => x j - yt j) hD0 ?_
    intro j hj
    rcases eq_or_lt_of_le hj with h | h
    · have : j = i := Fin.ext h.symm
      subst this; rw [hyti, sub_self, abs_zero]; exact hD0
    · rw [hytj j h]; exact hsuf j h
  have hxyt : ‖x - yt‖ ≤ Lp vhat ρ * D := by
    refine norm_le_of_abs _ (by positivity) ?_
    intro j
    rw [Pi.sub_apply]
    rcases lt_trichotomy j.val i.val with h | h | h
    · calc |x j - yt j| ≤ ‖fun j : {j : Fin n // j.val < i.val} => x j - yt j‖ :=
            abs_le_subnorm (fun j : Fin n => j.val < i.val) (fun j => x j - yt j) j h
        _ ≤ Lp vhat ρ * ‖fun j : {j : Fin n // i.val ≤ j.val} => x j - yt j‖ := hL x yt hxk hyt
        _ ≤ Lp vhat ρ * D := mul_le_mul_of_nonneg_left hsuf_xyt (by linarith)
    · have : j = i := Fin.ext h
      subst this; rw [hyti, sub_self, abs_zero]; positivity
    · rw [hytj j h]; exact le_trans (hsuf j h) hLpD
  have hfix : x i = endpointResponse vbar ρ x i := hx.2 i (by omega)
  have hq : |x i - x' i| ≤ Lr vhat ρ * Lp vhat ρ * D / gammaLow vhat ρ := by
    by_cases hti : yt i = x' i
    · rw [← hyti, hti, sub_self, abs_zero]; positivity
    · have h1 := (sec.2 hti).1
      have hne : yt i - x' i ≠ 0 := sub_ne_zero.2 hti
      have h2 : gammaLow vhat ρ ≤ |(yt i - endpointResponse vbar ρ yt i) / (yt i - x' i)| :=
        le_trans h1 (le_abs_self _)
      rw [abs_div, le_div_iff₀ (abs_pos.2 hne)] at h2
      have h3 : |yt i - endpointResponse vbar ρ yt i| ≤ Lr vhat ρ * (Lp vhat ρ * D) := by
        have := EB_lip_box hn vbar vhat ρ hvbar hρ x yt hx.1 hyt.1 i
        rw [hyti]
        calc |x i - endpointResponse vbar ρ yt i|
            = |endpointResponse vbar ρ x i - endpointResponse vbar ρ yt i| := by rw [← hfix]
          _ ≤ Lr vhat ρ * ‖x - yt‖ := this
          _ ≤ Lr vhat ρ * (Lp vhat ρ * D) := mul_le_mul_of_nonneg_left hxyt (by linarith)
      rw [le_div_iff₀ hγ, ← hyti]
      nlinarith
  have hE0 : 0 ≤ Lr vhat ρ * Lp vhat ρ * D / gammaLow vhat ρ := by positivity
  have hE : ∀ j : Fin n, i.val ≤ j.val →
      |x j - x' j| ≤ Lr vhat ρ * Lp vhat ρ * D / gammaLow vhat ρ + D := by
    intro j hj
    rcases eq_or_lt_of_le hj with h | h
    · have : j = i := Fin.ext h.symm
      subst this; linarith
    · linarith [hsuf j h]
  have hsufk : ‖fun j : {j : Fin n // i.val ≤ j.val} => x j - x' j‖ ≤
      Lr vhat ρ * Lp vhat ρ * D / gammaLow vhat ρ + D :=
    subnorm_le (fun j : Fin n => i.val ≤ j.val) (fun j => x j - x' j) (by positivity) hE
  have hgoal : Lp vhat ρ * (Lr vhat ρ * Lp vhat ρ / gammaLow vhat ρ + 1) * D =
      Lp vhat ρ * (Lr vhat ρ * Lp vhat ρ * D / gammaLow vhat ρ + D) := by ring
  rw [hgoal]
  refine norm_le_of_abs _ (by positivity) ?_
  intro j
  rw [Pi.sub_apply]
  have hEn : Lr vhat ρ * Lp vhat ρ * D / gammaLow vhat ρ + D ≤
      Lp vhat ρ * (Lr vhat ρ * Lp vhat ρ * D / gammaLow vhat ρ + D) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  by_cases h : j.val < i.val
  · calc |x j - x' j| ≤ ‖fun j : {j : Fin n // j.val < i.val} => x j - x' j‖ :=
          abs_le_subnorm (fun j : Fin n => j.val < i.val) (fun j => x j - x' j) j h
      _ ≤ Lp vhat ρ * ‖fun j : {j : Fin n // i.val ≤ j.val} => x j - x' j‖ := hL x x' hxk hxk'
      _ ≤ _ := mul_le_mul_of_nonneg_left hsufk (by linarith)
  · exact le_trans (hE j (by omega)) hEn
theorem clamp_lip (a b : ℝ) : |max (min a 1) 0 - max (min b 1) 0| ≤ |a - b| := by
  refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
  refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
  simp
theorem LL_succ {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i) (i : Fin n)
    (hEU : EU vbar ρ i.val) (hL : LL vbar vhat ρ i.val) (hEU1 : EU vbar ρ (i.val + 1))
    (hm : i.val + 1 < n) : LL vbar vhat ρ (i.val + 1) := by
  intro y z hy hz
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hLp2, -⟩ := Lp_spec hn1 vhat ρ hv hρ
  obtain ⟨hγ, -⟩ := gammaLow_spec hn1 vhat ρ hv hρ
  obtain ⟨hLr1, -⟩ := Lr_spec hn1 vhat ρ hv hρ
  set D := ‖fun j : {j : Fin n // i.val + 1 ≤ j.val} => y j - z j‖ with hDdef
  have hD0 : 0 ≤ D := norm_nonneg _
  have hyzD : ∀ j : Fin n, i.val + 1 ≤ j.val → |z j - y j| ≤ D := fun j hj => by
    rw [abs_sub_comm]
    exact abs_le_subnorm (fun j : Fin n => i.val + 1 ≤ j.val) (fun j => y j - z j) j hj
  let c : ℝ → ℝ := fun t => max (min t 1) 0
  have hc0 : ∀ t, 0 ≤ c t := fun t => le_max_right _ _
  have hc1 : ∀ t, c t ≤ 1 := fun t => max_le (min_le_right _ _) zero_le_one
  have hcid : ∀ t, 0 ≤ t → t ≤ 1 → c t = t := fun t h0 h1 => by
    simp only [c, min_eq_left h1, max_eq_left h0]
  let v : ℝ → Fin n → ℝ := fun t j => y j + c t * (z j - y j)
  have hvbox : ∀ t, v t ∈ endpointBox vbar ρ := by
    intro t j
    have a0 := hc0 t
    have a1 := hc1 t
    have hy1 := hy.1 j
    have hz1 := hz.1 j
    have e : v t j = (1 - c t) * y j + c t * z j := by simp only [v]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hy1.1 (sub_nonneg.2 a1)
    have h2 := mul_le_mul_of_nonneg_left hz1.1 a0
    have h3 := mul_le_mul_of_nonneg_left hy1.2 (sub_nonneg.2 a1)
    have h4 := mul_le_mul_of_nonneg_left hz1.2 a0
    constructor <;> nlinarith
  let φ : ℝ → Fin n → ℝ := fun t => condEq vbar ρ (i.val + 1) (v t)
  have hφ : ∀ t, IsCondEq vbar ρ (i.val + 1) (φ t) ∧
      ∀ j : Fin n, i.val + 1 ≤ j.val → φ t j = v t j := fun t =>
    condEq_spec_of_EU hEU1 (v t) (hvbox t)
  have hφ0 : φ 0 = y := condEq_eq_of_EU hEU1 (v 0) y hy (fun j _ => by
    simp only [v, hcid 0 le_rfl zero_le_one]; ring)
  have hφ1 : φ 1 = z := condEq_eq_of_EU hEU1 (v 1) z hz (fun j _ => by
    simp only [v, hcid 1 zero_le_one le_rfl]; ring)
  set C := Lp vhat ρ * (Lr vhat ρ * Lp vhat ρ / gammaLow vhat ρ + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hdiff : ∀ t s : ℝ, ∀ j : Fin n, i.val + 1 ≤ j.val →
      φ t j - φ s j = (c t - c s) * (z j - y j) := by
    intro t s j hj
    rw [(hφ t).2 j hj, (hφ s).2 j hj]; simp only [v]; ring
  have hlip : ∀ t s : ℝ, ‖φ t - φ s‖ ≤ C * ‖z - y‖ * |t - s| := by
    intro t s
    have h1 := crude hn vbar vhat ρ hvbar hρ i hEU hL (φ t) (φ s) (hφ t).1 (hφ s).1
    have h2 : ‖fun j : {j : Fin n // i.val + 1 ≤ j.val} => φ t j - φ s j‖ ≤ |t - s| * ‖z - y‖ := by
      refine subnorm_le (fun j : Fin n => i.val + 1 ≤ j.val) (fun j => φ t j - φ s j)
        (by positivity) ?_
      intro j hj
      rw [hdiff t s j hj, abs_mul]
      refine mul_le_mul (clamp_lip t s) ?_ (abs_nonneg _) (abs_nonneg _)
      have := abs_le_norm' (z - y) j
      simpa using this
    calc ‖φ t - φ s‖ ≤ C * ‖fun j : {j : Fin n // i.val + 1 ≤ j.val} => φ t j - φ s j‖ := h1
      _ ≤ C * (|t - s| * ‖z - y‖) := mul_le_mul_of_nonneg_left h2 hC0
      _ = C * ‖z - y‖ * |t - s| := by ring
  have hφc : Continuous φ := by
    refine (LipschitzWith.of_dist_le' (K := C * ‖z - y‖) fun t s => ?_).continuous
    rw [dist_eq_norm, Real.dist_eq]; exact hlip t s
  have hcc : Continuous c := (continuous_id.min continuous_const).max continuous_const
  let s : Set ℝ := {t | ‖fun j : {j : Fin n // j.val < i.val + 1} => φ t j - y j‖ ≤
    Lp vhat ρ * (c t * D)}
  have hs : IsClosed s := by
    refine isClosed_le ?_ ?_
    · refine continuous_norm.comp (continuous_pi fun j => ?_)
      exact ((continuous_apply _).comp hφc).sub continuous_const
    · exact continuous_const.mul (hcc.mul continuous_const)
  have h0 : (0 : ℝ) ∈ s := by
    show ‖fun j : {j : Fin n // j.val < i.val + 1} => φ 0 j - y j‖ ≤ Lp vhat ρ * (c 0 * D)
    rw [hφ0, hcid 0 le_rfl zero_le_one, zero_mul, mul_zero]
    exact subnorm_le (fun j : Fin n => j.val < i.val + 1) (fun j => y j - y j) le_rfl
      (fun j _ => by simp)
  have hgt : ∀ x ∈ s ∩ Set.Ico (0 : ℝ) 1, s ∈ nhdsWithin x (Set.Ioi x) := by
    rintro x ⟨hxs, hx0, hx1⟩
    obtain ⟨r, hr, hloc⟩ := loc_lip hn vbar vhat ρ hvbar hρ (i.val + 1) hm (φ x) (hφ x).1
    set δ := r / (C * ‖z - y‖ + 1) with hδ
    have hK : 0 < C * ‖z - y‖ + 1 := by positivity
    have hδ0 : 0 < δ := div_pos hr hK
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    refine ⟨min (x + δ) 1, lt_min (by linarith) hx1, ?_⟩
    rintro t ⟨hxt, ht⟩
    have ht1 : t < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have htδ : t < x + δ := lt_of_lt_of_le ht (min_le_left _ _)
    have hct : c t = t := hcid t (by linarith) ht1.le
    have hcx : c x = x := hcid x hx0 hx1.le
    have hclose : ‖φ t - φ x‖ < r := by
      have h1 := hlip t x
      have h2 : |t - x| < δ := by rw [abs_lt]; constructor <;> linarith
      calc ‖φ t - φ x‖ ≤ C * ‖z - y‖ * |t - x| := h1
        _ ≤ (C * ‖z - y‖ + 1) * |t - x| := by nlinarith [abs_nonneg (t - x)]
        _ < (C * ‖z - y‖ + 1) * δ := mul_lt_mul_of_pos_left h2 hK
        _ = r := by rw [hδ]; field_simp
    have hl := hloc (φ t) (hφ t).1 hclose
    have hsufb : ‖fun j : {j : Fin n // i.val + 1 ≤ j.val} => φ t j - φ x j‖ ≤ (t - x) * D := by
      refine subnorm_le (fun j : Fin n => i.val + 1 ≤ j.val) (fun j => φ t j - φ x j)
        (mul_nonneg (by linarith) hD0) ?_
      intro j hj
      rw [hdiff t x j hj, hct, hcx, abs_mul, abs_of_pos (by linarith : (0:ℝ) < t - x)]
      exact mul_le_mul_of_nonneg_left (hyzD j hj) (by linarith)
    have htri : ‖fun j : {j : Fin n // j.val < i.val + 1} => φ t j - y j‖ ≤
        ‖fun j : {j : Fin n // j.val < i.val + 1} => φ t j - φ x j‖ +
          ‖fun j : {j : Fin n // j.val < i.val + 1} => φ x j - y j‖ := by
      refine subnorm_le (fun j : Fin n => j.val < i.val + 1) (fun j => φ t j - y j)
        (by positivity) ?_
      intro j hj
      have a1 := abs_le_subnorm (fun j : Fin n => j.val < i.val + 1) (fun j => φ t j - φ x j) j hj
      have a2 := abs_le_subnorm (fun j : Fin n => j.val < i.val + 1) (fun j => φ x j - y j) j hj
      calc |φ t j - y j| = |(φ t j - φ x j) + (φ x j - y j)| := by ring_nf
        _ ≤ |φ t j - φ x j| + |φ x j - y j| := abs_add_le _ _
        _ ≤ _ := add_le_add a1 a2
    show ‖fun j : {j : Fin n // j.val < i.val + 1} => φ t j - y j‖ ≤ Lp vhat ρ * (c t * D)
    have hxs' : ‖fun j : {j : Fin n // j.val < i.val + 1} => φ x j - y j‖ ≤
        Lp vhat ρ * (c x * D) := hxs
    rw [hcx] at hxs'
    rw [hct]
    have e : Lp vhat ρ * ((t - x) * D) + Lp vhat ρ * (x * D) = Lp vhat ρ * (t * D) := by ring
    have hl' := mul_le_mul_of_nonneg_left hsufb (by linarith : (0:ℝ) ≤ Lp vhat ρ)
    linarith
  have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hs.inter isClosed_Icc) h0 hgt
  have h1 : (1 : ℝ) ∈ s := hsub ⟨zero_le_one, le_rfl⟩
  have h1' : ‖fun j : {j : Fin n // j.val < i.val + 1} => φ 1 j - y j‖ ≤ Lp vhat ρ * (c 1 * D) := h1
  rw [hφ1, hcid 1 zero_le_one le_rfl, one_mul] at h1'
  refine subnorm_le (fun j : Fin n => j.val < i.val + 1) (fun j => y j - z j) (by positivity) ?_
  intro j hj
  rw [abs_sub_comm]
  exact le_trans (abs_le_subnorm (fun j : Fin n => j.val < i.val + 1) (fun j => z j - y j) j hj) h1'
theorem main_ind {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i) :
    ∀ k : ℕ, k ≤ n → EU vbar ρ k ∧ (k < n → LL vbar vhat ρ k) := by
  have hn1 : 1 ≤ n := by omega
  have hv : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hLp2, -⟩ := Lp_spec hn1 vhat ρ hv hρ
  intro k
  induction k with
  | zero => intro _; exact ⟨EU_zero vbar ρ, fun _ => LL_zero vbar vhat ρ (by linarith)⟩
  | succ k ih =>
    intro hk1
    have hk : k < n := by omega
    obtain ⟨hEU, hL⟩ := ih hk.le
    have hEU1 : EU vbar ρ (k + 1) :=
      (level_step hn vbar vhat ρ hvbar hρ k hk hEU (hL hk)).1
    exact ⟨hEU1, fun hm => LL_succ hn vbar vhat ρ hvbar hρ ⟨k, hk⟩ hEU (hL hk) hEU1 hm⟩
end FIN
theorem condEq_EU {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (k : ℕ) (hk : k ≤ n) (v : Fin n → ℝ)
    (hv : ∀ j : Fin n, k ≤ j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) :
    ∃! z : Fin n → ℝ, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = v j :=
  (FIN.main_ind hn vbar vhat ρ hvbar hρ k hk).1 v hv
theorem condEq_lip {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (k : ℕ) (hk : k < n) (y z : Fin n → ℝ) (hy : IsCondEq vbar ρ k y) (hz : IsCondEq vbar ρ k z) :
    ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
      Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖ :=
  (FIN.main_ind hn vbar vhat ρ hvbar hρ k hk.le).2 hk y z hy hz
theorem condEq_spec {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (k : ℕ) (hk : k ≤ n) (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) :
    IsCondEq vbar ρ k (condEq vbar ρ k y) ∧ ∀ j : Fin n, k ≤ j.val → condEq vbar ρ k y j = y j :=
  FIN.condEq_spec_of_EU (FIN.main_ind hn vbar vhat ρ hvbar hρ k hk).1 y hy
theorem condEq_eq {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (k : ℕ) (hk : k ≤ n) (y z : Fin n → ℝ) (hz : IsCondEq vbar ρ k z)
    (hyz : ∀ j : Fin n, k ≤ j.val → z j = y j) : condEq vbar ρ k y = z :=
  FIN.condEq_eq_of_EU (FIN.main_ind hn vbar vhat ρ hvbar hρ k hk).1 y z hz hyz
theorem lemma_2_15_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    ∀ (i : Fin n) (yh : Fin n → ℝ), IsCondEq vbar ρ (i.val + 1) yh →
      ∀ yt : Fin n → ℝ, IsCondEq vbar ρ i.val yt → (∀ j : Fin n, i < j → yt j = yh j) →
        (yt i = yh i → yt i - endpointResponse vbar ρ yt i = 0) ∧
        (yt i ≠ yh i →
          gammaLow vhat ρ ≤ (yt i - endpointResponse vbar ρ yt i) / (yt i - yh i) ∧
          (yt i - endpointResponse vbar ρ yt i) / (yt i - yh i) ≤ b0 vhat ρ) := by
  intro i yh hyh yt hyt hj
  obtain ⟨hEU, hL⟩ := FIN.main_ind hn vbar vhat ρ hvbar hρ i.val i.isLt.le
  have := (level_step hn vbar vhat ρ hvbar hρ i.val i.isLt hEU (hL i.isLt)).2 yh hyh yt hyt
    (fun j hj' => hj j (Fin.lt_def.2 hj'))
  simpa only [Fin.eta] using this
theorem lemma_2_14_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    ∀ k : ℕ, 1 ≤ k → k < n → ∀ y z : Fin n → ℝ, IsCondEq vbar ρ k y → IsCondEq vbar ρ k z →
      ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
        Lp vhat ρ * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖ := by
  intro k _ hk y z hy hz
  exact condEq_lip hn vbar vhat ρ hvbar hρ k hk y z hy hz
end AutobidSPPE
end


