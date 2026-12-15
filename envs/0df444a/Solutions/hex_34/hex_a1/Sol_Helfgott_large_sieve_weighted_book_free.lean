-- Prove2me | solution 1 for Helfgott.large_sieve_weighted_book_free
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T14:23:39.457109+00:00
-- url     : https://prove2.me/submissions/2e18ee31-c116-47a4-b631-77758a217a85

-- Proof by OpenAI Codex for Barry Zhou. SPDX-License-Identifier: Apache-2.0
-- New: sharp midpoint and jump estimates for the one- and two-pole kernels,
-- their finite packing argument, improved Hilbert constants and transfer to
-- arbitrary index universes and translated blocks. Apache license below.
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
import Definitions.hex_98.hex_67.Def_Zeta23_MV_Spacing
import Definitions.hex_5a.hex_31.Def_Zeta23_MV_Quadratic
import Definitions.hex_11.hex_5e.Def_Zeta23_MV_Duality
import Theorems.hex_32.hex_ec.Thm_Zeta23_MV_eigen_identityPrime
import Theorems.hex_ba.hex_4f.Thm_Zeta23_MV_mvDiag_of_eigenBound
import Theorems.hex_50.hex_fb.Thm_WeightedHilbert_cotangent_bound_of_real
import Theorems.hex_35.hex_40.Thm_OddGoldbach19_cosecant_bound_of_cotangent_sharp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Round

set_option maxHeartbeats 2000000
noncomputable section
open Finset Filter Topology

namespace SharpSpacing

/-- A secant estimate, with the derivative specified even at the endpoints. -/
lemma rise {f g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (h : ∀ x ∈ Set.Ioo a b, k ≤ g x) : k * (b - a) ≤ f b - f a := by
  rcases hab.eq_or_lt with e | hlt
  · simp [e]
  have hc : ContinuousOn f (Set.Icc a b) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hlt hc
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (he ▸ h x hx : k ≤ (f b - f a) / (b - a))

/-- Compare a midpoint sample to an increment without evaluating an integral. -/
lemma midpoint {f g : ℝ → ℝ} {c h : ℝ} (hp : 0 < h)
    (hd : ∀ x ∈ Set.Icc (c-h) (c+h), HasDerivAt f (g x) x)
    (hn : ∀ x, 0 ≤ g x)
    (hm : ∀ u ∈ Set.Ioo 0 h, g c ^ 2 ≤ g (c+u) * g (c-u)) :
    2 * h * g c ≤ f (c+h) - f (c-h) := by
  have der : ∀ u ∈ Set.Icc 0 h, HasDerivAt (fun v => f (c+v) - f (c-v))
      (g (c+u) + g (c-u)) u := by
    intro u hu
    obtain ⟨hu0,hu1⟩ := hu
    have ha := hd (c+u) ⟨by linarith, by linarith⟩
    have hb := hd (c-u) ⟨by linarith, by linarith⟩
    have ha' := ha.comp u ((hasDerivAt_id' u).const_add c)
    have hb' := hb.comp u ((hasDerivAt_id' u).const_sub c)
    simpa only [Function.comp_def, Pi.sub_def, mul_one, mul_neg, sub_neg_eq_add] using! ha'.sub hb'
  have hsum : ∀ u ∈ Set.Ioo 0 h, 2 * g c ≤ g (c+u) + g (c-u) := by
    intro u hu
    nlinarith only [sq_nonneg (g (c+u) - g (c-u)), hm u hu,
      hn (c+u), hn (c-u), hn c]
  have step := rise hp.le der hsum
  simp only [add_zero, sub_zero, sub_self] at step
  linarith only [step]

lemma den {x u : ℝ} (hu : 0 < u) (hx : u < |x|) :
    (x+u)^2 * (x-u)^2 ≤ (x^2)^2 := by
  rw [← mul_pow, show (x+u)*(x-u) = x^2-u^2 by ring]
  have hs : u^2 ≤ x^2 := by nlinarith [sq_abs x]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hs) (sub_le_self _ (sq_nonneg _)) 2

lemma den' {x a u : ℝ} (hu : 0 < u) (hx : u < |x-a|) :
    (x+u-a)^2 * (x-u-a)^2 ≤ ((x-a)^2)^2 := by
  rw [show x+u-a = x-a+u by ring, show x-u-a = x-a-u by ring]
  exact den hu hx

lemma avoids {x a h y : ℝ} (hh : h < |x-a|) (hy : y ∈ Set.Icc (x-h) (x+h)) :
    y-a ≠ 0 := by
  obtain ⟨hl,hr⟩ := hy
  intro he
  exact hh.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

/-- Telescoping through the gaps. Each possible pole in [a,b] must have its
own interval in the sum; a pole need not be a regular point of F. -/
lemma telescope (H : Zeta23.MV.Adm freq δ) (F G : ℝ → ℝ)
    (hd : ∀ x, (∀ i, x ≠ freq i) → HasDerivAt F (G x) x)
    (hn : ∀ x, 0 ≤ G x)
    (ht : Tendsto F atTop (𝓝 0)) (hb : Tendsto F atBot (𝓝 0)) :
    ∑ i, (F (freq i + δ i / 2) - F (freq i - δ i / 2)) ≤ 0 := by
  let l (i : ι) := freq i - δ i / 2
  let r (i : ι) := freq i + δ i / 2
  have gap : ∀ a b : ℝ, a ≤ b → (∀ i, freq i ∉ Set.Icc a b) → F a ≤ F b := by
    intro a b hab h
    have hg := rise (f := F) (g := G) (k := 0) hab
      (fun x hx => hd x fun i he => h i (he ▸ hx)) (fun x _ => hn x)
    linarith only [hg]
  have aux (s : Finset ι) (a b : ℝ) (hab : a ≤ b)
      (hi : ∀ i ∈ s, a ≤ l i ∧ r i ≤ b)
      (hc : ∀ i, freq i ∈ Set.Icc a b → i ∈ s) :
      ∑ i ∈ s, (F (r i) - F (l i)) ≤ F b - F a := by
    induction s using Finset.strongInductionOn generalizing a b with
    | _ s ih =>
      by_cases h : s.Nonempty
      · obtain ⟨j,hj,hmin⟩ := s.exists_min_image freq h
        have hg : F a ≤ F (l j) := by
          apply gap a (l j) (hi j hj).1
          intro i hif
          obtain ⟨hl,hu⟩ := hif
          have hji := hi j hj
          have hjp := H.pos j
          dsimp [l,r] at hu hji
          have hji' := hmin i (hc i ⟨hl, by linarith⟩)
          linarith
        have hs : ∀ i ∈ s.erase j, r j ≤ l i ∧ r i ≤ b := by
          intro i hif
          obtain ⟨hne,his⟩ := mem_erase.mp hif
          refine ⟨?_, (hi i his).2⟩
          have hm := hmin i his
          have h1 := H.le i j hne
          have h2 := H.le j i hne.symm
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)] at h2
          rw [abs_of_nonneg (sub_nonneg.mpr hm)] at h1
          dsimp [l,r]
          linarith
        have hcs : ∀ i, freq i ∈ Set.Icc (r j) b → i ∈ s.erase j := by
          rintro i ⟨hl,hu⟩
          have hji := (hi j hj).1
          have hjp := H.pos j
          dsimp [l,r] at hl hji
          refine mem_erase.mpr ⟨?_,hc i ⟨by linarith,hu⟩⟩
          rintro rfl
          linarith
        have step := ih (s.erase j) (erase_ssubset hj) (r j) b (hi j hj).2 hs hcs
        rw [← add_sum_erase s _ hj]
        linarith only [step,hg]
      · have hg := gap a b hab fun i hi' => h ⟨i,hc i hi'⟩
        rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
        exact sub_nonneg.mpr hg
  have hlim : Tendsto (fun t : ℝ => F t - F (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_zero] using ht.sub (hb.comp tendsto_neg_atTop_atBot)
  apply ge_of_tendsto hlim
  have hall : ∀ᶠ t : ℝ in atTop, ∀ i, -t ≤ l i ∧ r i ≤ t := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (-l i), eventually_ge_atTop (r i)] with t ht1 ht2
    exact ⟨by linarith, ht2⟩
  filter_upwards [hall, eventually_ge_atTop (0:ℝ)] with t h ht0
  exact aux univ (-t) t (by linarith) (fun i _ => h i) (fun _ _ => mem_univ _)

def single (a x : ℝ) := -(x-a)⁻¹
def pair (a b x : ℝ) :=
  single a x + single b x + (2 / (b-a)) * (Real.log (x-a) - Real.log (x-b))
def kernel (a b x : ℝ) := (b-a)^2 / ((x-a)^2 * (x-b)^2)

lemma single_der {a x : ℝ} (ha : x-a ≠ 0) :
    HasDerivAt (single a) (1/(x-a)^2) x := by
  simpa only [Pi.inv_def, neg_div, neg_neg] using!
    (((hasDerivAt_id' x).sub_const a).inv ha).neg

lemma pair_der {a b x : ℝ} (hab : b-a ≠ 0) (ha : x-a ≠ 0) (hb : x-b ≠ 0) :
    HasDerivAt (pair a b) (kernel a b x) x := by
  have dlog := ((((hasDerivAt_id' x).sub_const a).log ha).sub
    (((hasDerivAt_id' x).sub_const b).log hb)).const_mul (2 / (b-a))
  have he : kernel a b x = 1/(x-a)^2 + 1/(x-b)^2 + (2/(b-a)) * (1/(x-a) - 1/(x-b)) := by
    unfold kernel
    field_simp
    ring
  rw [he]
  exact ((single_der ha).add (single_der hb)).add dlog

lemma single_mid {a c h : ℝ} (hp : 0 < h) (ha : h < |c-a|) :
    2*h * (1/(c-a)^2) ≤ single a (c+h) - single a (c-h) := by
  apply midpoint (g := fun x => 1/(x-a)^2) hp
    (fun x hx => single_der (avoids ha hx)) (fun _ => by positivity)
  rintro u ⟨hu,huh⟩
  have hp' := avoids ha (y := c+u) ⟨by linarith,by linarith⟩
  have hm' := avoids ha (y := c-u) ⟨by linarith,by linarith⟩
  rw [div_pow, one_pow, div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (den' hu (huh.trans ha))

lemma pair_mid {a b c h : ℝ} (hab : b-a ≠ 0) (hp : 0 < h)
    (ha : h < |c-a|) (hb : h < |c-b|) :
    2*h * kernel a b c ≤ pair a b (c+h) - pair a b (c-h) := by
  apply midpoint (g := kernel a b) hp
    (fun x hx => pair_der hab (avoids ha hx) (avoids hb hx))
    (fun _ => by unfold kernel; positivity)
  rintro u ⟨hu,huh⟩
  have hu₁ : c+u ∈ Set.Icc (c-h) (c+h) := ⟨by linarith, by linarith⟩
  have hu₂ : c-u ∈ Set.Icc (c-h) (c+h) := ⟨by linarith, by linarith⟩
  have ha₁ := avoids ha hu₁
  have ha₂ := avoids ha hu₂
  have hb₁ := avoids hb hu₁
  have hb₂ := avoids hb hu₂
  unfold kernel
  rw [div_pow, div_mul_div_comm, ← sq ((b-a)^2)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [mul_mul_mul_comm, mul_pow]
  exact mul_le_mul (den' hu (huh.trans ha)) (den' hu (huh.trans hb)) (by positivity) (by positivity)

lemma single_inf {L : Filter ℝ} (h : L = atTop ∨ L = atBot) (a : ℝ) :
    Tendsto (single a) L (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => (x-a)⁻¹) L (𝓝 0) := by
    simp only [sub_eq_add_neg]
    rcases h with rfl|rfl
    · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
    · exact tendsto_inv_atBot_zero.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id)
  simpa only [neg_zero] using! hi.neg

lemma pair_inf {L : Filter ℝ} (h : L = atTop ∨ L = atBot) (a b : ℝ) :
    Tendsto (pair a b) L (𝓝 0) := by
  have ne (c : ℝ) : ∀ᶠ x in L, x-c ≠ 0 := by
    rcases h with rfl|rfl
    · exact (eventually_gt_atTop c).mono (fun x hx => sub_ne_zero.mpr hx.ne')
    · exact (eventually_lt_atBot c).mono (fun x hx => sub_ne_zero.mpr hx.ne)
  have hrat : Tendsto (fun x => (x-a)/(x-b)) L (𝓝 1) := by
    have e : Tendsto (fun x => 1 + (a-b) * single b x) L (𝓝 1) := by
      simpa only [mul_zero,add_zero] using ((single_inf h b).const_mul (a-b)).const_add 1
    refine e.congr' ?_
    filter_upwards [ne b] with x hx
    unfold single
    field_simp
    ring
  have hlog : Tendsto (fun x => Real.log (x-a) - Real.log (x-b)) L (𝓝 0) := by
    have e := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hrat
    rw [Real.log_one] at e
    refine e.congr' ?_
    filter_upwards [ne a, ne b] with x ha hb
    exact Real.log_div ha hb
  simpa only [add_zero,mul_zero] using!
    ((single_inf h a).add (single_inf h b)).add (hlog.const_mul (2 / (b-a)))

lemma jump {a b h : ℝ} (hp : 0 < h) (ha : h < b-a) :
    pair a b (a-h) - pair a b (a+h) ≤ 2/h := by
  let D := b-a
  have hD : h < D := ha
  have hd : 0 < D := hp.trans hD
  have hleft : 0 < D-h := by linarith
  have hcmp : D-h ≤ D+h := by linarith
  have hr := one_div_le_one_div_of_le hleft hcmp
  rw [one_div,one_div] at hr
  have hl := Real.log_le_log hleft hcmp
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2/D)
  unfold pair single
  rw [show a-h-a = -h by ring, show a+h-a = h by ring,
    show a-h-b = -(D+h) by dsimp [D]; ring,
    show a+h-b = -(D-h) by dsimp [D]; ring,
    Real.log_neg_eq_log, Real.log_neg_eq_log, Real.log_neg_eq_log,
    inv_neg, inv_neg, inv_neg, div_eq_mul_inv (2:ℝ) h]
  dsimp [D] at hr hm
  linarith only [hr,hm]

lemma pair_neg (a b x : ℝ) : pair a b x = -pair (-a) (-b) (-x) := by
  unfold pair single
  rw [show -x - -a = -(x-a) by ring, show -x - -b = -(x-b) by ring,
    show -b - -a = -(b-a) by ring, inv_neg, inv_neg, Real.log_neg_eq_log,
    Real.log_neg_eq_log, div_neg]
  ring

lemma jump_abs {a b h : ℝ} (hp : 0 < h) (ha : h < |a-b|) :
    pair a b (a-h) - pair a b (a+h) ≤ 2/h := by
  rcases lt_abs.mp ha with h1|h2
  · rw [pair_neg a b (a-h), pair_neg a b (a+h),
      show -(a-h) = -a+h by ring, show -(a+h) = -a-h by ring]
    have hg := jump (a := -a) (b := -b) hp (by linarith)
    linarith only [hg]
  · exact jump hp (by linarith)

lemma swap (a b x : ℝ) : pair b a x = pair a b x := by
  unfold pair
  rw [show a-b = -(b-a) by ring, div_neg]
  ring
end SharpSpacing

namespace Zeta23.MV.Adm

open SharpSpacing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ} (H : Adm freq δ)

include H

omit [Fintype ι] [DecidableEq ι] in
lemma half_lt {i j : ι} (hne : i ≠ j) : δ i / 2 < |freq i - freq j| := by
  linarith [H.pos i, H.le i j hne]

lemma sharp_sq (m : ι) :
    ∑ n ∈ univ.erase m, δ n / (freq m - freq n)^2 ≤ 4 / δ m := by
  let F := single (freq m)
  let J (i : ι) := F (freq i + δ i / 2) - F (freq i - δ i / 2)
  have hsum : ∑ i, J i ≤ 0 := telescope H F (fun x => 1/(x-freq m)^2)
    (fun _ hx => single_der (sub_ne_zero.mpr (hx m))) (fun _ => by positivity)
    (single_inf (Or.inl rfl) _) (single_inf (Or.inr rfl) _)
  have hJ : J m = -(4 / δ m) := by
    have hp := H.pos m
    dsimp [J,F,single]
    rw [show freq m + δ m / 2 - freq m = δ m/2 by ring,
      show freq m - δ m / 2 - freq m = -(δ m/2) by ring]
    field_simp; ring
  rw [← add_sum_erase univ J (mem_univ m),hJ] at hsum
  refine le_trans (b := ∑ i ∈ univ.erase m, J i) ?_ (by linarith only [hsum])
  refine sum_le_sum fun i hi => ?_
  have hp := H.pos i
  have hmid := single_mid (by positivity : 0 < δ i/2) (H.half_lt (ne_of_mem_erase hi))
  refine le_trans (le_of_eq ?_) hmid
  rw [show (freq m - freq i)^2 = (freq i - freq m)^2 by ring]
  ring

lemma sharp_four (m : ι) :
    ∑ n ∈ univ.erase m, δ n / (freq m - freq n)^4 ≤ 4 / (δ m)^3 := by
  have hp := H.pos m
  calc
    _ ≤ ∑ n ∈ univ.erase m, (δ n / (freq m - freq n)^2) / (δ m)^2 := by
      refine sum_le_sum fun n hn => ?_
      have hn' := H.pos n
      have hle := H.le m n (ne_of_mem_erase hn).symm
      have hs : (δ m)^2 ≤ (freq m - freq n)^2 := by
        nlinarith only [hp,hle,sq_abs (freq m - freq n)]
      have hs' : 0 < (freq m - freq n)^2 := lt_of_lt_of_le (by positivity) hs
      rw [div_div, show (freq m - freq n)^4 =
        (freq m - freq n)^2 * (freq m - freq n)^2 by ring]
      exact div_le_div_of_nonneg_left hn'.le (by positivity)
        (mul_le_mul_of_nonneg_left hs hs'.le)
    _ = (∑ n ∈ univ.erase m, δ n / (freq m - freq n)^2) / (δ m)^2 := by
      rw [Finset.sum_div]
    _ ≤ (4 / δ m) / (δ m)^2 := div_le_div_of_nonneg_right (H.sharp_sq m) (by positivity)
    _ = 4 / (δ m)^3 := by field_simp

/-- The two excluded intervals cost at most 4/δ each after scaling by
the squared distance between the poles. -/
lemma sharp_pair {l m : ι} (hlm : l ≠ m) :
    ∑ n ∈ (univ.erase l).erase m, δ n / ((freq n - freq l)^2 * (freq n - freq m)^2) ≤
      4 * (δ l + δ m) / (δ l * δ m * (freq l - freq m)^2) := by
  let F := pair (freq l) (freq m)
  let J (i : ι) := F (freq i + δ i / 2) - F (freq i - δ i / 2)
  have hsep : freq m - freq l ≠ 0 := sub_ne_zero.mpr (H.inj.ne hlm.symm)
  have hsum : ∑ i, J i ≤ 0 := telescope H F (kernel (freq l) (freq m))
    (fun _ hx => pair_der hsep (sub_ne_zero.mpr (hx l)) (sub_ne_zero.mpr (hx m)))
    (fun _ => by unfold kernel; positivity)
    (pair_inf (Or.inl rfl) _ _) (pair_inf (Or.inr rfl) _ _)
  have hpl := H.pos l
  have hpm := H.pos m
  have hJl : -(4 / δ l) ≤ J l := by
    have hj := jump_abs (by positivity : 0 < δ l/2) (H.half_lt hlm)
    rw [show 2/(δ l/2) = 4/δ l by field_simp; ring] at hj
    dsimp only [J,F]
    linarith only [hj]
  have hJm : -(4 / δ m) ≤ J m := by
    have hj := jump_abs (by positivity : 0 < δ m/2) (H.half_lt hlm.symm)
    rw [show 2/(δ m/2) = 4/δ m by field_simp; ring, SharpSpacing.swap (freq l) (freq m),
        SharpSpacing.swap (freq l) (freq m)] at hj
    dsimp only [J,F]
    linarith only [hj]
  rw [← add_sum_erase univ J (mem_univ l),
    ← add_sum_erase _ J (mem_erase.mpr ⟨hlm.symm,mem_univ m⟩)] at hsum
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hsep)).mp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ (univ.erase l).erase m, J n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hnm,hnl⟩ := mem_erase.mp hn
      have hpn := H.pos n
      have hmid := pair_mid hsep (by positivity : 0 < δ n/2) (H.half_lt (ne_of_mem_erase hnl))
        (H.half_lt hnm)
      refine le_trans (le_of_eq ?_) hmid
      unfold kernel
      ring
    _ ≤ 4/δ l + 4/δ m := by linarith only [hJl,hJm,hsum]
    _ = (freq m - freq l)^2 * (4 * (δ l + δ m) / (δ l * δ m * (freq l - freq m)^2)) := by
      rw [show (freq l - freq m)^2 = (freq m - freq l)^2 by ring]
      field_simp; ring

end Zeta23.MV.Adm
end

-- Quadratic and eigenvector arguments adapted from Anthropic Zeta23/MV,
-- Quadratic.lean and Eigen.lean (commit 182afbf851aa42a8ae78507be83f2356d3a33260)
-- via Prove2Me submissions 4b6b0985-68b0-447b-b951-aacda5b98ad2 and
-- 279ef2e2-b857-4ea0-856d-1865d058d1bb. New estimates below use sharp_four
-- and sharp_pair rather than the weaker spacing bounds of the original proof.
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-!
# MV step 1 — the quadratic-form bound `U ≤ 9 V` (arXiv:2203.14950 Thm 1.2 shape)

`U := Σ_{m≠n} δ_m^{3/2} δ_n^{1/2} t_m t_n/(freq m − freq n)²  ≤  9 Σ t_n² ` for nonneg `t`:
Cauchy–Schwarz `U² ≤ V·W`; `W = S + T` (diagonal/off-diagonal of the expanded square);
`S ≤ 4V` (σ=4 spacing); `T ≤ 8U` (two-point lemma); the quadratic inequality gives `U ≤ 9V`.
-/

noncomputable section
open Real Finset
open scoped BigOperators

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

/-- Swap the two layers of an `erase`-nested double sum. -/
lemma sum_erase_comm {M : Type*} [AddCommMonoid M] (F : ι → ι → M) :
    ∑ m, ∑ n ∈ Finset.univ.erase m, F m n = ∑ n, ∑ m ∈ Finset.univ.erase n, F m n := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun n => Finset.univ.erase n)]
  intro n m
  simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Swap the inner two layers of the distinct-triple sum (outer index `m` fixed). -/
lemma sum_erase_erase_comm {M : Type*} [AddCommMonoid M] (m : ι) (G : ι → ι → M) :
    ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m, G n l
      = ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m, G n l := by
  rw [Finset.sum_comm' (t' := Finset.univ.erase m)
    (s' := fun l => (Finset.univ.erase l).erase m)]
  intro n l
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, Ne.symm h3⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, Ne.symm h2⟩

end MV
end Zeta23
end

section
open Real Finset
open scoped BigOperators
open Zeta23
open MV
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

theorem Zeta23.MV.sharp_U (h : Adm freq δ) (t : ι → ℝ) (ht : ∀ r, 0 ≤ t r) :
    Uform freq δ t ≤ 9 * ∑ n, t n ^ 2 := by
  classical
  set V : ℝ := ∑ n, t n ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun n _ => sq_nonneg _
  set f : ι → ι → ℝ := fun m n => δ m * Real.sqrt (δ m) * t m / (freq m - freq n) ^ 2 with hf
  have hf0 : ∀ m n, 0 ≤ f m n := by
    intro m n
    have := (h.pos m).le
    have := ht m
    rw [hf]
    positivity
  set B : ι → ℝ := fun n => ∑ m ∈ Finset.univ.erase n, f m n with hB
  have hU0 : 0 ≤ Uform freq δ t := by
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro n _
    have h1 := (h.pos m).le
    have h2 := (h.pos n).le
    have h3 := ht m
    have h4 := ht n
    positivity
  have hUeq : Uform freq δ t = ∑ n, t n * (Real.sqrt (δ n) * B n) := by
    rw [Uform, sum_erase_comm (fun m n => δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * t m * t n
      / (freq m - freq n) ^ 2)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hB, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hf]
    ring
  set W : ℝ := ∑ n, δ n * B n ^ 2 with hW
  have hCS : Uform freq δ t ^ 2 ≤ V * W := by
    rw [hUeq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t (fun n => Real.sqrt (δ n) * B n)
    calc (∑ n, t n * (Real.sqrt (δ n) * B n)) ^ 2
        ≤ (∑ n, t n ^ 2) * ∑ n, (Real.sqrt (δ n) * B n) ^ 2 := hcs
      _ = V * W := by
          rw [hV, hW]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_pow, Real.sq_sqrt (h.pos n).le]
  -- expand W = S + T
  have hWeq : W = (∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n))
      + ∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
          δ n * (f m n * f l n) := by
    rw [hW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hB, sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ (fun l => δ n * (f m n * f l n)) hm]
  -- S ≤ 4 V
  have hS : (∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n)) ≤ 4 * V := by
    rw [← sum_erase_comm (fun m n => δ n * (f m n * f m n))]
    have hper : ∀ m ∈ (Finset.univ : Finset ι),
        ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n) ≤ 4 * t m ^ 2 := by
      intro m _
      have hδm := h.pos m
      have hss : Real.sqrt (δ m) * Real.sqrt (δ m) = δ m := Real.mul_self_sqrt hδm.le
      have e2 : ∀ n, δ n * (f m n * f m n)
          = (δ m ^ 3 * t m ^ 2) * (δ n / (freq m - freq n) ^ 4) := by
        intro n
        rw [hf]
        have e3 : ((freq m - freq n) ^ 2) * ((freq m - freq n) ^ 2)
            = (freq m - freq n) ^ 4 := by ring
        field_simp
        rw [Real.sq_sqrt hδm.le]
      calc ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n)
          = (δ m ^ 3 * t m ^ 2) * ∑ n ∈ Finset.univ.erase m, δ n / (freq m - freq n) ^ 4 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => e2 n
        _ ≤ (δ m ^ 3 * t m ^ 2) * (4 / δ m ^ 3) := by
            have hnn : 0 ≤ δ m ^ 3 * t m ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_left (h.sharp_four m) hnn
        _ = 4 * t m ^ 2 := by field_simp
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n)
        ≤ ∑ m, 4 * t m ^ 2 := Finset.sum_le_sum hper
      _ = 4 * V := by rw [hV, Finset.mul_sum]
  -- T ≤ 8 U
  have hT : (∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
        δ n * (f m n * f l n)) ≤ 8 * Uform freq δ t := by
    rw [← sum_erase_comm (fun m n => ∑ l ∈ (Finset.univ.erase n).erase m, δ n * (f m n * f l n))]
    have hswap : ∀ m : ι, ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m,
        δ n * (f m n * f l n)
        = ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m,
            δ n * (f m n * f l n) :=
      fun m => sum_erase_erase_comm m (fun n l => δ n * (f m n * f l n))
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m,
          δ n * (f m n * f l n)
        = ∑ m, ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m,
            δ n * (f m n * f l n) := Finset.sum_congr rfl fun m _ => hswap m
      _ ≤ ∑ m, ∑ l ∈ Finset.univ.erase m,
            (δ m * Real.sqrt (δ m) * t m) * (δ l * Real.sqrt (δ l) * t l)
              * (4 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2)) := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l hl => ?_
          have hlm : l ≠ m := Finset.ne_of_mem_erase hl
          have hc1 : 0 ≤ δ m * Real.sqrt (δ m) * t m := by
            have := (h.pos m).le; have := ht m; positivity
          have hc2 : 0 ≤ δ l * Real.sqrt (δ l) * t l := by
            have := (h.pos l).le; have := ht l; positivity
          have hexp : ∑ n ∈ (Finset.univ.erase l).erase m, δ n * (f m n * f l n)
              = (δ m * Real.sqrt (δ m) * t m) * (δ l * Real.sqrt (δ l) * t l)
                * ∑ n ∈ (Finset.univ.erase l).erase m,
                    δ n / ((freq n - freq l) ^ 2 * (freq n - freq m) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hnm : n ≠ m := Finset.ne_of_mem_erase hn
            have hnl : n ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hn)
            have h1 : freq n - freq m ≠ 0 := sub_ne_zero.2 fun hh => hnm (h.inj hh)
            have h2 : freq n - freq l ≠ 0 := sub_ne_zero.2 fun hh => hnl (h.inj hh)
            simp only [hf]
            rw [show (freq m - freq n) ^ 2 = (freq n - freq m) ^ 2 by ring,
              show (freq l - freq n) ^ 2 = (freq n - freq l) ^ 2 by ring]
            field_simp
          rw [hexp]
          exact mul_le_mul_of_nonneg_left (h.sharp_pair hlm) (mul_nonneg hc1 hc2)
      _ = ∑ m, ∑ l ∈ Finset.univ.erase m, 4 *
            (δ m * Real.sqrt (δ m) * Real.sqrt (δ l) * t m * t l / (freq m - freq l) ^ 2
              + δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl => ?_
          have hlm : l ≠ m := Finset.ne_of_mem_erase hl
          have hδl := h.pos l
          have hδm := h.pos m
          have hsl : Real.sqrt (δ l) * Real.sqrt (δ l) = δ l := Real.mul_self_sqrt hδl.le
          have hsm : Real.sqrt (δ m) * Real.sqrt (δ m) = δ m := Real.mul_self_sqrt hδm.le
          have hX : freq l - freq m ≠ 0 := sub_ne_zero.2 fun hh => hlm (h.inj hh)
          have hfe : (freq m - freq l) ^ 2 = (freq l - freq m) ^ 2 := by ring
          rw [hfe]
          field_simp
          ring
      _ = 4 * ((∑ m, ∑ l ∈ Finset.univ.erase m,
              δ m * Real.sqrt (δ m) * Real.sqrt (δ l) * t m * t l / (freq m - freq l) ^ 2)
            + ∑ m, ∑ l ∈ Finset.univ.erase m,
              δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 8 * Uform freq δ t := by
          have hsecond : (∑ m, ∑ l ∈ Finset.univ.erase m,
              δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2)
              = Uform freq δ t := by
            rw [sum_erase_comm (fun m l => δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m
              / (freq m - freq l) ^ 2)]
            rw [Uform]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            rw [show (freq m - freq l) ^ 2 = (freq l - freq m) ^ 2 by ring]
          rw [hsecond, Uform]
          ring
  -- assemble the quadratic inequality
  have hq : Uform freq δ t ^ 2 ≤ V * (4 * V + 8 * Uform freq δ t) := by
    calc Uform freq δ t ^ 2 ≤ V * W := hCS
      _ = V * ((∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n))
          + ∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
              δ n * (f m n * f l n)) := by rw [hWeq]
      _ ≤ V * (4 * V + 8 * Uform freq δ t) := by
          apply mul_le_mul_of_nonneg_left _ hV0
          exact add_le_add hS hT
  nlinarith [hU0, hV0, sq_nonneg (Uform freq δ t - 9 * V), sq_nonneg V,
    mul_nonneg hU0 hV0, mul_nonneg hV0 hV0]

end

-- Modified eigenvector estimate: the two terms now contribute 4 and 2 * 9.
section
open Real Finset Complex
open scoped BigOperators ComplexConjugate
open Zeta23
open MV
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

theorem Zeta23.MV.sharp_eigen (h : Adm freq δ) (u : ι → ℂ) (hu : ∑ n, ‖u n‖ ^ 2 = 1) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * u n
          = (μ : ℂ) * Complex.I * u m) :
    |μ| ≤ (47/10 : ℝ) := by
  classical
  set c : ι → ℝ := fun r => Real.sqrt (δ r) with hc
  have hcpos : ∀ r, 0 < c r := fun r => Real.sqrt_pos.2 (h.pos r)
  have hid := eigen_identityPrime h.inj c hcpos u μ heig
  have hsumid : μ ^ 2
      = (∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
        + 2 * ∑ m, ∑ n ∈ Finset.univ.erase m,
            c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2 := by
    calc μ ^ 2 = μ ^ 2 * ∑ m, ‖u m‖ ^ 2 := by rw [hu, mul_one]
      _ = ∑ m, μ ^ 2 * ‖u m‖ ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ m, ((∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
            + 2 * ∑ n ∈ Finset.univ.erase m,
                c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2) :=
          Finset.sum_congr rfl fun m _ => hid m
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS : (∑ m, ∑ n ∈ Finset.univ.erase m,
      (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2) ≤ 4 := by
    have e1 : ∀ m n, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2
        = (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) := by
      intro m n
      rw [hc]
      simp only [mul_pow, Real.sq_sqrt (h.pos m).le, Real.sq_sqrt (h.pos n).le,
        show (freq m - freq n) ^ 2 = (freq n - freq m) ^ 2 by ring]
      ring
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2
        = ∑ m, ∑ n ∈ Finset.univ.erase m, (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => e1 m n
      _ = ∑ n, ∑ m ∈ Finset.univ.erase n, (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) :=
          sum_erase_comm _
      _ = ∑ n, (δ n * ‖u n‖ ^ 2) * ∑ m ∈ Finset.univ.erase n, δ m / (freq n - freq m) ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ n, (δ n * ‖u n‖ ^ 2) * (4 / δ n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine mul_le_mul_of_nonneg_left (h.sharp_sq n) ?_
          have := (h.pos n).le
          positivity
      _ = ∑ n, 4 * ‖u n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hδn := (h.pos n).ne'
          field_simp
      _ = 4 := by rw [← Finset.mul_sum, hu, mul_one]
  have hT : |∑ m, ∑ n ∈ Finset.univ.erase m,
      c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| ≤ 9 := by
    have hper : ∀ m n : ι, |c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re
          / (freq m - freq n) ^ 2|
        ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖ / (freq m - freq n) ^ 2 := by
      intro m n
      have hre : |(u m * (starRingEnd ℂ) (u n)).re| ≤ ‖u m‖ * ‖u n‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
      have hcube : c m ^ 3 = δ m * Real.sqrt (δ m) := by
        rw [hc]
        calc Real.sqrt (δ m) ^ 3 = Real.sqrt (δ m) ^ 2 * Real.sqrt (δ m) := by ring
          _ = δ m * Real.sqrt (δ m) := by rw [Real.sq_sqrt (h.pos m).le]
      rw [abs_div, abs_of_nonneg (sq_nonneg (freq m - freq n)), abs_mul, hcube]
      have hnn : (0:ℝ) ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) := by
        have := (h.pos m).le
        have := (h.pos n).le
        positivity
      have h1 : |δ m * Real.sqrt (δ m) * (c n)| = δ m * Real.sqrt (δ m) * Real.sqrt (δ n) := by
        rw [hc, abs_of_nonneg hnn]
      rw [h1]
      calc δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * |(u m * (starRingEnd ℂ) (u n)).re|
            / (freq m - freq n) ^ 2
          ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * (‖u m‖ * ‖u n‖)
              / (freq m - freq n) ^ 2 := by gcongr
        _ = δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖
              / (freq m - freq n) ^ 2 := by ring
    calc |∑ m, ∑ n ∈ Finset.univ.erase m,
          c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2|
        ≤ ∑ m, |∑ n ∈ Finset.univ.erase m,
            c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, ∑ n ∈ Finset.univ.erase m,
            |c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| :=
          Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, ∑ n ∈ Finset.univ.erase m,
            δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖ / (freq m - freq n) ^ 2 :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hper m n
      _ = Uform freq δ (fun r => ‖u r‖) := rfl
      _ ≤ 9 * ∑ n, ‖u n‖ ^ 2 := sharp_U h _ fun r => norm_nonneg _
      _ = 9 := by rw [hu, mul_one]
  have hmain : μ ^ 2 ≤ 22 := by
    have h2 := abs_le.1 hT
    linarith [hS, h2.1, h2.2]
  nlinarith [abs_nonneg μ, sq_abs μ]

end

-- Transfer adapted from Yuxuan Xu, Prove2Me ca52a5ac-d5e8-41b7-8c3d-409a669f6856.
-- The new eigenvalue bound allows 3/2 after dividing by pi.
section
open scoped BigOperators ComplexConjugate
open OddGoldbach19

theorem circle_three_halves {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ δ : ι → ℝ) (v : ι → ℂ)
    (hpos : ∀ r, 0 < δ r) (hunit : ∀ r, δ r ≤ 1)
    (hgap : ∀ r s, r ≠ s → ∀ m : ℤ, δ r ≤ |θ r - θ s + m|) :
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else
      v r * conj (v s) /
        Complex.sin ((Real.pi : ℂ) * ((θ r - θ s : ℝ) : ℂ))‖ ≤
      (3/2) * ∑ r, ‖v r‖ ^ 2 / δ r := by
  classical
  have hreal : Zeta23.MVDiag (47/10 : ℝ) := Zeta23.MV.mvDiag_of_eigenBound (by
    intro κ _ _ freq gap h u hu μ heig
    exact Zeta23.MV.sharp_eigen h u hu μ heig)
  have h := cosecant_bound_of_cotangent_sharp (47/10 : ℝ)
    (fun κ _ _ t gap a hp hu hg => WeightedHilbert_cotangent_bound_of_real (47/10 : ℝ) hreal t gap a hp hu hg)
    θ δ v hpos hunit hgap
  have he : (∑ r, ∑ s, if r = s then (0 : ℂ) else
      v r * conj (v s) * ((Real.pi : ℂ) *
        (Complex.sin ((Real.pi : ℂ) * ((θ r - θ s : ℝ) : ℂ)))⁻¹)) =
      (Real.pi : ℂ) * ∑ r, ∑ s, if r = s then (0 : ℂ) else
        v r * conj (v s) / Complex.sin ((Real.pi : ℂ) * ((θ r - θ s : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    split_ifs <;> simp [div_eq_mul_inv]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  have hm : 0 ≤ ∑ r, ‖v r‖ ^ 2 / δ r := Finset.sum_nonneg (fun r _ => div_nonneg (sq_nonneg _) (hpos r).le)
  have hpi : (47/10 : ℝ) * (∑ r, ‖v r‖ ^ 2 / δ r) ≤ Real.pi * ((3/2) * ∑ r, ‖v r‖ ^ 2 / δ r) := by
    nlinarith [Real.pi_gt_d2]
  exact (mul_le_mul_iff_right₀ Real.pi_pos).1 (h.trans hpi)

end

-- Finite Fourier argument adapted to constant 3/2 from cm_beta
-- (8179bb54-4393-4c46-910f-797a7546eaa2) via Yuxuan Xu
-- (6acc556f-cc2a-4934-b457-d2eec96b18a2), Prove2Me, Apache-2.0.
open scoped BigOperators ComplexConjugate

namespace WeightedFourier

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * (t : ℂ) * Complex.I)

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [show (Real.pi : ℂ) * ((x+y : ℝ) : ℂ) * Complex.I =
    (Real.pi : ℂ) * x * Complex.I + (Real.pi : ℂ) * y * Complex.I by push_cast; ring]
  exact Complex.exp_add _ _

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  simp [phase, ← Complex.exp_conj, mul_assoc]

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, conj_phase]

lemma sine_phase (x : ℝ) :
    2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (x : ℂ)) = phase x - phase (-x) := by
  have h := Complex.two_sin (x := (Real.pi : ℂ) * (x : ℂ))
  have h' := congrArg (fun z : ℂ => Complex.I * z) h
  have he : phase (-x) = Complex.exp (-((Real.pi : ℂ) * (x : ℂ)) * Complex.I) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [he]
  unfold phase
  calc
    2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (x : ℂ)) =
        Complex.I * (2 * Complex.sin ((Real.pi : ℂ) * (x : ℂ))) := by ring
    _ = _ := by rw [h']; ring_nf; simp [Complex.I_sq]

lemma geometric_phase (N : ℕ) (x : ℝ)
    (hs : Complex.sin ((Real.pi : ℂ) * (x : ℂ)) ≠ 0) :
    (∑ n ∈ Finset.range N, phase (2 * (n : ℝ) * x)) =
      (phase ((2*(N : ℝ)-1)*x) - phase (-x)) /
        (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (x : ℂ))) := by
  apply (eq_div_iff (mul_ne_zero (by simp) hs)).mpr
  rw [Finset.sum_mul]
  have hstep (n : ℕ) : phase (2 * (n : ℝ) * x) *
      (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (x : ℂ))) =
      phase ((2*((n+1 : ℕ) : ℝ)-1)*x) - phase ((2*(n : ℝ)-1)*x) := by
    rw [sine_phase, mul_sub, ← phase_add, ← phase_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  simp_rw [hstep]
  simpa using Finset.sum_range_sub (fun n : ℕ => phase ((2*(n : ℝ)-1)*x)) N

lemma gram_pointwise {ι : Type} [Fintype ι] (θ : ι → ℝ) (v : ι → ℂ) (n : ℕ) :
    (‖∑ r, v r * phase (2*(n : ℝ)*θ r)‖ : ℂ)^2 =
      ∑ r, ∑ s, v r * conj (v s) * phase (2*(n : ℝ)*(θ r-θ s)) := by
  rw [← Complex.mul_conj']
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  rw [show 2*(n : ℝ)*(θ r-θ s) = 2*(n : ℝ)*θ r-2*(n : ℝ)*θ s by ring,
    phase_sub]
  ring

lemma gram_sum {ι : Type} [Fintype ι] (N : ℕ) (θ : ι → ℝ) (v : ι → ℂ) :
    ((∑ n ∈ Finset.range N, ‖∑ r, v r * phase (2*(n : ℝ)*θ r)‖^2 : ℝ) : ℂ) =
      ∑ r, ∑ s, v r * conj (v s) *
        ∑ n ∈ Finset.range N, phase (2*(n : ℝ)*(θ r-θ s)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, gram_pointwise]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

noncomputable def hilbert {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (v : ι → ℂ) : ℂ :=
  ∑ r, ∑ s, if r = s then 0 else
    v r * conj (v s) / Complex.sin ((Real.pi : ℂ) * ((θ r-θ s : ℝ) : ℂ))

lemma modulated_pair {ι : Type} (θ : ι → ℝ) (v : ι → ℂ) (t : ℝ) (r s : ι) :
    (v r * phase (t*θ r)) * conj (v s * phase (t*θ s)) =
      v r * conj (v s) * phase (t*(θ r-θ s)) := by
  rw [map_mul, show t*(θ r-θ s) = t*θ r-t*θ s by ring, phase_sub]
  ring

lemma offdiag_identity {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (θ : ι → ℝ) (v : ι → ℂ)
    (hs : ∀ r s, r ≠ s → Complex.sin ((Real.pi : ℂ) * ((θ r-θ s : ℝ) : ℂ)) ≠ 0) :
    (∑ r, ∑ s, if r = s then (0 : ℂ) else v r * conj (v s) *
      ∑ n ∈ Finset.range N, phase (2*(n : ℝ)*(θ r-θ s))) =
      (hilbert θ (fun r => v r * phase ((2*(N : ℝ)-1)*θ r)) -
        hilbert θ (fun r => v r * phase (-θ r))) / (2*Complex.I) := by
  unfold hilbert
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hmem
  by_cases hrs : r = s
  · simp [hrs]
  · simp only [hrs, ↓reduceIte]
    have hn (r : ι) : phase (-θ r) = phase ((-1)*θ r) := by congr 1; ring
    simp_rw [hn, modulated_pair]
    rw [geometric_phase N (θ r-θ s) (hs r s hrs)]
    have he : phase ((-1)*(θ r-θ s)) = phase (-(θ r-θ s)) := by congr 1; ring
    rw [he]
    field_simp

lemma offdiag_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (θ δ : ι → ℝ) (v : ι → ℂ) (C : ℝ)
    (hs : ∀ r s, r ≠ s → Complex.sin ((Real.pi : ℂ) * ((θ r-θ s : ℝ) : ℂ)) ≠ 0)
    (hH : ∀ w : ι → ℂ, ‖hilbert θ w‖ ≤ C * ∑ r, ‖w r‖^2 / δ r) :
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else v r * conj (v s) *
      ∑ n ∈ Finset.range N, phase (2*(n : ℝ)*(θ r-θ s))‖ ≤
        C * ∑ r, ‖v r‖^2 / δ r := by
  rw [offdiag_identity N θ v hs, norm_div]
  have ha := hH (fun r => v r * phase ((2*(N : ℝ)-1)*θ r))
  have hb := hH (fun r => v r * phase (-θ r))
  simp only [norm_mul, norm_phase, mul_one] at ha hb
  have ht := norm_sub_le
    (hilbert θ (fun r => v r * phase ((2*(N : ℝ)-1)*θ r)))
    (hilbert θ (fun r => v r * phase (-θ r)))
  norm_num [norm_mul, Complex.norm_I]
  linarith

lemma dual_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (θ δ : ι → ℝ) (v : ι → ℂ) (C : ℝ)
    (hs : ∀ r s, r ≠ s → Complex.sin ((Real.pi : ℂ) * ((θ r-θ s : ℝ) : ℂ)) ≠ 0)
    (hH : ∀ w : ι → ℂ, ‖hilbert θ w‖ ≤ C * ∑ r, ‖w r‖^2 / δ r) :
    (∑ n ∈ Finset.range N, ‖∑ r, v r * phase (2*(n : ℝ)*θ r)‖^2) ≤
      ∑ r, ((N : ℝ) + C / δ r) * ‖v r‖^2 := by
  let K (r s : ι) : ℂ := v r * conj (v s) *
    ∑ n ∈ Finset.range N, phase (2*(n : ℝ)*(θ r-θ s))
  have hd (r : ι) : K r r = (N : ℂ) * (‖v r‖ : ℂ)^2 := by
    simp only [K, sub_self, mul_zero, zero_mul, phase, Complex.ofReal_zero, Complex.exp_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.mul_conj']
    ring
  have hsplit (r s : ι) : K r s =
      (if r = s then (N : ℂ) * (‖v r‖ : ℂ)^2 else 0) +
        (if r = s then 0 else K r s) := by
    by_cases h : r = s
    · subst s; simp [hd]
    · simp [h]
  have he : ((∑ n ∈ Finset.range N, ‖∑ r, v r * phase (2*(n : ℝ)*θ r)‖^2 : ℝ) : ℂ) =
      ((N : ℝ) * ∑ r, ‖v r‖^2 : ℝ) +
      ∑ r, ∑ s, if r = s then (0 : ℂ) else K r s := by
    rw [gram_sum]
    change (∑ r, ∑ s, K r s) = _
    have he' : (∑ r, ∑ s, K r s) = ∑ r, ∑ s,
        ((if r = s then (N : ℂ) * (‖v r‖ : ℂ)^2 else 0) +
          (if r = s then 0 else K r s)) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hmem
      exact hsplit r s
    rw [he']
    simp only [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    push_cast
    rw [Finset.mul_sum]
  have ho := offdiag_bound N θ δ v C hs hH
  change ‖∑ r, ∑ s, if r = s then (0 : ℂ) else K r s‖ ≤ _ at ho
  have hm : 0 ≤ ∑ r, ‖v r‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : 0 ≤ ∑ n ∈ Finset.range N, ‖∑ r, v r * phase (2*(n : ℝ)*θ r)‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ht := norm_add_le (((N : ℝ) * ∑ r, ‖v r‖^2 : ℝ) : ℂ)
    (∑ r, ∑ s, if r = s then (0 : ℂ) else K r s)
  rw [← he] at ht
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hm)] at ht
  calc
    _ ≤ (N : ℝ) * ∑ r, ‖v r‖^2 + C * ∑ r, ‖v r‖^2 / δ r :=
      ht.trans (add_le_add le_rfl ho)
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring

lemma weighted_primal_of_dual {ι : Type} [Fintype ι]
    (N : ℕ) (M : ι → ℕ → ℂ) (w : ι → ℝ) (hw : ∀ r, 0 < w r)
    (hdual : ∀ v : ι → ℂ,
      (∑ n ∈ Finset.range N, ‖∑ r, v r * M r n‖^2) ≤ ∑ r, w r * ‖v r‖^2)
    (a : ℕ → ℂ) :
    (∑ r, ‖∑ n ∈ Finset.range N, a n * M r n‖^2 / w r) ≤
      ∑ n ∈ Finset.range N, ‖a n‖^2 := by
  classical
  let S (r : ι) : ℂ := ∑ n ∈ Finset.range N, a n * M r n
  let v (r : ι) : ℂ := conj (S r) / (w r : ℂ)
  let b (n : ℕ) : ℂ := ∑ r, v r * M r n
  let Q : ℝ := ∑ r, ‖S r‖^2 / w r
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun r _ => div_nonneg (sq_nonneg _) (hw r).le)
  have hmass : (∑ r, w r * ‖v r‖^2) = Q := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [v, norm_div, RCLike.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hw r)]
    field_simp
  have he : (∑ n ∈ Finset.range N, a n * b n) = (Q : ℂ) := by
    dsimp only [b]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    dsimp only [Q]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hfactor : (∑ n ∈ Finset.range N, a n * (v r * M r n)) = S r * v r := by
      dsimp only [S]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [hfactor]
    dsimp only [v]
    rw [← mul_div_assoc, Complex.mul_conj']
    push_cast
    rfl
  have hb := hdual v
  rw [hmass] at hb
  change (∑ n ∈ Finset.range N, ‖b n‖^2) ≤ Q at hb
  have hnorm : ‖∑ n ∈ Finset.range N, a n * b n‖ ≤
      ∑ n ∈ Finset.range N, ‖a n‖ * ‖b n‖ := by
    simpa only [norm_mul] using norm_sum_le (Finset.range N) (fun n => a n * b n)
  rw [he] at hnorm
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ] at hnorm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun n => ‖a n‖) (fun n => ‖b n‖)
  have hA : 0 ≤ ∑ n ∈ Finset.range N, ‖a n‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hprod := mul_le_mul_of_nonneg_left hb hA
  have hsq : Q^2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ * ‖b n‖)^2 :=
    pow_le_pow_left₀ hQ hnorm 2
  change Q ≤ _
  nlinarith

lemma primal_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (θ δ : ι → ℝ) (C : ℝ) (hC : 0 < C) (hδ : ∀ r, 0 < δ r)
    (hs : ∀ r s, r ≠ s → Complex.sin ((Real.pi : ℂ) * ((θ r-θ s : ℝ) : ℂ)) ≠ 0)
    (hH : ∀ w : ι → ℂ, ‖hilbert θ w‖ ≤ C * ∑ r, ‖w r‖^2 / δ r)
    (a : ℕ → ℂ) :
    (∑ r, ‖∑ n ∈ Finset.range N, a n * phase (2*(n : ℝ)*θ r)‖^2 /
      ((N : ℝ) + C / δ r)) ≤ ∑ n ∈ Finset.range N, ‖a n‖^2 := by
  apply weighted_primal_of_dual N (fun r n => phase (2*(n : ℝ)*θ r))
    (fun r => (N : ℝ) + C / δ r) _ _ a
  · intro r
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (div_pos hC (hδ r))
  · intro v
    exact dual_bound N θ δ v C hs hH

lemma sine_nonzero_of_gap (x d : ℝ) (hd : 0 < d)
    (hgap : ∀ m : ℤ, d ≤ |x + m|) :
    Complex.sin ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k hk
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hx : (x : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hp
    calc
      (Real.pi : ℂ) * (x : ℂ) = (k : ℂ) * (Real.pi : ℂ) := hk
      _ = _ := mul_comm _ _
  have hx' : x = (k : ℝ) := by exact_mod_cast hx
  have h := hgap (-k)
  simp only [hx', Int.cast_neg, add_neg_cancel, abs_zero] at h
  exact (not_le_of_gt hd) h

theorem nonuniform_from_circle {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (θ δ : ι → ℝ) (a : ℕ → ℂ)
    (hpos : ∀ r, 0 < δ r)
    (hgap : ∀ r s, r ≠ s → ∀ m : ℤ, δ r ≤ |θ r-θ s+m|)
    (hH : ∀ v : ι → ℂ,
      ‖∑ r, ∑ s, if r = s then (0 : ℂ) else
        v r * conj (v s) / Complex.sin ((Real.pi : ℂ) * ((θ r-θ s : ℝ) : ℂ))‖ ≤
          (3/2) * ∑ r, ‖v r‖^2 / δ r) :
    (∑ r, ‖∑ n ∈ Finset.range N,
      a n * Complex.exp (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*(θ r : ℂ))‖^2 /
      ((N : ℝ)+(3/2)/δ r)) ≤ ∑ n ∈ Finset.range N, ‖a n‖^2 := by
  have h := primal_bound N θ δ (3/2) (by norm_num) hpos
    (fun r s hrs => sine_nonzero_of_gap _ _ (hpos r) (hgap r s hrs)) hH a
  have he (n : ℕ) (r : ι) : phase (2*(n : ℝ)*θ r) =
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*(θ r : ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  simpa only [he] using h

end WeightedFourier

theorem WeightedFourier.nonuniform_bound
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (θ δ : ι → ℝ) (a : ℕ → ℂ)
    (hpos : ∀ r, 0 < δ r) (hunit : ∀ r, δ r ≤ 1)
    (hgap : ∀ r s, r ≠ s → ∀ m : ℤ, δ r ≤ |θ r-θ s+m|) :
    (∑ r, ‖∑ n ∈ Finset.range N,
      a n * Complex.exp (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*(θ r : ℂ))‖^2 /
      ((N : ℝ)+(3/2)/δ r)) ≤ ∑ n ∈ Finset.range N, ‖a n‖^2 := by
  exact WeightedFourier.nonuniform_from_circle N θ δ a hpos hgap
    (fun v => circle_three_halves θ δ v hpos hunit hgap)

open Finset

private lemma sieve_block_sum {A : Type*} [AddCommMonoid A] (M N : ℕ) (f : ℕ → A) :
    (∑ n ∈ Ioc M (M + N), f n) = ∑ n ∈ range N, f (M + 1 + n) := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
    show M + N + 1 - (M + 1) = N by omega]

private lemma norm_ebook_sieve (x : ℝ) : ‖Helfgott.ebook x‖ = 1 := by
  rw [Helfgott.ebook, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

-- Translating the summation interval by M + 1 contributes a single unit factor.
private lemma sieve_block_norm (M N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (t * n)‖ =
      ‖∑ n ∈ range N, a (M + 1 + n) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))‖ := by
  rw [sieve_block_sum]
  have h (n : ℕ) : Helfgott.ebook (t * ↑(M + 1 + n)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) *
        Helfgott.ebook (t * ↑(M + 1)) := by
    unfold Helfgott.ebook
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h, ← mul_assoc]
  rw [← sum_mul, norm_mul, norm_ebook_sieve, mul_one]

-- A lone sample has no upper bound on its separation parameter.
private lemma sieve_singleton (M N : ℕ) (a : ℕ → ℂ) (t d : ℝ) (hd : 0 < d) :
    ((N : ℝ) + 3 / 2 * d⁻¹)⁻¹ *
        ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (t * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  apply (inv_mul_le_iff₀ (by positivity : 0 < (N : ℝ) + 3 / 2 * d⁻¹)).mpr
  have hn := norm_sum_le (Ioc M (M + N)) (fun n => a n * Helfgott.ebook (t * n))
  simp only [norm_mul, norm_ebook_sieve, mul_one] at hn
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  calc
    _ ≤ (N : ℝ) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (Ioc M (M + N)) (fun _ => (1 : ℝ)) (fun n => ‖a n‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _)

theorem solution {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ *
        ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (α r * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  classical
  rcases lt_trichotomy s.card 1 with h | h | h
  · rw [card_eq_zero.mp (by omega : s.card = 0), sum_empty]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  · obtain ⟨r, rfl⟩ := card_eq_one.mp h
    rw [sum_singleton]
    exact sieve_singleton M N a (α r) (δ r) (hδ r (mem_singleton_self _))
  let e : Fin (Fintype.card ↥s) ≃ ↥s := (Fintype.equivFin _).symm
  have hu (i) : δ (e i) ≤ 1 := by
    obtain ⟨r, hr, hne⟩ := exists_mem_ne h (e i : ι)
    exact (hsep (e i) (e i).property r hr hne.symm).trans
      ((abs_sub_round _).trans (by norm_num))
  have hg (i j) (hne : i ≠ j) (m : ℤ) : δ (e i) ≤ |α (e i) - α (e j) + m| := by
    have ne : (e i : ι) ≠ (e j : ι) := fun eq => hne (e.injective (Subtype.ext eq))
    refine (hsep (e i) (e i).property (e j) (e j).property ne).trans ?_
    simpa only [Int.cast_neg, sub_neg_eq_add] using round_le (α (e i) - α (e j)) (-m)
  have H := WeightedFourier.nonuniform_bound N (fun i => α (e i)) (fun i => δ (e i))
    (fun n => a (M + 1 + n)) (fun i => hδ (e i) (e i).property) hu hg
  have he (f : ι → ℝ) : (∑ i, f (e i)) = ∑ r ∈ s, f r :=
    (e.sum_comp (fun r : ↥s => f r)).trans (s.sum_attach f)
  rw [← he, sieve_block_sum M N (fun n => ‖a n‖ ^ 2)]
  refine le_trans (le_of_eq ?_) H
  refine sum_congr rfl (fun i _ => ?_)
  rw [sieve_block_norm, mul_comm, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
