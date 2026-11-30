-- Prove2me | solution 1 for LargeCongestion.Poisson.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:09.12398+00:00
-- url     : https://prove2.me/submissions/2c3b1e17-fc87-4bc7-a46f-5b8874898f3b

import Mathlib
import Definitions.hex_e0.hex_fb.Def_LargeCongestion_Poisson_Supplement_Approximation
import Definitions.hex_f8.hex_85.Def_LargeCongestion_Poisson_Supplement_Norms

open LargeCongestion
open LargeCongestion.Poisson
open LargeCongestion.Poisson.Supplement

theorem solution {E T : Type*} [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]
    {N : ℕ} (G : WeightedGame E T N) (hG : G.Admissible)
    (D : E → ℝ → ℝ) (dmax cmin cmax L κ : ℝ)
    (hd : ∑ t, G.demands t ≤ dmax) (hmin : 0 < cmin) (hmax : cmin ≤ cmax)
    (hL : 0 ≤ L) (hderiv : HasCostDerivative G.cost D dmax)
    (hbounds : ∀ e x, x ∈ Set.Icc 0 dmax → cmin ≤ D e x ∧ D e x ≤ cmax)
    (hlip : ∀ e x z, x ∈ Set.Icc 0 dmax → z ∈ Set.Icc 0 dmax →
      |D e x - D e z| ≤ L * |x - z|)
    (hκ : ∀ t, ∀ s ∈ G.strategies t, (s.card : ℝ) ≤ κ)
    (σ : Fin N → Finset E → ℝ) (hσ : G.IsMNE σ)
    (yhat : T → Finset E → ℝ) (xhat : E → ℝ)
    (heq : IsWardrop G.strategies G.cost G.demands yhat xhat) :
    (∀ e, wL2Error G.mass σ e (xhat e) ≤ theta dmax cmin cmax L κ * Real.sqrt (maxU G.mass)) ∧
    ∀ y' x', IsWardrop G.strategies G.cost G.demands y' x' → x' = xhat := by
      have hsq : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → Real.sqrt (A + B) ≤ Real.sqrt A + Real.sqrt B := by
        intro A B hA hB
        have h1 : A + B ≤ (Real.sqrt A + Real.sqrt B)^2 := by
          have := Real.sq_sqrt hA
          have := Real.sq_sqrt hB
          have := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
          nlinarith
        calc Real.sqrt (A + B) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B)^2) := Real.sqrt_le_sqrt h1
          _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))
      obtain ⟨hSne, hcostc, hw⟩ := hG
      obtain ⟨⟨hσnn, hσout, hσsum⟩, hNE⟩ := hσ
      have hσ1 : ∀ i, ∑ s, σ i s = 1 := by
        intro i
        rw [← hσsum i]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s _ hs
        exact hσout i s hs
      have hsumw : ∑ i, G.mass i = ∑ t, G.demands t := by
        simp only [WeightedGame.demands, demand]
        rw [Finset.sum_comm]
        simp
      have hwsum : ∑ i, G.mass i ≤ dmax := hsumw ▸ hd
      have hwle : ∀ i, G.mass i ≤ maxU G.mass := fun i =>
        le_ciSup (Set.finite_range _).bddAbove i
      have hu0 : 0 ≤ maxU G.mass := Real.iSup_nonneg (fun i => (hw i).le)
      have hdmax0 : 0 ≤ dmax := le_trans (Finset.sum_nonneg (fun i _ => (hw i).le)) hwsum
      have hP0 : ∀ a : Fin N → Finset E, 0 ≤ wProb σ a := fun a =>
        Finset.prod_nonneg (fun i _ => hσnn i (a i))
      have master : ∀ h : Fin N → Finset E → ℝ,
          ∑ a : Fin N → Finset E, wProb σ a * ∏ k, h k (a k) = ∏ k, ∑ s, σ k s * h k s := by
        intro h
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [wProb, ← Finset.prod_mul_distrib]
      have E1 : ∑ a : Fin N → Finset E, wProb σ a = 1 := by
        have := master (fun _ _ => 1)
        simpa [hσ1] using this
      have E2 : ∀ j (φ : Finset E → ℝ),
          ∑ a : Fin N → Finset E, wProb σ a * φ (a j) = ∑ s, σ j s * φ s := by
        intro j φ
        have := master (fun k s => if k = j then φ s else 1)
        simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
        rw [this, Finset.prod_eq_single j]
        · simp
        · intro b _ hb; simp [hb, hσ1]
        · simp
      have E3 : ∀ j k, j ≠ k → ∀ φ ψ : Finset E → ℝ,
          ∑ a : Fin N → Finset E, wProb σ a * (φ (a j) * ψ (a k)) =
            (∑ s, σ j s * φ s) * (∑ s, σ k s * ψ s) := by
        intro j k hjk φ ψ
        have := master (fun l s => (if l = j then φ s else 1) * (if l = k then ψ s else 1))
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
        rw [this, Finset.prod_eq_mul j k hjk]
        · simp [hjk, Ne.symm hjk]
        · intro c _ hc; simp [hc.1, hc.2, hσ1]
        · simp
        · simp
      set u := maxU G.mass with hu_def
      set w := G.mass with hw_def
      let ind : E → Finset E → ℝ := fun e s => if e ∈ s then 1 else 0
      let p : Fin N → E → ℝ := fun i e => ∑ s, σ i s * ind e s
      have hp01 : ∀ i e, 0 ≤ p i e ∧ p i e ≤ 1 := by
        intro i e
        constructor
        · exact Finset.sum_nonneg (fun s _ => mul_nonneg (hσnn i s) (by simp only [ind]; split_ifs <;> norm_num))
        · rw [← hσ1 i]
          exact Finset.sum_le_sum (fun s _ => by
            simp only [ind]; split_ifs <;> nlinarith [hσnn i s])
      have cent : ∀ j e, ∑ s, σ j s * (ind e s - p j e) = 0 := by
        intro j e
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ1, one_mul, p]
        ring
      have cov : ∀ e j k, ∑ a : Fin N → Finset E, wProb σ a * ((ind e (a j) - p j e) * (ind e (a k) - p k e))
          = if j = k then p j e * (1 - p j e) else 0 := by
        intro e j k
        by_cases hjk : j = k
        · subst hjk
          rw [if_pos rfl, E2 j (fun s => (ind e s - p j e) * (ind e s - p j e))]
          have : ∀ s, σ j s * ((ind e s - p j e) * (ind e s - p j e)) =
              σ j s * ind e s * (1 - 2 * p j e) + σ j s * (p j e)^2 := by
            intro s; simp only [ind]; split_ifs <;> ring
          simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hσ1]
          simp only [p]; ring
        · rw [if_neg hjk, E3 j k hjk (fun s => ind e s - p j e) (fun s => ind e s - p k e), cent, zero_mul]
      have var : ∀ e (J : Finset (Fin N)),
          ∑ a : Fin N → Finset E, wProb σ a * (∑ j ∈ J, w j * (ind e (a j) - p j e))^2
            ≤ u * (∑ j ∈ J, w j) / 4 := by
        intro e J
        have h1 : ∀ a : Fin N → Finset E, wProb σ a * (∑ j ∈ J, w j * (ind e (a j) - p j e))^2 =
            ∑ j ∈ J, ∑ k ∈ J, w j * w k * (wProb σ a * ((ind e (a j) - p j e) * (ind e (a k) - p k e))) := by
          intro a
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          ring
        simp only [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ j ∈ J, ∑ a : Fin N → Finset E, ∑ k ∈ J, w j * w k *
            (wProb σ a * ((ind e (a j) - p j e) * (ind e (a k) - p k e))) = w j * w j * (p j e * (1 - p j e)) := by
          intro j hj
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, cov]
          simp [hj]
        rw [Finset.sum_congr rfl h2, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := hwle j
        have := hw j
        have hq : p j e * (1 - p j e) ≤ 1/4 := by nlinarith [sq_nonneg (p j e - 1/2)]
        have hq0 : 0 ≤ p j e * (1 - p j e) := mul_nonneg (hp01 j e).1 (by linarith [(hp01 j e).2])
        have : w j * (p j e * (1 - p j e)) ≤ u * (1/4) := by nlinarith
        nlinarith
      have mean0 : ∀ e (J : Finset (Fin N)),
          ∑ a : Fin N → Finset E, wProb σ a * (∑ j ∈ J, w j * (ind e (a j) - p j e)) = 0 := by
        intro e J
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have := E2 j (fun s => w j * (ind e s - p j e))
        rw [show ∑ a : Fin N → Finset E, wProb σ a * (w j * (ind e (a j) - p j e)) =
          ∑ a : Fin N → Finset E, wProb σ a * (w j * (ind e (a j) - p j e)) from rfl, this]
        simp only [mul_left_comm _ (w j), ← Finset.mul_sum, cent, mul_zero]
      have mono : ∀ (f f' : ℝ → ℝ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ dmax →
          (∀ t ∈ Set.Icc 0 dmax, HasDerivWithinAt f (f' t) (Set.Icc 0 dmax) t) →
          (∀ t ∈ Set.Icc a b, 0 ≤ f' t) → f a ≤ f b := by
        intro f f' a b ha hab hb hf hf'
        have hsub : Set.Icc a b ⊆ Set.Icc 0 dmax := Set.Icc_subset_Icc ha hb
        have hmono : MonotoneOn f (Set.Icc a b) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := f')
          · exact fun t ht => (hf t (hsub ht)).continuousWithinAt.mono hsub
          · intro t ht
            rw [interior_Icc] at ht ⊢
            exact (hf t (hsub (Set.Ioo_subset_Icc_self ht))).mono (Set.Ioo_subset_Icc_self.trans hsub)
          · intro t ht
            rw [interior_Icc] at ht
            exact hf' t (Set.Ioo_subset_Icc_self ht)
        exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      have hgd : ∀ e (k c x : ℝ), ∀ t ∈ Set.Icc 0 dmax,
          HasDerivWithinAt (fun t => G.cost e t - k * t + c * (t - x)^2)
            (D e t - k + c * (2 * (t - x))) (Set.Icc 0 dmax) t := by
        intro e k c x t ht
        have h1 := hderiv e t ht
        have h2 : HasDerivAt (fun t => k * t) k t := by
          simpa using (hasDerivAt_id t).const_mul k
        have h3 : HasDerivAt (fun t => c * (t - x)^2) (c * (2 * (t - x))) t := by
          simpa using (((hasDerivAt_id t).sub_const x).pow 2).const_mul c
        exact (h1.sub h2.hasDerivWithinAt).add h3.hasDerivWithinAt
      have hgdn : ∀ e (k c x : ℝ), ∀ t ∈ Set.Icc 0 dmax,
          HasDerivWithinAt (fun t => -(G.cost e t - k * t + c * (t - x)^2))
            (-(D e t - k + c * (2 * (t - x)))) (Set.Icc 0 dmax) t :=
        fun e k c x t ht => (hgd e k c x t ht).neg
      have lipC : ∀ e a b, 0 ≤ a → a ≤ b → b ≤ dmax →
          cmin * (b - a) ≤ G.cost e b - G.cost e a ∧ G.cost e b - G.cost e a ≤ cmax * (b - a) := by
        intro e a b ha hab hb
        constructor
        · have := mono _ _ a b ha hab hb (hgd e cmin 0 0) (fun t ht => by
            have := (hbounds e t ⟨ha.trans ht.1, ht.2.trans hb⟩).1; simp; linarith)
          simp at this; linarith
        · have := mono _ _ a b ha hab hb (hgdn e cmax 0 0) (fun t ht => by
            have := (hbounds e t ⟨ha.trans ht.1, ht.2.trans hb⟩).2; simp; linarith)
          simp at this; linarith
      have taylor : ∀ e x z, x ∈ Set.Icc 0 dmax → z ∈ Set.Icc 0 dmax →
          |G.cost e z - G.cost e x - D e x * (z - x)| ≤ L / 2 * (z - x)^2 := by
        intro e x z hx hz
        rw [abs_le]
        rcases le_total x z with hxz | hzx
        · have hl : ∀ t ∈ Set.Icc x z, |D e t - D e x| ≤ L * (t - x) := fun t ht => by
            have := hlip e t x ⟨hx.1.trans ht.1, ht.2.trans hz.2⟩ hx
            rwa [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - x)] at this
          have h1 := mono _ _ x z hx.1 hxz hz.2 (hgdn e (D e x) (-(L/2)) x) (fun t ht => by
            have := (abs_le.mp (hl t ht)).2; nlinarith)
          have h2 := mono _ _ x z hx.1 hxz hz.2 (hgd e (D e x) (L/2) x) (fun t ht => by
            have := (abs_le.mp (hl t ht)).1; nlinarith)
          simp only [sub_self] at h1 h2
          constructor <;> nlinarith
        · have hl : ∀ t ∈ Set.Icc z x, |D e t - D e x| ≤ L * (x - t) := fun t ht => by
            have := hlip e t x ⟨hz.1.trans ht.1, ht.2.trans hx.2⟩ hx
            rwa [abs_of_nonpos (by linarith [ht.2] : t - x ≤ 0), neg_sub] at this
          have h1 := mono _ _ z x hz.1 hzx hx.2 (hgdn e (D e x) (L/2) x) (fun t ht => by
            have := (abs_le.mp (hl t ht)).2; nlinarith)
          have h2 := mono _ _ z x hz.1 hzx hx.2 (hgd e (D e x) (-(L/2)) x) (fun t ht => by
            have := (abs_le.mp (hl t ht)).1; nlinarith)
          simp only [sub_self] at h1 h2
          constructor <;> nlinarith
      let x : E → ℝ := fun e => ∑ j, w j * p j e
      have hindw : ∀ e (s : Finset E) j, (if e ∈ s then w j else 0) = w j * p j e + w j * (ind e s - p j e) := by
        intro e s j; simp only [ind]; split_ifs <;> ring
      have hδ : ∀ i e, |wExpect σ (fun a => G.cost e (wConditionalLoad w i a e)) - G.cost e (x e)|
          ≤ cmax * u + L * u * dmax / 8 := by
        intro i e
        set J := Finset.univ.erase i with hJ
        set m := w i + ∑ j ∈ J, w j * p j e with hm
        set Y : (Fin N → Finset E) → ℝ := fun a => ∑ j ∈ J, w j * (ind e (a j) - p j e) with hY
        have hsumJ : w i + ∑ j ∈ J, w j = ∑ j, w j := Finset.add_sum_erase _ w (Finset.mem_univ i)
        have hΛ : ∀ a, wConditionalLoad w i a e = m + Y a := by
          intro a
          simp only [wConditionalLoad, hm, hY, hindw e _ _, Finset.sum_add_distrib]
          rw [← hJ]; ring
        have hΛr : ∀ a, m + Y a ∈ Set.Icc 0 dmax := by
          intro a
          rw [← hΛ a]
          simp only [wConditionalLoad, Set.mem_Icc]
          have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (if e ∈ a j then w j else 0) :=
            Finset.sum_nonneg (fun j _ => by split_ifs <;> linarith [hw j])
          have h2 : ∑ j ∈ Finset.univ.erase i, (if e ∈ a j then w j else 0) ≤ ∑ j ∈ J, w j :=
            Finset.sum_le_sum (fun j _ => by split_ifs <;> linarith [hw j])
          constructor <;> linarith [hw i]
        have hmr : m ∈ Set.Icc 0 dmax := by
          have h1 : 0 ≤ ∑ j ∈ J, w j * p j e :=
            Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (hp01 j e).1)
          have h2 : ∑ j ∈ J, w j * p j e ≤ ∑ j ∈ J, w j :=
            Finset.sum_le_sum (fun j _ => by nlinarith [hw j, (hp01 j e).2])
          constructor <;> linarith [hw i]
        have hxm : x e = m - w i * (1 - p i e) := by
          simp only [x, hm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          ring
        have step1 : wExpect σ (fun a => G.cost e (wConditionalLoad w i a e)) - G.cost e m =
            ∑ a, wProb σ a * (G.cost e (m + Y a) - G.cost e m - D e m * Y a) := by
          have : ∑ a, wProb σ a * (G.cost e (m + Y a) - G.cost e m - D e m * Y a) =
              ∑ a, wProb σ a * G.cost e (m + Y a) - (∑ a, wProb σ a) * G.cost e m
                - D e m * ∑ a, wProb σ a * Y a := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun a _ => ?_); ring
          rw [this, E1, show ∑ a, wProb σ a * Y a = 0 from mean0 e J]
          simp only [wExpect, hΛ]; ring
        have step2 : |wExpect σ (fun a => G.cost e (wConditionalLoad w i a e)) - G.cost e m|
            ≤ L * u * dmax / 8 := by
          rw [step1]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have h3 : ∑ a, |wProb σ a * (G.cost e (m + Y a) - G.cost e m - D e m * Y a)| ≤
              L / 2 * ∑ a, wProb σ a * (Y a)^2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun a _ => ?_)
            rw [abs_mul, abs_of_nonneg (hP0 a)]
            have := taylor e m (m + Y a) hmr (hΛr a)
            simp only [add_sub_cancel_left] at this
            nlinarith [hP0 a]
          have h4 := var e J
          have h5 : u * (∑ j ∈ J, w j) / 4 ≤ u * dmax / 4 := by
            have : ∑ j ∈ J, w j ≤ dmax := by linarith [hw i]
            nlinarith
          have h6 : 0 ≤ L / 2 := by linarith
          calc _ ≤ L / 2 * ∑ a, wProb σ a * (Y a)^2 := h3
            _ ≤ L / 2 * (u * dmax / 4) := mul_le_mul_of_nonneg_left (h4.trans h5) h6
            _ = L * u * dmax / 8 := by ring
        have hxr : 0 ≤ x e := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (hp01 j e).1)
        have hxle : x e ≤ m := by rw [hxm]; nlinarith [hw i, (hp01 i e).2]
        have step3 := lipC e (x e) m hxr hxle hmr.2
        have step3' : |G.cost e m - G.cost e (x e)| ≤ cmax * u := by
          rw [abs_le]
          have h7 : m - x e ≤ u := by rw [hxm]; nlinarith [hwle i, hw i, (hp01 i e).1]
          constructor <;> nlinarith
        calc _ = |(wExpect σ (fun a => G.cost e (wConditionalLoad w i a e)) - G.cost e m)
                + (G.cost e m - G.cost e (x e))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ L * u * dmax / 8 + cmax * u := add_le_add step2 step3'
          _ = _ := by ring
      set δ := cmax * u + L * u * dmax / 8 with hδdef
      have hδ0 : 0 ≤ δ := by
        have : 0 ≤ cmax * u := mul_nonneg (by linarith) hu0
        have : 0 ≤ L * u * dmax := mul_nonneg (mul_nonneg hL hu0) hdmax0
        linarith
      have hind : ∀ (c : E → ℝ) (s : Finset E), ∑ e, c e * ind e s = ∑ e ∈ s, c e := by
        intro c s; simp [ind, Finset.sum_ite_mem]
      have hindt : ∀ (c : E → ℝ) (s : Finset E) (r : ℝ), ∑ e, c e * (if e ∈ s then r else 0) = r * ∑ e ∈ s, c e := by
        intro c s r
        rw [← hind c s, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp only [ind]; split_ifs <;> ring
      have hxexp : ∀ c : E → ℝ, ∑ e, c e * x e = ∑ i, w i * ∑ s, σ i s * ∑ e ∈ s, c e := by
        intro c
        simp only [x, p, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        trans w j * (σ j s * ∑ e, c e * ind e s)
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e _ => ?_); ring
        · rw [hind, Finset.mul_sum, Finset.mul_sum]
      have hfeasexp : ∀ (c : E → ℝ) y' x', IsFeasible G.strategies G.demands y' x' →
          ∑ e, c e * x' e = ∑ t, ∑ s ∈ G.strategies t, y' t s * ∑ e ∈ s, c e := by
        intro c y' x' hf
        simp only [hf.2.2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hindt, Finset.mul_sum]
      have hdM : ∀ M : T → ℝ, ∑ t, G.demands t * M t = ∑ i, w i * M (G.playerType i) := by
        intro M
        simp only [WeightedGame.demands, demand, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [hw_def]
      have hfr : ∀ y' x', IsFeasible G.strategies G.demands y' x' → ∀ e, x' e ∈ Set.Icc 0 dmax := by
        intro y' x' hf e
        rw [hf.2.2]
        constructor
        · exact Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun s hs => by
            split_ifs <;> linarith [hf.2.1 t s hs]))
        · refine le_trans ?_ hd
          refine Finset.sum_le_sum (fun t _ => ?_)
          rw [hf.1 t]
          exact Finset.sum_le_sum (fun s hs => by split_ifs <;> linarith [hf.2.1 t s hs])
      have lowerF : ∀ (c : E → ℝ) (M : T → ℝ), (∀ t, ∀ s ∈ G.strategies t, M t ≤ ∑ e ∈ s, c e) →
          ∀ y' x', IsFeasible G.strategies G.demands y' x' → ∑ t, G.demands t * M t ≤ ∑ e, c e * x' e := by
        intro c M hM y' x' hf
        rw [hfeasexp c y' x' hf]
        refine Finset.sum_le_sum (fun t _ => ?_)
        rw [hf.1 t, Finset.sum_mul]
        exact Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hM t s hs) (hf.2.1 t s hs))
      have hσS : ∀ i (f : Finset E → ℝ), ∑ s, σ i s * f s = ∑ s ∈ G.strategies (G.playerType i), σ i s * f s := by
        intro i f
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s _ hs
        rw [hσout i s hs, zero_mul]
      have lowerσ : ∀ (c : E → ℝ) (M : T → ℝ), (∀ t, ∀ s ∈ G.strategies t, M t ≤ ∑ e ∈ s, c e) →
          ∑ t, G.demands t * M t ≤ ∑ e, c e * x e := by
        intro c M hM
        rw [hdM, hxexp]
        refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le)
        rw [hσS, ← mul_one (M _), ← hσsum i, Finset.mul_sum]
        exact Finset.sum_le_sum (fun s hs => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hM _ s hs) (hσnn i s))
      have upperW : ∀ y' x', IsWardrop G.strategies G.cost G.demands y' x' →
          ∃ M : T → ℝ, (∀ t, ∀ s ∈ G.strategies t, M t ≤ ∑ e ∈ s, G.cost e (x' e)) ∧
            ∑ e, G.cost e (x' e) * x' e ≤ ∑ t, G.demands t * M t := by
        intro y' x' hW
        have := fun t => Finset.exists_min_image (G.strategies t) (fun s => ∑ e ∈ s, G.cost e (x' e)) (hSne t)
        choose smin hsminS hsmin using this
        refine ⟨fun t => ∑ e ∈ smin t, G.cost e (x' e), fun t s hs => hsmin t s hs, ?_⟩
        rw [hfeasexp _ y' x' hW.1]
        refine Finset.sum_le_sum (fun t _ => ?_)
        rw [hW.1.1 t, Finset.sum_mul]
        refine Finset.sum_le_sum (fun s hs => ?_)
        rcases (hW.1.2.1 t s hs).lt_or_eq with hpos | hzero
        · exact mul_le_mul_of_nonneg_left (hW.2 t s hs (smin t) (hsminS t) hpos) hpos.le
        · rw [← hzero]; simp
      have hε : ∀ i, ∀ s ∈ G.strategies (G.playerType i), ∀ s' ∈ G.strategies (G.playerType i),
          0 < σ i s → ∑ e ∈ s, G.cost e (x e) ≤ ∑ e ∈ s', G.cost e (x e) + 2 * κ * δ := by
        intro i s hs s' hs' hpos
        have h1 : ∑ e ∈ s, G.cost e (x e) ≤
            ∑ e ∈ s, wExpect σ (fun a => G.cost e (wConditionalLoad w i a e)) + s.card * δ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun e _ => by linarith [(abs_le.mp (hδ i e)).1])
        have h2 : ∑ e ∈ s', wExpect σ (fun a => G.cost e (wConditionalLoad w i a e)) ≤
            ∑ e ∈ s', G.cost e (x e) + s'.card * δ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun e _ => by linarith [(abs_le.mp (hδ i e)).2])
        have h3 := hNE i s hs s' hs' hpos
        have h4 := hκ _ s hs
        have h5 := hκ _ s' hs'
        have : ((s.card : ℝ) + s'.card) * δ ≤ (2 * κ) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ0
        nlinarith
      have upperσ : ∃ M : T → ℝ, (∀ t, ∀ s ∈ G.strategies t, M t ≤ ∑ e ∈ s, G.cost e (x e)) ∧
          ∑ e, G.cost e (x e) * x e ≤ ∑ t, G.demands t * M t + 2 * κ * δ * ∑ i, w i := by
        have := fun t => Finset.exists_min_image (G.strategies t) (fun s => ∑ e ∈ s, G.cost e (x e)) (hSne t)
        choose smin hsminS hsmin using this
        refine ⟨fun t => ∑ e ∈ smin t, G.cost e (x e), fun t s hs => hsmin t s hs, ?_⟩
        rw [hdM, hxexp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hA : ∑ s, σ i s * ∑ e ∈ s, G.cost e (x e) ≤
            ∑ e ∈ smin (G.playerType i), G.cost e (x e) + 2 * κ * δ := by
          rw [hσS, ← mul_one (_ + 2 * κ * δ), ← hσsum i, Finset.mul_sum]
          refine Finset.sum_le_sum (fun s hs => ?_)
          rcases (hσnn i s).lt_or_eq with hpos | hzero
          · rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hε i s hs _ (hsminS _) hpos) hpos.le
          · rw [← hzero]; simp
        have := mul_le_mul_of_nonneg_left hA (hw i).le
        linarith
      have strong : ∀ e a b, a ∈ Set.Icc 0 dmax → b ∈ Set.Icc 0 dmax →
          cmin * (a - b)^2 ≤ (G.cost e a - G.cost e b) * (a - b) := by
        intro e a b ha hb
        rcases le_total a b with hab | hba
        · have := (lipC e a b ha.1 hab hb.2).1
          nlinarith
        · have := (lipC e b a hb.1 hba ha.2).1
          nlinarith
      have hκu : 0 ≤ κ * u := by
        by_cases hN : Nonempty (Fin N)
        · obtain ⟨i⟩ := hN
          obtain ⟨s, hs⟩ := hSne (G.playerType i)
          have := hκ _ s hs
          have : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
          exact mul_nonneg (by linarith) hu0
        · haveI : IsEmpty (Fin N) := not_nonempty_iff.mp hN
          have : u = 0 := by rw [hu_def]; exact Real.iSup_of_isEmpty _
          rw [this, mul_zero]
      have hxr : ∀ e, x e ∈ Set.Icc 0 dmax := by
        intro e
        constructor
        · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j).le (hp01 j e).1)
        · refine le_trans ?_ hwsum
          exact Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (hw j).le (hp01 j e).2)
      set K := κ * dmax * (2 * cmax + L * dmax / 4) with hK
      have hgap : ∀ e, cmin * (x e - xhat e)^2 ≤ K * u := by
        intro e
        obtain ⟨M, hM, hup⟩ := upperσ
        have h1 := lowerF (fun e => G.cost e (x e)) M hM yhat xhat heq.1
        obtain ⟨M', hM', hup'⟩ := upperW yhat xhat heq
        have h2 := lowerσ (fun e => G.cost e (xhat e)) M' hM'
        have hsum : ∑ e', cmin * (x e' - xhat e')^2 ≤
            ∑ e', (G.cost e' (x e') - G.cost e' (xhat e')) * (x e' - xhat e') :=
          Finset.sum_le_sum (fun e' _ => strong e' _ _ (hxr e') (hfr _ _ heq.1 e'))
        have hexp : ∑ e', (G.cost e' (x e') - G.cost e' (xhat e')) * (x e' - xhat e') =
            (∑ e', G.cost e' (x e') * x e' - ∑ e', G.cost e' (x e') * xhat e') +
            (∑ e', G.cost e' (xhat e') * xhat e' - ∑ e', G.cost e' (xhat e') * x e') := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e' _ => ?_); ring
        have hsingle : cmin * (x e - xhat e)^2 ≤ ∑ e', cmin * (x e' - xhat e')^2 :=
          Finset.single_le_sum (f := fun e' => cmin * (x e' - xhat e')^2)
            (fun e' _ => mul_nonneg hmin.le (sq_nonneg _)) (Finset.mem_univ e)
        have hfin : 2 * κ * δ * ∑ i, w i ≤ K * u := by
          have e1 : 2 * κ * δ * ∑ i, w i = (κ * u) * (2 * cmax + L * dmax / 4) * ∑ i, w i := by
            rw [hδdef]; ring
          have e2 : K * u = (κ * u) * (2 * cmax + L * dmax / 4) * dmax := by rw [hK]; ring
          rw [e1, e2]
          have : 0 ≤ 2 * cmax + L * dmax / 4 := by
            have := mul_nonneg hL hdmax0
            linarith
          exact mul_le_mul_of_nonneg_left hwsum (mul_nonneg hκu this)
        linarith
      constructor
      · intro e
        have hload : ∀ a : Fin N → Finset E, wLoad w a e - xhat e =
            (∑ j, w j * (ind e (a j) - p j e)) + (x e - xhat e) := by
          intro a
          simp only [wLoad, hindw e _ _, Finset.sum_add_distrib, x]
          ring
        have hE : wExpect σ (fun a => (wLoad w a e - xhat e)^2) =
            ∑ a, wProb σ a * (∑ j, w j * (ind e (a j) - p j e))^2 + (x e - xhat e)^2 := by
          simp only [wExpect, hload]
          have : ∀ a : Fin N → Finset E, wProb σ a * ((∑ j, w j * (ind e (a j) - p j e)) + (x e - xhat e))^2
              = wProb σ a * (∑ j, w j * (ind e (a j) - p j e))^2
                + 2 * (x e - xhat e) * (wProb σ a * (∑ j, w j * (ind e (a j) - p j e)))
                + (x e - xhat e)^2 * wProb σ a := by intro a; ring
          simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, E1, mean0 e Finset.univ]
          ring
        have hV := var e Finset.univ
        have hV' : ∑ a, wProb σ a * (∑ j, w j * (ind e (a j) - p j e))^2 ≤ dmax / 4 * u := by
          have : u * (∑ j, w j) ≤ u * dmax := mul_le_mul_of_nonneg_left hwsum hu0
          linarith
        have hV0 : 0 ≤ ∑ a, wProb σ a * (∑ j, w j * (ind e (a j) - p j e))^2 :=
          Finset.sum_nonneg (fun a _ => mul_nonneg (hP0 a) (sq_nonneg _))
        have hG' : (x e - xhat e)^2 ≤ K / cmin * u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hmin]
          linarith [hgap e]
        unfold wL2Error theta
        rw [hE]
        calc _ ≤ Real.sqrt (∑ a, wProb σ a * (∑ j, w j * (ind e (a j) - p j e))^2)
                + Real.sqrt ((x e - xhat e)^2) := hsq _ _ hV0 (sq_nonneg _)
          _ ≤ Real.sqrt (dmax / 4 * u) + Real.sqrt (K / cmin * u) :=
              add_le_add (Real.sqrt_le_sqrt hV') (Real.sqrt_le_sqrt hG')
          _ = _ := by
              rw [Real.sqrt_mul' _ hu0, Real.sqrt_mul' _ hu0, hK]; ring
      · intro y' x' hW'
        funext e
        obtain ⟨M1, hM1, hup1⟩ := upperW y' x' hW'
        obtain ⟨M2, hM2, hup2⟩ := upperW yhat xhat heq
        have h1 := lowerF (fun e => G.cost e (x' e)) M1 hM1 yhat xhat heq.1
        have h2 := lowerF (fun e => G.cost e (xhat e)) M2 hM2 y' x' hW'.1
        have hsum : ∑ e', cmin * (x' e' - xhat e')^2 ≤
            ∑ e', (G.cost e' (x' e') - G.cost e' (xhat e')) * (x' e' - xhat e') :=
          Finset.sum_le_sum (fun e' _ => strong e' _ _ (hfr _ _ hW'.1 e') (hfr _ _ heq.1 e'))
        have hexp : ∑ e', (G.cost e' (x' e') - G.cost e' (xhat e')) * (x' e' - xhat e') =
            (∑ e', G.cost e' (x' e') * x' e' - ∑ e', G.cost e' (x' e') * xhat e') +
            (∑ e', G.cost e' (xhat e') * xhat e' - ∑ e', G.cost e' (xhat e') * x' e') := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e' _ => ?_); ring
        have hsingle : cmin * (x' e - xhat e)^2 ≤ ∑ e', cmin * (x' e' - xhat e')^2 :=
          Finset.single_le_sum (f := fun e' => cmin * (x' e' - xhat e')^2)
            (fun e' _ => mul_nonneg hmin.le (sq_nonneg _)) (Finset.mem_univ e)
        have h0 : cmin * (x' e - xhat e)^2 ≤ 0 := by linarith
        have h00 : (x' e - xhat e)^2 ≤ 0 := by
          by_contra hc
          have := mul_pos hmin (lt_of_not_ge hc)
          linarith
        have : x' e - xhat e = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm h00 (sq_nonneg _))
        linarith
