-- Prove2me | solution 1 for BHTOpinion.Approx.Supplement.theorem1_almost_all_proper
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:47:38.935558+00:00
-- url     : https://prove2.me/submissions/4051398a-c792-4e05-af99-dc2a5c1cac2c

import Mathlib
import Definitions.hex_8e.hex_45.Def_BHTOpinion_Approx_Discrete

open BHTOpinion
open BHTOpinion.Approx
set_option maxHeartbeats 0

theorem solution (n : ℕ) :
    ∀ᵐ x₀ : Fin n → ℝ ∂MeasureTheory.volume,
      ∃ x : ℝ → Fin n → ℝ, x 0 = x₀ ∧ BHTOpinion.Approx.IsProperDiscreteSolution x := by
        classical
        let g : ℝ → ℝ := fun a => if |a| < 1 then a else 0
        have hgneg : ∀ a : ℝ, g (-a) = -g a := by
          intro a
          dsimp [g]
          rw [abs_neg]
          split_ifs <;> ring
        have hg : ∀ a b : ℝ, (g a - g b) * (a - b) ≤ (a - b) ^ 2 := by
          intro a b
          by_cases ha : |a| < 1 <;> by_cases hb : |b| < 1 <;> simp only [g, ha, hb, ite_true, ite_false]
          · nlinarith
          · obtain ⟨hal, har⟩ := abs_lt.mp ha
            by_cases hbp : 0 ≤ b
            · rw [abs_of_nonneg hbp] at hb
              have hm := mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ b - a by linarith)
              nlinarith
            · rw [abs_of_neg (lt_of_not_ge hbp)] at hb
              have hm := mul_nonneg (show 0 ≤ -b by linarith) (show 0 ≤ a - b by linarith)
              nlinarith
          · obtain ⟨hbl, hbr⟩ := abs_lt.mp hb
            by_cases hap : 0 ≤ a
            · rw [abs_of_nonneg hap] at ha
              have hm := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a - b by linarith)
              nlinarith
            · rw [abs_of_neg (lt_of_not_ge hap)] at ha
              have hm := mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ b - a by linarith)
              nlinarith
          · nlinarith [sq_nonneg (a - b)]
        have hrepr : ∀ p : Fin n → ℝ, ∀ i, discreteRhs p i = ∑ j, g (p j - p i) := by
          intro p i
          unfold discreteRhs
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j hj
          dsimp [g]
          rw [abs_sub_comm (p j) (p i)]
        have honeSided : ∀ p q : Fin n → ℝ,
            -(n : ℝ) * (∑ i, (p i - q i) ^ 2) ≤
              ∑ i, (p i - q i) * (discreteRhs p i - discreteRhs q i) := by
          intro p q
          let D : Fin n → ℝ := fun i => p i - q i
          let K : Fin n → Fin n → ℝ := fun i j => g (p j - p i) - g (q j - q i)
          let T : ℝ := ∑ i, ∑ j, D i * K i j
          have hk : ∀ i j, K j i = -K i j := by
            intro i j
            dsimp [K]
            rw [show p i - p j = -(p j - p i) by ring,
              show q i - q j = -(q j - q i) by ring, hgneg, hgneg]
            ring
          have hT : T = ∑ i, (p i - q i) *
              (discreteRhs p i - discreteRhs q i) := by
            simp only [T, D, K, hrepr, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
          have hswap : (∑ i, ∑ j, D j * K i j) = -T := by
            calc
              (∑ i, ∑ j, D j * K i j) = ∑ i, ∑ j, D i * K j i := Finset.sum_comm
              _ = ∑ i, ∑ j, -(D i * K i j) := by
                apply Finset.sum_congr rfl
                intro i hi
                apply Finset.sum_congr rfl
                intro j hj
                rw [hk j i]
                ring
              _ = -T := by simp [T]
          have hsym : (∑ i, ∑ j, (D i - D j) * K i j) = 2 * T := by
            simp only [sub_mul, Finset.sum_sub_distrib]
            rw [hswap]
            change T - -T = 2 * T
            ring
          have hpair : ∀ i j, -(D i - D j) ^ 2 ≤ (D i - D j) * K i j := by
            intro i j
            have hh := hg (p j - p i) (q j - q i)
            have he : (p j - p i) - (q j - q i) = D j - D i := by dsimp [D]; ring
            rw [he] at hh
            change K i j * (D j - D i) ≤ (D j - D i) ^ 2 at hh
            nlinarith
          have hsumineq : -(∑ i, ∑ j, (D i - D j) ^ 2) ≤ 2 * T := by
            rw [← hsym]
            simpa only [Finset.sum_neg_distrib] using
              Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
          have hsquares : (∑ i, ∑ j, (D i - D j) ^ 2) =
              2 * (n : ℝ) * (∑ i, (D i) ^ 2) - 2 * (∑ i, D i) ^ 2 := by
            simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
            ring
          rw [hsquares] at hsumineq
          rw [← hT]
          change -(n : ℝ) * (∑ i, D i ^ 2) ≤ T
          nlinarith [sq_nonneg (∑ i, D i)]
        have hswitch_jump : ∀ (v : Fin n → ℝ) (i j : Fin n) (σ : ℝ), i ≠ j → |σ| = 1 →
            0 ≤ σ * (v i - v j) →
            (∑ k, v k ^ 2) + 2 ≤
              ∑ k, (v k + (if k = i then σ else 0) - (if k = j then σ else 0)) ^ 2 := by
          intro v i j σ hij hσ hcross
          have hpoint : ∀ k : Fin n,
              (v k + (if k = i then σ else 0) - (if k = j then σ else 0)) ^ 2 - v k ^ 2 =
                (if k = i then 2 * σ * v i + σ ^ 2 else 0) +
                (if k = j then -2 * σ * v j + σ ^ 2 else 0) := by
            intro k
            by_cases hki : k = i
            · subst k
              simp only [ite_true, if_neg hij]
              ring
            · by_cases hkj : k = j
              · subst k
                simp only [if_neg (Ne.symm hij), ite_true]
                ring
              · simp only [if_neg hki, if_neg hkj]
                ring
          have hsum : (∑ k, (v k + (if k = i then σ else 0) - (if k = j then σ else 0)) ^ 2) -
              (∑ k, v k ^ 2) = 2 * σ * (v i - v j) + 2 * σ ^ 2 := by
            rw [← Finset.sum_sub_distrib]
            simp_rw [hpoint]
            simp only [Finset.sum_add_distrib]
            simp
            ring
          have hsquare : σ ^ 2 = 1 := by
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ with h | h <;> rw [h] <;> norm_num
          rw [hsquare] at hsum
          linarith
        have hnoZeno : ∀ (t V : ℕ → ℝ) (C M : ℝ), 0 < C →
            (∀ k, V k ≤ M) →
            (∀ k, V k + 2 - C * (t (k + 1) - t k) ≤ V (k + 1)) →
            Filter.Tendsto t Filter.atTop Filter.atTop := by
          intro t V C M hC hV hstep
          have hsum : ∀ k : ℕ, V 0 + 2 * (k : ℝ) - C * (t k - t 0) ≤ V k := by
            intro k
            induction k with
            | zero => simp
            | succ k hk =>
              have hh := hstep k
              push_cast
              nlinarith
          apply Filter.tendsto_atTop.mpr
          intro b
          obtain ⟨N, hN⟩ := exists_nat_gt ((C * (b - t 0) + M - V 0) / 2)
          refine Filter.eventually_atTop.mpr ⟨N, ?_⟩
          intro k hk
          have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hsumk := hsum k
          have hVk := hV k
          by_contra h
          have hp : 0 < C * (b - t k) := mul_pos hC (sub_pos.mpr (lt_of_not_ge h))
          nlinarith
        have hnoZeno_velocity : ∀ (t : ℕ → ℝ) (v w : ℕ → Fin n → ℝ), Monotone t →
            (∀ k i, |v k i| ≤ (n : ℝ)) → (∀ k i, |w k i| ≤ (n : ℝ)) →
            (∀ k, (∑ i, v k i ^ 2) + 2 ≤ ∑ i, w k i ^ 2) →
            (∀ k i, |v (k + 1) i - w k i| ≤ 2 * (n : ℝ) ^ 2 * (t (k + 1) - t k)) →
            Filter.Tendsto t Filter.atTop Filter.atTop := by
          intro t v w hmono hv hw hjump htravel
          let V : ℕ → ℝ := fun k => ∑ i, v k i ^ 2
          have hV : ∀ k, V k ≤ (n : ℝ) ^ 3 := by
            intro k
            calc
              V k ≤ ∑ _ : Fin n, (n : ℝ) ^ 2 := by
                apply Finset.sum_le_sum
                intro i hi
                have hh := hv k i
                nlinarith [sq_abs (v k i), abs_nonneg (v k i)]
              _ = (n : ℝ) ^ 3 := by simp; ring
          apply hnoZeno t V (4 * (n : ℝ) ^ 4 + 1) ((n : ℝ) ^ 3) (by positivity) hV
          intro k
          have hδ : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (hmono (Nat.le_succ k))
          have hpoint : ∀ i, w k i ^ 2 - v (k + 1) i ^ 2 ≤
              4 * (n : ℝ) ^ 3 * (t (k + 1) - t k) := by
            intro i
            have hsumabs : |w k i + v (k + 1) i| ≤ 2 * (n : ℝ) :=
              (abs_add_le _ _).trans (by linarith [hw k i, hv (k + 1) i])
            calc
              w k i ^ 2 - v (k + 1) i ^ 2 ≤ |w k i ^ 2 - v (k + 1) i ^ 2| := le_abs_self _
              _ = |v (k + 1) i - w k i| * |w k i + v (k + 1) i| := by
                rw [show w k i ^ 2 - v (k + 1) i ^ 2 =
                  -(v (k + 1) i - w k i) * (w k i + v (k + 1) i) by ring, abs_mul, abs_neg]
              _ ≤ (2 * (n : ℝ) ^ 2 * (t (k + 1) - t k)) * (2 * (n : ℝ)) :=
                mul_le_mul (htravel k i) hsumabs (abs_nonneg _) (by positivity)
              _ = 4 * (n : ℝ) ^ 3 * (t (k + 1) - t k) := by ring
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hpoint i)
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at hsum
          have hj := hjump k
          dsimp [V]
          nlinarith
        have hbackward_energy : ∀ (x y : ℝ → Fin n → ℝ) (a b : ℝ), a ≤ b →
            ContinuousOn x (Set.Icc a b) → ContinuousOn y (Set.Icc a b) →
            (∀ t ∈ Set.Ioo a b, HasDerivAt x (discreteRhs (x t)) t) →
            (∀ t ∈ Set.Ioo a b, HasDerivAt y (discreteRhs (y t)) t) →
            Real.exp (2 * (n : ℝ) * a) * (∑ i, (x a i - y a i) ^ 2) ≤
              Real.exp (2 * (n : ℝ) * b) * (∑ i, (x b i - y b i) ^ 2) := by
          intro x y a b hab hxc hyc hxd hyd
          let Q : ℝ → ℝ := fun t => ∑ i, (x t i - y t i) ^ 2
          let S : ℝ → ℝ := fun t => ∑ i, (x t i - y t i) *
            (discreteRhs (x t) i - discreteRhs (y t) i)
          let E : ℝ → ℝ := fun t => Real.exp (2 * (n : ℝ) * t) * Q t
          have hQd : ∀ t ∈ Set.Ioo a b, HasDerivAt Q (2 * S t) t := by
            intro t ht
            have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
                HasDerivAt (fun u => (x u i - y u i) ^ 2)
                  (2 * (x t i - y t i) *
                    (discreteRhs (x t) i - discreteRhs (y t) i)) t := by
              intro i hi
              simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using
                (((hasDerivAt_pi.mp (hxd t ht)) i).fun_sub ((hasDerivAt_pi.mp (hyd t ht)) i)).fun_pow 2
            have hh := HasDerivAt.sum hi
            simpa only [Q, S, Finset.sum_fn, Finset.mul_sum, mul_assoc] using hh
          have hEd : ∀ t ∈ Set.Ioo a b,
              HasDerivAt E (Real.exp (2 * (n : ℝ) * t) * (2 * (n : ℝ) * Q t + 2 * S t)) t := by
            intro t ht
            have he : HasDerivAt (fun u : ℝ => Real.exp (2 * (n : ℝ) * u))
                (Real.exp (2 * (n : ℝ) * t) * (2 * (n : ℝ))) t := by
              simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 * (n : ℝ))).exp
            have hh : HasDerivAt E
                (Real.exp (2 * (n : ℝ) * t) * (2 * (n : ℝ)) * Q t +
                  Real.exp (2 * (n : ℝ) * t) * (2 * S t)) t := he.mul (hQd t ht)
            have heq : Real.exp (2 * (n : ℝ) * t) * (2 * (n : ℝ)) * Q t +
                Real.exp (2 * (n : ℝ) * t) * (2 * S t) =
                Real.exp (2 * (n : ℝ) * t) * (2 * (n : ℝ) * Q t + 2 * S t) := by ring
            rw [heq] at hh
            exact hh
          have hEc : ContinuousOn E (Set.Icc a b) := by
            dsimp [E, Q]
            fun_prop
          have hm : MonotoneOn E (Set.Icc a b) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hEc
            · intro t ht
              rw [interior_Icc] at ht
              exact (hEd t ht).differentiableAt.differentiableWithinAt
            · intro t ht
              rw [interior_Icc] at ht
              rw [(hEd t ht).deriv]
              apply mul_nonneg (Real.exp_pos _).le
              have hh : -(n : ℝ) * Q t ≤ S t := honeSided (x t) (y t)
              linarith
          exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
        have hfinite_backward : ∀ (x y : ℝ → Fin n → ℝ) (bad : Finset ℝ) (a b : ℝ), a ≤ b →
            ContinuousOn x (Set.Icc a b) → ContinuousOn y (Set.Icc a b) →
            (∀ t ∈ Set.Ioo a b, t ∉ bad →
              HasDerivAt x (discreteRhs (x t)) t ∧
              HasDerivAt y (discreteRhs (y t)) t) →
            Real.exp (2 * (n : ℝ) * a) * (∑ i, (x a i - y a i) ^ 2) ≤
              Real.exp (2 * (n : ℝ) * b) * (∑ i, (x b i - y b i) ^ 2) := by
          intro x y bad
          induction bad using Finset.induction_on with
          | empty =>
            intro a b hab hxc hyc hd
            exact hbackward_energy x y a b hab hxc hyc
              (fun t ht => (hd t ht (by simp)).1) (fun t ht => (hd t ht (by simp)).2)
          | @insert p bad hp ih =>
            intro a b hab hxc hyc hd
            by_cases hpa : p ≤ a
            · apply ih a b hab hxc hyc
              intro t ht hnot
              apply hd t ht
              simp only [Finset.mem_insert, not_or]
              exact ⟨ne_of_gt (lt_of_le_of_lt hpa ht.1), hnot⟩
            by_cases hbp : b ≤ p
            · apply ih a b hab hxc hyc
              intro t ht hnot
              apply hd t ht
              simp only [Finset.mem_insert, not_or]
              exact ⟨ne_of_lt (lt_of_lt_of_le ht.2 hbp), hnot⟩
            have hap : a < p := lt_of_not_ge hpa
            have hpb : p < b := lt_of_not_ge hbp
            have hl := ih a p hap.le
              (hxc.mono (fun t ht => ⟨ht.1, le_trans ht.2 hpb.le⟩))
              (hyc.mono (fun t ht => ⟨ht.1, le_trans ht.2 hpb.le⟩))
              (fun t ht hnot => hd t ⟨ht.1, lt_trans ht.2 hpb⟩ (by
                simp only [Finset.mem_insert, not_or]
                exact ⟨ne_of_lt ht.2, hnot⟩))
            have hr := ih p b hpb.le
              (hxc.mono (fun t ht => ⟨le_trans hap.le ht.1, ht.2⟩))
              (hyc.mono (fun t ht => ⟨le_trans hap.le ht.1, ht.2⟩))
              (fun t ht hnot => hd t ⟨lt_trans hap ht.1, ht.2⟩ (by
                simp only [Finset.mem_insert, not_or]
                exact ⟨ne_of_gt ht.1, hnot⟩))
            exact hl.trans hr
        have hfinite_backward_unique : ∀ (x y : ℝ → Fin n → ℝ) (bad : Finset ℝ) (a b : ℝ), a ≤ b →
            ContinuousOn x (Set.Icc a b) → ContinuousOn y (Set.Icc a b) →
            (∀ t ∈ Set.Ioo a b, t ∉ bad →
              HasDerivAt x (discreteRhs (x t)) t ∧
              HasDerivAt y (discreteRhs (y t)) t) →
            x b = y b → x a = y a := by
          intro x y bad a b hab hxc hyc hd heq
          have hh := hfinite_backward x y bad a b hab hxc hyc hd
          rw [heq] at hh
          simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, mul_zero] at hh
          have hQ : (∑ i, (x a i - y a i) ^ 2) ≤ 0 := by
            by_contra hQ
            have hp := mul_pos (Real.exp_pos (2 * (n : ℝ) * a)) (lt_of_not_ge hQ)
            linarith
          funext i
          have hi : (x a i - y a i) ^ 2 ≤ ∑ j, (x a j - y a j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x a j - y a j)) (Finset.mem_univ i)
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans hQ) (sq_nonneg _)))
        have hbackward_dist : ∀ (x y : ℝ → Fin n → ℝ) (bad : Finset ℝ) (t : ℝ), 0 ≤ t →
            ContinuousOn x (Set.Icc 0 t) → ContinuousOn y (Set.Icc 0 t) →
            (∀ u ∈ Set.Ioo 0 t, u ∉ bad →
              HasDerivAt x (discreteRhs (x u)) u ∧
              HasDerivAt y (discreteRhs (y u)) u) →
            dist (x 0) (y 0) ≤ Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * t) * dist (x t) (y t) := by
          intro x y bad t ht hxc hyc hd
          have he := hfinite_backward x y bad 0 t ht hxc hyc hd
          simp only [mul_zero, Real.exp_zero, one_mul] at he
          let d := dist (x t) (y t)
          have hdnonneg : 0 ≤ d := dist_nonneg
          have hs : (∑ i, (x t i - y t i) ^ 2) ≤ (n : ℝ) * d ^ 2 := by
            calc
              (∑ i, (x t i - y t i) ^ 2) ≤ ∑ _ : Fin n, d ^ 2 := by
                apply Finset.sum_le_sum
                intro i hi
                have hi' : |x t i - y t i| ≤ d := by
                  simpa only [Real.dist_eq] using (dist_le_pi_dist (x t) (y t) i)
                nlinarith [abs_nonneg (x t i - y t i), sq_abs (x t i - y t i)]
              _ = (n : ℝ) * d ^ 2 := by simp
          have he' : (∑ i, (x 0 i - y 0 i) ^ 2) ≤
              Real.exp (2 * (n : ℝ) * t) * (n : ℝ) * d ^ 2 :=
            he.trans (by nlinarith [mul_le_mul_of_nonneg_left hs (Real.exp_pos (2 * (n : ℝ) * t)).le])
          have hroot : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
          have hexp : Real.exp (2 * (n : ℝ) * t) = Real.exp ((n : ℝ) * t) ^ 2 := by
            rw [show 2 * (n : ℝ) * t = (n : ℝ) * t + (n : ℝ) * t by ring, Real.exp_add, pow_two]
          have hc : 0 ≤ Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * t) * d := by positivity
          apply (dist_pi_le_iff hc).mpr
          intro i
          rw [Real.dist_eq]
          have hi : (x 0 i - y 0 i) ^ 2 ≤ ∑ j, (x 0 j - y 0 j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x 0 j - y 0 j)) (Finset.mem_univ i)
          have hsq : |x 0 i - y 0 i| ^ 2 ≤
              (Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * t) * d) ^ 2 := by
            rw [sq_abs, mul_pow, mul_pow, hroot]
            rw [hexp] at he'
            nlinarith
          nlinarith [abs_nonneg (x 0 i - y 0 i)]
        have hbackward_dist_ordered : ∀ (x y : ℝ → Fin n → ℝ)
            (badx bady : Finset ℝ) (t s M : ℝ), 0 ≤ t → t ≤ s → s ≤ M →
            LipschitzOnWith (n : NNReal) x (Set.Icc 0 t) →
            LipschitzOnWith (n : NNReal) y (Set.Icc 0 s) →
            (∀ u ∈ Set.Ioo 0 t, u ∉ badx → HasDerivAt x (discreteRhs (x u)) u) →
            (∀ u ∈ Set.Ioo 0 s, u ∉ bady → HasDerivAt y (discreteRhs (y u)) u) →
            dist (x 0) (y 0) ≤
              (Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * M) * (1 + (n : ℝ))) *
                dist (t, x t) (s, y s) := by
          intro x y badx bady t s M ht hts hsM hx hy hxd hyd
          have he := hbackward_dist x y (badx ∪ bady) t ht hx.continuousOn
            (hy.continuousOn.mono (by intro u hu; exact ⟨hu.1, hu.2.trans hts⟩))
            (fun u hu hnot => by
              simp only [Finset.mem_union, not_or] at hnot
              exact ⟨hxd u hu hnot.1, hyd u ⟨hu.1, hu.2.trans_le hts⟩ hnot.2⟩)
          let D := dist (t, x t) (s, y s)
          have hDt : dist s t ≤ D := by
            rw [dist_comm]
            exact le_max_left _ _
          have hDp : dist (x t) (y s) ≤ D := le_max_right _ _
          have hyt : dist (y s) (y t) ≤ (n : ℝ) * dist s t := by
            simpa only [NNReal.coe_natCast] using
              hy.dist_le_mul s ⟨ht.trans hts, le_rfl⟩ t ⟨ht, hts⟩
          have hdist : dist (x t) (y t) ≤ (1 + (n : ℝ)) * D := by
            calc
              dist (x t) (y t) ≤ dist (x t) (y s) + dist (y s) (y t) := dist_triangle _ _ _
              _ ≤ D + (n : ℝ) * D := add_le_add hDp
                (hyt.trans (mul_le_mul_of_nonneg_left hDt (Nat.cast_nonneg n)))
              _ = (1 + (n : ℝ)) * D := by ring
          have hC : Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * t) ≤
              Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * M) := by
            gcongr
            exact hts.trans hsM
          calc
            dist (x 0) (y 0) ≤ Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * t) * dist (x t) (y t) := he
            _ ≤ Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * M) * ((1 + (n : ℝ)) * D) :=
              mul_le_mul hC hdist (by positivity) (by positivity)
            _ = _ := by dsimp [D]; ring
        let Partial : ℝ → (ℝ → Fin n → ℝ) → Prop := fun t x =>
          0 ≤ t ∧ LipschitzOnWith (n : NNReal) x (Set.Icc 0 t) ∧
            ∃ bad : Finset ℝ, ∀ u ∈ Set.Ioo 0 t, u ∉ bad →
              HasDerivAt x (discreteRhs (x u)) u
        let reachable : Set (ℝ × (Fin n → ℝ)) := {q | ∃ x, Partial q.1 x ∧ x q.1 = q.2}
        let initial : (ℝ × (Fin n → ℝ)) → (Fin n → ℝ) := fun q =>
          if h : q ∈ reachable then (Classical.choose h) 0 else 0
        have hinitial : ∀ (t : ℝ) (x : ℝ → Fin n → ℝ), Partial t x →
            initial (t, x t) = x 0 := by
          intro t x hx
          have hq : (t, x t) ∈ reachable := ⟨x, hx, rfl⟩
          dsimp only [initial]
          rw [dif_pos hq]
          let y := Classical.choose hq
          have hy : Partial t y ∧ y t = x t := Classical.choose_spec hq
          obtain ⟨badx, hbadx⟩ := hx.2.2
          obtain ⟨bady, hbady⟩ := hy.1.2.2
          exact hfinite_backward_unique y x (bady ∪ badx) 0 t hx.1 hy.1.2.1.continuousOn
            hx.2.1.continuousOn (fun u hu hnot => by
              simp only [Finset.mem_union, not_or] at hnot
              exact ⟨hbady u hu hnot.1, hbadx u hu hnot.2⟩) hy.2
        have hinitial_lipschitz : ∀ M : ℝ,
            LipschitzOnWith
              (Real.toNNReal (Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * M) * (1 + (n : ℝ))))
              initial (reachable ∩ {q | q.1 ≤ M}) := by
          intro M
          apply LipschitzOnWith.of_dist_le'
          rintro ⟨t, p⟩ ⟨hqp, htM⟩ ⟨s, q⟩ ⟨hrq, hsM⟩
          obtain ⟨x, hx, hxp⟩ := hqp
          obtain ⟨y, hy, hyq⟩ := hrq
          change x t = p at hxp
          change y s = q at hyq
          have hix : initial (t, p) = x 0 := by rw [← hxp]; exact hinitial t x hx
          have hiy : initial (s, q) = y 0 := by rw [← hyq]; exact hinitial s y hy
          rw [hix, hiy]
          obtain ⟨badx, hbadx⟩ := hx.2.2
          obtain ⟨bady, hbady⟩ := hy.2.2
          rcases le_total t s with hts | hst
          · simpa only [hxp, hyq] using hbackward_dist_ordered x y badx bady t s M hx.1 hts hsM
              hx.2.1 hy.2.1 hbadx hbady
          · have hh := hbackward_dist_ordered y x bady badx s t M hy.1 hst htM
              hy.2.1 hx.2.1 hbady hbadx
            rw [dist_comm (y 0) (x 0), dist_comm (s, y s) (t, x t)] at hh
            simpa only [hxp, hyq] using hh
        have hpartial_concat : ∀ (T ε : ℝ) (x y : ℝ → Fin n → ℝ),
            Partial T x → Partial ε y → y 0 = x T →
            Partial (T + ε) (fun u => if u ≤ T then x u else y (u - T)) := by
          intro T ε x y hx hy hy0
          let z : ℝ → Fin n → ℝ := fun u => if u ≤ T then x u else y (u - T)
          have hLip : LipschitzOnWith (n : NNReal) z (Set.Icc 0 (T + ε)) := by
            have hordered : ∀ s ∈ Set.Icc 0 (T + ε), ∀ t ∈ Set.Icc 0 (T + ε), s ≤ t →
                dist (z s) (z t) ≤ (n : ℝ) * dist s t := by
              intro s hs t ht hst
              by_cases htT : t ≤ T
              · have hsT := hst.trans htT
                simp only [z, if_pos hsT, if_pos htT]
                exact hx.2.1.dist_le_mul s ⟨hs.1, hsT⟩ t ⟨ht.1, htT⟩
              by_cases hsT : s ≤ T
              · have hTt : T < t := lt_of_not_ge htT
                have h1 := hx.2.1.dist_le_mul s ⟨hs.1, hsT⟩ T ⟨hx.1, le_rfl⟩
                have h2 := hy.2.1.dist_le_mul 0 ⟨le_rfl, hy.1⟩ (t - T) ⟨by linarith, by linarith [ht.2]⟩
                have htri := dist_triangle (x s) (x T) (y (t - T))
                rw [hy0] at h2
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsT)] at h1
                rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith : 0 ≤ t - T)] at h2
                simp only [NNReal.coe_natCast] at h1 h2
                simp only [z, if_pos hsT, if_neg htT, Real.dist_eq,
                  abs_of_nonpos (sub_nonpos.mpr hst)]
                linarith
              · simp only [z, if_neg hsT, if_neg htT]
                have hh := hy.2.1.dist_le_mul (s - T) ⟨by linarith [lt_of_not_ge hsT], by linarith [hs.2]⟩
                  (t - T) ⟨by linarith [lt_of_not_ge htT], by linarith [ht.2]⟩
                simpa only [NNReal.coe_natCast, dist_sub_right] using hh
            apply LipschitzOnWith.of_dist_le_mul
            intro s hs t ht
            rcases le_total s t with hst | hts
            · simpa only [NNReal.coe_natCast] using hordered s hs t ht hst
            · simpa only [NNReal.coe_natCast, dist_comm] using hordered t ht s hs hts
          obtain ⟨badx, hbadx⟩ := hx.2.2
          obtain ⟨bady, hbady⟩ := hy.2.2
          let bad := badx ∪ bady.image (fun u => T + u) ∪ {T}
          refine ⟨by linarith [hx.1, hy.1], hLip, bad, ?_⟩
          change ∀ u ∈ Set.Ioo 0 (T + ε), u ∉ bad →
            HasDerivAt z (discreteRhs (z u)) u
          intro u hu hnot
          have hunot : u ≠ T := by
            intro heq
            apply hnot
            simp [bad, heq]
          by_cases huT : u < T
          · have hux : u ∉ badx := by
              intro h
              apply hnot
              simp [bad, h]
            have heq : z =ᶠ[nhds u] x := by
              filter_upwards [gt_mem_nhds huT] with s hs
              simp only [z, if_pos hs.le]
            have hd := hbadx u ⟨hu.1, huT⟩ hux
            have hzu : z u = x u := by simp only [z, if_pos huT.le]
            rw [hzu]
            exact hd.congr_of_eventuallyEq heq
          · have hTu : T < u := lt_of_le_of_ne (le_of_not_gt huT) (Ne.symm hunot)
            have huy : u - T ∉ bady := by
              intro h
              apply hnot
              have hm : u ∈ bady.image (fun v => T + v) :=
                Finset.mem_image.mpr ⟨u - T, h, by ring⟩
              change u ∈ badx ∪ bady.image (fun v => T + v) ∪ {T}
              exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
            have hd0 := hbady (u - T) ⟨by linarith, by linarith [hu.2]⟩ huy
            have hshift : HasDerivAt (fun s : ℝ => s - T) 1 u := by
              simpa only [id_eq] using (hasDerivAt_id u).sub_const T
            have hd : HasDerivAt (fun s => y (s - T)) (discreteRhs (y (u - T))) u := by
              simpa only [Function.comp_def, one_smul] using hd0.scomp u hshift
            have heq : z =ᶠ[nhds u] (fun s => y (s - T)) := by
              filter_upwards [lt_mem_nhds hTu] with s hs
              simp only [z, if_neg (not_le_of_gt hs)]
            have hzu : z u = y (u - T) := by simp only [z, if_neg (not_le_of_gt hTu)]
            rw [hzu]
            exact hd.congr_of_eventuallyEq heq
        have hpartial_glue : ∀ (t : ℕ → ℝ) (x : ℕ → ℝ → Fin n → ℝ) (z : Fin n → ℝ),
            Filter.Tendsto t Filter.atTop Filter.atTop →
            (∀ k, Partial (t k) (x k)) → (∀ k, x k 0 = z) →
            (∀ k l : ℕ, k ≤ l → ∀ u ∈ Set.Icc 0 (t k), x l u = x k u) →
            ∃ X : ℝ → Fin n → ℝ, X 0 = z ∧ ∀ T : ℝ, 0 ≤ T → Partial T X := by
          intro t x z ht hx hx0 hcompat
          have hex : ∀ u : ℝ, ∃ k : ℕ, u ≤ t k := by
            intro u
            obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ht) u)
            exact ⟨k, hk k le_rfl⟩
          let idx : ℝ → ℕ := fun u => Nat.find (hex u)
          have hidx : ∀ u : ℝ, u ≤ t (idx u) := fun u => Nat.find_spec (hex u)
          let X : ℝ → Fin n → ℝ := fun u => x (idx u) u
          have heq : ∀ k : ℕ, Set.EqOn X (x k) (Set.Icc 0 (t k)) := by
            intro k u hu
            dsimp [X]
            rcases le_total (idx u) k with huk | hku
            · exact (hcompat (idx u) k huk u ⟨hu.1, hidx u⟩).symm
            · exact hcompat k (idx u) hku u hu
          refine ⟨X, ?_, ?_⟩
          · exact (heq 0 ⟨le_rfl, (hx 0).1⟩).trans (hx0 0)
          · intro T hT
            obtain ⟨k, hk⟩ := hex T
            have hsub : Set.Icc 0 T ⊆ Set.Icc 0 (t k) := fun u hu => ⟨hu.1, hu.2.trans hk⟩
            have hLip : LipschitzOnWith (n : NNReal) X (Set.Icc 0 T) := by
              apply LipschitzOnWith.of_dist_le_mul
              intro u hu v hv
              rw [heq k (hsub hu), heq k (hsub hv)]
              exact (hx k).2.1.dist_le_mul u (hsub hu) v (hsub hv)
            obtain ⟨bad, hbad⟩ := (hx k).2.2
            refine ⟨hT, hLip, bad, ?_⟩
            intro u hu hnot
            have hevent : X =ᶠ[nhds u] x k := by
              filter_upwards [Ioo_mem_nhds hu.1 (hu.2.trans_le hk)] with v hv
              exact heq k ⟨hv.1.le, hv.2.le⟩
            have hxu : X u = x k u := heq k ⟨hu.1.le, hu.2.le.trans hk⟩
            rw [hxu]
            exact (hbad u ⟨hu.1, hu.2.trans_le hk⟩ hnot).congr_of_eventuallyEq hevent
        have hperm : ∀ (e : Equiv.Perm (Fin n)) (p : Fin n → ℝ),
            discreteRhs (fun i => p (e i)) = fun i => discreteRhs p (e i) := by
          intro e p
          funext i
          simp only [hrepr]
          exact Equiv.sum_comp e (fun j => g (p j - p (e i)))
        have hno_collision : ∀ (x : ℝ → Fin n → ℝ) (bad : Finset ℝ) (a b : ℝ), a ≤ b →
            ContinuousOn x (Set.Icc a b) →
            (∀ t ∈ Set.Ioo a b, t ∉ bad → HasDerivAt x (discreteRhs (x t)) t) →
            ∀ i j : Fin n, x b i = x b j → x a i = x a j := by
          intro x bad a b hab hxc hxd i j hcol
          let e : Equiv.Perm (Fin n) := Equiv.swap i j
          let y : ℝ → Fin n → ℝ := fun t k => x t (e k)
          have hyc : ContinuousOn y (Set.Icc a b) :=
            (continuous_pi (fun k => continuous_apply (e k))).comp_continuousOn hxc
          have hyd : ∀ t ∈ Set.Ioo a b, t ∉ bad → HasDerivAt y (discreteRhs (y t)) t := by
            intro t ht hnot
            apply hasDerivAt_pi.mpr
            intro k
            have hh := (hasDerivAt_pi.mp (hxd t ht hnot)) (e k)
            simpa only [y, hperm] using hh
          have hxyb : x b = y b := by
            funext k
            dsimp [y, e]
            by_cases hki : k = i
            · subst k
              simpa using hcol
            by_cases hkj : k = j
            · subst k
              simpa using hcol.symm
            rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          have hxya := hfinite_backward_unique x y bad a b hab hxc hyc
            (fun t ht hnot => ⟨hxd t ht hnot, hyd t ht hnot⟩) hxyb
          have hh := congrFun hxya i
          simpa [y, e] using hh
        have hbound : ∀ p : Fin n → ℝ, ∀ i, |discreteRhs p i| ≤ (n : ℝ) := by
          intro p i
          unfold discreteRhs
          calc
            |∑ j ∈ Finset.univ.filter (fun j => |p i - p j| < 1), (p j - p i)| ≤
                ∑ j ∈ Finset.univ.filter (fun j => |p i - p j| < 1), |p j - p i| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j => |p i - p j| < 1), (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [abs_sub_comm]
              exact le_of_lt (Finset.mem_filter.mp hj).2
            _ = ((Finset.univ.filter (fun j => |p i - p j| < 1)).card : ℝ) := by simp
            _ ≤ (n : ℝ) := by
              exact_mod_cast (show (Finset.univ.filter (fun j => |p i - p j| < 1)).card ≤ n by
                simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => |p i - p j| < 1))
        have hdeparture : ∀ (y : ℝ → Fin n → ℝ), IsDiscreteSolution y →
            ∀ (a : ℝ) (i j : Fin n) (c : ℝ), 0 ≤ a → 0 < c →
            (∀ᶠ p : Fin n → ℝ in nhds (y a),
              c ≤ discreteRhs p i - discreteRhs p j) →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo a (a + ε), y a i - y a j < y t i - y t j := by
          intro y hy a i j c ha hc hnormal
          let yp : ℝ → Fin n → ℝ := fun u => y (max 0 u)
          have hyp : Continuous yp :=
            hy.1.comp_continuous (continuous_const.max continuous_id) (fun u => le_max_left 0 u)
          have hlim : Filter.Tendsto yp (nhds a) (nhds (y a)) := by
            have hya : yp a = y a := by simp only [yp, max_eq_right ha]
            rw [← hya]
            exact hyp.continuousAt
          obtain ⟨ε, hε, hεnormal⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually hnormal)
          refine ⟨ε, hε, ?_⟩
          intro t ht
          have ht0 : 0 ≤ t := le_trans ha ht.1.le
          have hcoord : ∀ k : Fin n, y t k - y a k =
              ∫ u in a..t, discreteRhs (y u) k := by
            intro k
            have hint := (hy.2.1 a ha k).symm.trans (hy.2.1 t ht0 k)
            have hadd := intervalIntegral.integral_add_adjacent_intervals (hy.2.1 a ha k) hint
            have hav := hy.2.2 a ha k
            have htv := hy.2.2 t ht0 k
            linarith
          have hinti := (hy.2.1 a ha i).symm.trans (hy.2.1 t ht0 i)
          have hintj := (hy.2.1 a ha j).symm.trans (hy.2.1 t ht0 j)
          have hlow := intervalIntegral.integral_mono_on ht.1.le intervalIntegrable_const (hinti.sub hintj)
            (fun u hu => by
              have hdist : dist u a < ε := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
                linarith [ht.2, hu.2]
              have hh := hεnormal hdist
              simpa only [yp, max_eq_right (le_trans ha hu.1)] using hh)
          have hconst : (∫ u in a..t, c) = c * (t - a) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            ring
          rw [hconst, intervalIntegral.integral_sub hinti hintj, ← hcoord i, ← hcoord j] at hlow
          have hp : 0 < c * (t - a) := mul_pos hc (sub_pos.mpr ht.1)
          linarith
        have hnull : ∀ (i j : Fin n) (c : ℝ), i ≠ j →
            MeasureTheory.volume {y : Fin n → ℝ | y i - y j = c} = 0 := by
          intro i j c hij
          let l : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
            (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
          have hproper : l.ker ≠ ⊤ := by
            intro h
            have hv : Pi.single i (1 : ℝ) ∈ l.ker := by rw [h]; trivial
            simpa [LinearMap.mem_ker, l, Pi.single_apply, hij, Ne.symm hij] using hv
          have hker : MeasureTheory.volume (l.ker : Set (Fin n → ℝ)) = 0 :=
            MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume l.ker hproper
          have hset : {y : Fin n → ℝ | y i - y j = c} =
              (fun y : Fin n → ℝ => y + Pi.single i c) '' (l.ker : Set (Fin n → ℝ)) := by
            ext y
            constructor
            · intro hy
              change y i - y j = c at hy
              refine ⟨y - Pi.single i c, ?_, by simp⟩
              simp [LinearMap.mem_ker, l, Pi.single_apply, hij, Ne.symm hij]
              linarith
            · rintro ⟨z, hz, rfl⟩
              have heq : z i - z j = 0 := by simpa [LinearMap.mem_ker, l] using hz
              simp [Pi.single_apply, hij, Ne.symm hij]
              linarith
          rw [hset]
          exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
            MeasureTheory.volume (differentiable_id.add_const _).differentiableOn hker
        have hLipschitz_null : ∀ (K : NNReal) (f : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ)),
            LipschitzOnWith K f s → MeasureTheory.volume s = 0 → MeasureTheory.volume (f '' s) = 0 := by
          intro K f s hf hs
          let μ : MeasureTheory.Measure (Fin n → ℝ) :=
            MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ (Fin n → ℝ) : ℝ)
          letI : μ.IsAddHaarMeasure := MeasureTheory.isAddHaarMeasure_hausdorffMeasure
          have hμs : μ s = 0 :=
            MeasureTheory.Measure.absolutelyContinuous_isAddHaarMeasure μ MeasureTheory.volume hs
          have hh := hf.hausdorffMeasure_image_le
            (d := (Module.finrank ℝ (Fin n → ℝ) : ℝ)) (by positivity)
          have hμimage : μ (f '' s) = 0 := by
            apply le_antisymm ?_ bot_le
            change μ (f '' s) ≤ (0 : ENNReal)
            change μ (f '' s) ≤ (K : ENNReal) ^ (Module.finrank ℝ (Fin n → ℝ) : ℝ) * μ s at hh
            simpa only [hμs, mul_zero] using hh
          exact MeasureTheory.Measure.absolutelyContinuous_isAddHaarMeasure MeasureTheory.volume μ hμimage
        have hnull_affine_lipschitz : ∀ (r s : Fin n)
            (L₁ L₂ : (Fin n → ℝ) →L[ℝ] ℝ) (α β : ℝ)
            (K : NNReal) (f : (ℝ × (Fin n → ℝ)) → (Fin n → ℝ))
            (S : Set (ℝ × (Fin n → ℝ))),
            r ≠ s →
            L₁ (Pi.single r 1) * L₂ (Pi.single s 1) -
              L₁ (Pi.single s 1) * L₂ (Pi.single r 1) ≠ 0 →
            LipschitzOnWith K f S →
            MeasureTheory.volume (f '' {q : ℝ × (Fin n → ℝ) | q ∈ S ∧
              L₁ q.2 = α ∧ L₂ q.2 = β}) = 0 := by
          intro r s L₁ L₂ α β K f S hrs hdet hf
          let a := L₁ (Pi.single r 1)
          let b := L₁ (Pi.single s 1)
          let c := L₂ (Pi.single r 1)
          let d := L₂ (Pi.single s 1)
          let D := a * d - b * c
          have hD : D ≠ 0 := hdet
          let q : (Fin n → ℝ) → (Fin n → ℝ) := fun y =>
            y - y r • Pi.single r 1 - y s • Pi.single s 1
          let u : (Fin n → ℝ) → ℝ := fun y =>
            ((α - L₁ (q y)) * d - (β - L₂ (q y)) * b) / D
          let v : (Fin n → ℝ) → ℝ := fun y =>
            (a * (β - L₂ (q y)) - c * (α - L₁ (q y))) / D
          let P : (Fin n → ℝ) → (Fin n → ℝ) := fun y =>
            q y + u y • Pi.single r 1 + v y • Pi.single s 1
          let Ψ : (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun y => (y r, P y)
          let C : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := {
            toFun := fun y => P y - P 0
            map_add' := by
              intro y z
              funext k
              dsimp [P, u, v, q]
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
                map_sub, map_add, map_smul, map_zero, smul_eq_mul]
              ring
            map_smul' := by
              intro c y
              funext k
              dsimp [P, u, v, q]
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
                map_sub, map_add, map_smul, map_zero, smul_eq_mul, RingHom.id_apply]
              ring }
          let aff : (Fin n → ℝ) →ᵃ[ℝ] (ℝ × (Fin n → ℝ)) := {
            toFun := Ψ
            linear := (LinearMap.proj r).prod C
            map_vadd' := by
              intro y z
              apply Prod.ext
              · simp [Ψ]
              · change P (z + y) = C z + P y
                calc
                  P (z + y) = C (z + y) + P 0 := by dsimp [C]; abel
                  _ = C z + C y + P 0 := by rw [map_add]
                  _ = C z + P y := by dsimp [C]; abel }
          obtain ⟨J, hJ⟩ := aff.lipschitzWith_of_finiteDimensional
          have hΨ : LipschitzWith J Ψ := hJ
          let F : (Fin n → ℝ) → (Fin n → ℝ) := fun y => f (Ψ y)
          let U : Set (Fin n → ℝ) := {y | y r - y s = 0 ∧ Ψ y ∈ S}
          have hU : MeasureTheory.volume U = 0 :=
            MeasureTheory.measure_mono_null (fun y hy => hy.1) (hnull r s 0 hrs)
          have hF : LipschitzOnWith (K * J) F U :=
            hf.comp hΨ.lipschitzOnWith (fun y hy => hy.2)
          have hn : MeasureTheory.volume (F '' U) = 0 := hLipschitz_null (K * J) F U hF hU
          apply MeasureTheory.measure_mono_null ?_ hn
          rintro z ⟨⟨t, p⟩, ⟨hS, h₁, h₂⟩, rfl⟩
          let y : Fin n → ℝ := fun k => if k = r then t else if k = s then t else p k
          have hyr : y r = t := by simp [y]
          have hys : y s = t := by simp [y, Ne.symm hrs]
          have hqy : q y = p - p r • Pi.single r 1 - p s • Pi.single s 1 := by
            funext k
            by_cases hkr : k = r
            · subst k
              simp [q, hyr, hys, Pi.single_apply, hrs]
            by_cases hks : k = s
            · subst k
              simp [q, hyr, hys, Pi.single_apply, Ne.symm hrs]
            · simp [q, y, Pi.single_apply, hkr, hks]
          have hL₁ : L₁ (q y) = α - p r * a - p s * b := by
            rw [hqy]
            simp [map_sub, map_smul, h₁, a, b]
          have hL₂ : L₂ (q y) = β - p r * c - p s * d := by
            rw [hqy]
            simp [map_sub, map_smul, h₂, c, d]
          have huy : u y = p r := by
            dsimp [u]
            rw [hL₁, hL₂]
            apply (div_eq_iff hD).mpr
            dsimp [D]
            ring
          have hvy : v y = p s := by
            dsimp [v]
            rw [hL₁, hL₂]
            apply (div_eq_iff hD).mpr
            dsimp [D]
            ring
          have hPy : P y = p := by
            dsimp [P]
            rw [hqy, huy, hvy]
            abel
          refine ⟨y, ?_, ?_⟩
          · refine ⟨?_, ?_⟩
            · change y r - y s = 0
              rw [hyr, hys]
              ring
            · simpa only [Ψ, hyr, hPy] using hS
          · dsimp [F, Ψ]
            rw [hyr, hPy]
        have hnull_tangent_lipschitz : ∀ (r : Fin n)
            (L₁ L₂ : (Fin n → ℝ) →L[ℝ] ℝ) (α : ℝ)
            (K : NNReal) (f : (ℝ × (Fin n → ℝ)) → (Fin n → ℝ))
            (S : Set (ℝ × (Fin n → ℝ))),
            L₁ (Pi.single r 1) = 1 → L₂ ≠ 0 → α ≠ 0 → LipschitzOnWith K f S →
            MeasureTheory.volume (f '' {q : ℝ × (Fin n → ℝ) | q ∈ S ∧
              L₁ q.2 = α ∧ L₂ q.2 = 0}) = 0 := by
          intro r L₁ L₂ α K f S h₁ h₂ hα hf
          by_cases hind : ∃ s : Fin n, L₂ (Pi.single s 1) -
              L₁ (Pi.single s 1) * L₂ (Pi.single r 1) ≠ 0
          · obtain ⟨s, hs⟩ := hind
            have hrs : r ≠ s := by
              intro h
              subst s
              simp [h₁] at hs
            apply hnull_affine_lipschitz r s L₁ L₂ α 0 K f S hrs ?_ hf
            simpa only [h₁, one_mul] using hs
          · push_neg at hind
            have hL : ∀ p : Fin n → ℝ, L₂ p = L₁ p * L₂ (Pi.single r 1) := by
              intro p
              have hp : p = ∑ s : Fin n, p s • Pi.single s 1 := by
                funext k
                simp [Finset.sum_apply, Pi.single_apply]
              conv_lhs => rw [hp]
              conv_rhs => lhs; rw [hp]
              simp only [map_sum, map_smul, smul_eq_mul]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro s hs
              rw [sub_eq_zero.mp (hind s)]
              ring
            have hcr : L₂ (Pi.single r 1) ≠ 0 := by
              intro hc
              apply h₂
              ext p
              simp [hL p, hc]
            have hempty : {q : ℝ × (Fin n → ℝ) | q ∈ S ∧
                L₁ q.2 = α ∧ L₂ q.2 = 0} = ∅ := by
              ext q
              simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hS, hp, hp'⟩
              have hh := hL q.2
              rw [hp, hp'] at hh
              exact (mul_ne_zero hα hcr) hh.symm
            rw [hempty, Set.image_empty]
            exact MeasureTheory.measure_empty
        have hpartial_avoid_two : ∀ (r s : Fin n)
            (L₁ L₂ : (Fin n → ℝ) →L[ℝ] ℝ) (α β : ℝ), r ≠ s →
            L₁ (Pi.single r 1) * L₂ (Pi.single s 1) -
              L₁ (Pi.single s 1) * L₂ (Pi.single r 1) ≠ 0 →
            ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume,
              ∀ (t : ℝ) (x : ℝ → Fin n → ℝ), Partial t x → x 0 = z →
                ¬ (L₁ (x t) = α ∧ L₂ (x t) = β) := by
          intro r s L₁ L₂ α β hrs hdet
          have hM : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, ∀ M : ℕ,
              z ∉ initial '' {q : ℝ × (Fin n → ℝ) |
                q ∈ reachable ∩ {q | q.1 ≤ (M : ℝ)} ∧ L₁ q.2 = α ∧ L₂ q.2 = β} := by
            rw [MeasureTheory.ae_all_iff]
            intro M
            have hh := hnull_affine_lipschitz r s L₁ L₂ α β _ initial
              (reachable ∩ {q | q.1 ≤ (M : ℝ)}) hrs hdet (hinitial_lipschitz M)
            simpa only [MeasureTheory.ae_iff, not_not, Set.setOf_mem_eq] using hh
          filter_upwards [hM] with z hz
          intro t x hx hx0 hbad
          obtain ⟨M, hM⟩ := exists_nat_ge t
          apply hz M
          refine ⟨(t, x t), ⟨⟨⟨x, hx, rfl⟩, hM⟩, hbad.1, hbad.2⟩, ?_⟩
          exact (hinitial t x hx).trans hx0
        have hpartial_avoid_tangent : ∀ (r : Fin n)
            (L₁ L₂ : (Fin n → ℝ) →L[ℝ] ℝ) (α : ℝ),
            L₁ (Pi.single r 1) = 1 → L₂ ≠ 0 → α ≠ 0 →
            ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume,
              ∀ (t : ℝ) (x : ℝ → Fin n → ℝ), Partial t x → x 0 = z →
                ¬ (L₁ (x t) = α ∧ L₂ (x t) = 0) := by
          intro r L₁ L₂ α h₁ h₂ hα
          have hM : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, ∀ M : ℕ,
              z ∉ initial '' {q : ℝ × (Fin n → ℝ) |
                q ∈ reachable ∩ {q | q.1 ≤ (M : ℝ)} ∧ L₁ q.2 = α ∧ L₂ q.2 = 0} := by
            rw [MeasureTheory.ae_all_iff]
            intro M
            have hh := hnull_tangent_lipschitz r L₁ L₂ α _ initial
              (reachable ∩ {q | q.1 ≤ (M : ℝ)}) h₁ h₂ hα (hinitial_lipschitz M)
            simpa only [MeasureTheory.ae_iff, not_not, Set.setOf_mem_eq] using hh
          filter_upwards [hM] with z hz
          intro t x hx hx0 hbad
          obtain ⟨M, hM⟩ := exists_nat_ge t
          apply hz M
          refine ⟨(t, x t), ⟨⟨⟨x, hx, rfl⟩, hM⟩, hbad.1, hbad.2⟩, ?_⟩
          exact (hinitial t x hx).trans hx0
        let frozen : Finset (Fin n × Fin n) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := fun S =>
          ContinuousLinearMap.pi fun i => ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
            ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj i)
        let normal : Fin n → Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun i j =>
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j
        have hnormal : ∀ i j p, normal i j p = p i - p j := by intros; rfl
        have hnormal_single : ∀ i j, i ≠ j → normal i j (Pi.single i 1) = 1 := by
          intro i j hij
          simp [hnormal, Ne.symm hij]
        have hfrozen_apply : ∀ S p i, frozen S p i =
            ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), (p j - p i) := by
          intros
          simp [frozen]
        let region : Finset (Fin n × Fin n) → Set (Fin n → ℝ) := fun S =>
          {p | ∀ i j : Fin n, if (i, j) ∈ S then |p i - p j| < 1 else 1 < |p i - p j|}
        have hregion_open : ∀ S, IsOpen (region S) := by
          intro S
          dsimp [region]
          simp only [Set.setOf_forall]
          apply isOpen_iInter_of_finite
          intro i
          apply isOpen_iInter_of_finite
          intro j
          by_cases hS : (i, j) ∈ S
          · simp only [if_pos hS]
            exact isOpen_lt (((continuous_apply i).sub (continuous_apply j)).abs) continuous_const
          · simp only [if_neg hS]
            exact isOpen_lt continuous_const (((continuous_apply i).sub (continuous_apply j)).abs)
        have hregion_rhs : ∀ S p, p ∈ region S →
            discreteRhs p = frozen S p := by
          intro S p hp
          have hedge : ∀ i j, |p i - p j| < 1 ↔ (i, j) ∈ S := by
            intro i j
            have hh := hp i j
            by_cases hS : (i, j) ∈ S
            · exact iff_of_true (by simpa only [if_pos hS] using hh) hS
            · simp only [if_neg hS] at hh
              exact iff_of_false (not_lt_of_gt hh) hS
          funext i
          simp only [discreteRhs, hfrozen_apply, hedge]
        have hregion_regular : ∀ S p, p ∈ region S → ∀ i j, |p i - p j| ≠ 1 := by
          intro S p hp i j
          have hh := hp i j
          split_ifs at hh with h
          · exact ne_of_lt hh
          · exact ne_of_gt hh
        have hregion_start : ∀ p : Fin n → ℝ, (∀ i j, |p i - p j| ≠ 1) →
            ∃ S, p ∈ region S := by
          intro p hp
          refine ⟨Finset.univ.filter (fun q : Fin n × Fin n => |p q.1 - p q.2| < 1), ?_⟩
          intro i j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · exact h
          · exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hp i j))
        have hregion_closure : ∀ S p, p ∈ closure (region S) →
            ∀ i j : Fin n, ((i, j) ∈ S → |p i - p j| ≤ 1) ∧
              ((i, j) ∉ S → 1 ≤ |p i - p j|) := by
          intro S p hp i j
          constructor
          · intro hS
            apply closure_minimal (t := {q : Fin n → ℝ | |q i - q j| ≤ 1}) ?_ ?_ hp
            · intro q hq
              exact le_of_lt (by simpa only [if_pos hS] using hq i j)
            · exact isClosed_le (((continuous_apply i).sub (continuous_apply j)).abs) continuous_const
          · intro hS
            apply closure_minimal (t := {q : Fin n → ℝ | 1 ≤ |q i - q j|}) ?_ ?_ hp
            · intro q hq
              exact le_of_lt (by simpa only [if_neg hS] using hq i j)
            · exact isClosed_le continuous_const (((continuous_apply i).sub (continuous_apply j)).abs)
        have hregion_boundary : ∀ S p, p ∈ closure (region S) → p ∉ region S →
            ∃ i j : Fin n, |p i - p j| = 1 := by
          intro S p hp hnot
          by_contra h
          push_neg at h
          apply hnot
          intro i j
          have hh := hregion_closure S p hp i j
          split_ifs with hS
          · exact lt_of_le_of_ne (hh.1 hS) (h i j)
          · exact lt_of_le_of_ne (hh.2 hS) (Ne.symm (h i j))
        have hpair_linear : ∀ (p : Fin n → ℝ) (i j : Fin n), i ≠ j → p i - p j = 1 →
            (∀ k l : Fin n, |p k - p l| = 1 → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
            ∃ S : Finset (Fin n × Fin n),
              S = Finset.univ.filter (fun q : Fin n × Fin n => |p q.1 - p q.2| < 1) ∧
              ∀ᶠ q : Fin n → ℝ in nhds p, ∀ k : Fin n,
                discreteRhs q k = frozen S q k +
                  (if k = i then -g (q i - q j) else if k = j then g (q i - q j) else 0) := by
          intro p i j hij hp hsimple
          let S := Finset.univ.filter (fun q : Fin n × Fin n => |p q.1 - p q.2| < 1)
          refine ⟨S, rfl, ?_⟩
          have hstable : ∀ᶠ q : Fin n → ℝ in nhds p, ∀ k l : Fin n,
              ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∨
                (|q k - q l| < 1 ↔ |p k - p l| < 1) := by
            simp only [Filter.eventually_all]
            intro k l
            by_cases hpair : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
            · exact Filter.Eventually.of_forall (fun q => Or.inl hpair)
            have hneq : |p k - p l| ≠ 1 := fun h => hpair (hsimple k l h)
            have hc : Continuous (fun q : Fin n → ℝ => |q k - q l|) :=
              ((continuous_apply k).sub (continuous_apply l)).abs
            by_cases hlt : |p k - p l| < 1
            · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with q hq
              exact Or.inr (iff_of_true hq hlt)
            · have hgt : 1 < |p k - p l| := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hneq)
              filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hgt)] with q hq
              exact Or.inr (iff_of_false (not_lt_of_gt hq) hlt)
          filter_upwards [hstable] with q hq
          intro k
          have hpoint : ∀ l : Fin n, g (q l - q k) =
              (if |p k - p l| < 1 then q l - q k else 0) +
                (if k = i ∧ l = j then -g (q i - q j) else
                  if k = j ∧ l = i then g (q i - q j) else 0) := by
            intro l
            by_cases h₁ : k = i ∧ l = j
            · rcases h₁ with ⟨hk, hl⟩
              subst k
              subst l
              simp only [hp, abs_one, lt_self_iff_false, if_false, and_self, ite_true, zero_add]
              rw [show q j - q i = -(q i - q j) by ring, hgneg]
            by_cases h₂ : k = j ∧ l = i
            · rcases h₂ with ⟨hk, hl⟩
              subst k
              subst l
              have hp' : |p j - p i| = 1 := by rw [abs_sub_comm, hp, abs_one]
              simp only [hp', lt_self_iff_false, if_false, if_neg h₁, and_self, ite_true, zero_add]
            have hs := (hq k l).resolve_left (by simp only [not_or]; exact ⟨h₁, h₂⟩)
            simp only [if_neg h₁, if_neg h₂, add_zero]
            dsimp [g]
            rw [abs_sub_comm (q l) (q k)]
            simp only [hs]
          have hfS : frozen S q k = ∑ l : Fin n, if |p k - p l| < 1 then q l - q k else 0 := by
            simp only [hfrozen_apply, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_filter]
          rw [hrepr]
          simp_rw [hpoint]
          rw [Finset.sum_add_distrib, ← hfS]
          congr 1
          by_cases hki : k = i
          · subst k
            simp [hij]
          by_cases hkj : k = j
          · subst k
            simp [Ne.symm hij]
          · simp [hki, hkj]
        have hpair_normal : ∀ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            (p : Fin n → ℝ) (i j : Fin n), i ≠ j →
            (∀ᶠ q : Fin n → ℝ in nhds p, ∀ k : Fin n,
              discreteRhs q k = A q k +
                (if k = i then -g (q i - q j) else if k = j then g (q i - q j) else 0)) →
            ∀ᶠ q : Fin n → ℝ in nhds p,
              normal i j (discreteRhs q) = normal i j (A q) - 2 * g (q i - q j) := by
          intro A p i j hij hrep
          filter_upwards [hrep] with q hq
          rw [hnormal, hq i, hq j, hnormal]
          simp only [ite_true, if_neg (Ne.symm hij)]
          ring
        have hpair_positive : ∀ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            (p : Fin n → ℝ) (i j : Fin n), p i - p j = 1 →
            (∀ᶠ q : Fin n → ℝ in nhds p,
              normal i j (discreteRhs q) = normal i j (A q) - 2 * g (q i - q j)) →
            2 < normal i j (A p) → ∃ c : ℝ, 0 < c ∧
              ∀ᶠ q : Fin n → ℝ in nhds p,
                c ≤ discreteRhs q i - discreteRhs q j := by
          intro A p i j hp hrep hpos
          let c : ℝ := (normal i j (A p) - 2) / 2
          have hc : 0 < c := by dsimp [c]; linarith
          have h₁ : c < normal i j (A p) := by dsimp [c]; linarith
          have h₂ : c < normal i j (A p) - 2 * (p i - p j) := by rw [hp]; dsimp [c]; linarith
          have hc₁ : Continuous (fun q => normal i j (A q)) := by fun_prop
          have hc₂ : Continuous (fun q => normal i j (A q) - 2 * (q i - q j)) := by fun_prop
          refine ⟨c, hc, ?_⟩
          filter_upwards [hrep, hc₁.continuousAt.eventually (lt_mem_nhds h₁),
            hc₂.continuousAt.eventually (lt_mem_nhds h₂)] with q hq hq₁ hq₂
          change c ≤ normal i j (discreteRhs q)
          rw [hq]
          dsimp [g]
          split_ifs <;> linarith
        have hpair_negative : ∀ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            (p : Fin n → ℝ) (i j : Fin n), p i - p j = 1 →
            (∀ᶠ q : Fin n → ℝ in nhds p,
              normal i j (discreteRhs q) = normal i j (A q) - 2 * g (q i - q j)) →
            normal i j (A p) < 0 → ∃ c : ℝ, 0 < c ∧
              ∀ᶠ q : Fin n → ℝ in nhds p,
                c ≤ discreteRhs q j - discreteRhs q i := by
          intro A p i j hp hrep hneg
          let c : ℝ := -normal i j (A p) / 2
          have hc : 0 < c := by dsimp [c]; linarith
          have h₁ : normal i j (A p) < -c := by dsimp [c]; linarith
          have h₂ : normal i j (A p) - 2 * (p i - p j) < -c := by rw [hp]; dsimp [c]; linarith
          have hc₁ : Continuous (fun q => normal i j (A q)) := by fun_prop
          have hc₂ : Continuous (fun q => normal i j (A q) - 2 * (q i - q j)) := by fun_prop
          refine ⟨c, hc, ?_⟩
          filter_upwards [hrep, hc₁.continuousAt.eventually (gt_mem_nhds h₁),
            hc₂.continuousAt.eventually (gt_mem_nhds h₂)] with q hq hq₁ hq₂
          have hh : normal i j (discreteRhs q) ≤ -c := by
            rw [hq]
            dsimp [g]
            split_ifs <;> linarith
          rw [hnormal] at hh
          linarith
        have hae_tangent : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume,
            ∀ (S : Finset (Fin n × Fin n)) (i j : Fin n) (a : ℤ), i ≠ j → a ≠ 0 →
              normal i j ∘L frozen S ≠ 0 →
              ∀ (t : ℝ) (x : ℝ → Fin n → ℝ), Partial t x → x 0 = z →
                normal i j (x t) = (a : ℝ) → normal i j (frozen S (x t)) ≠ 0 := by
          simp only [MeasureTheory.ae_all_iff]
          intro S i j a hij ha hA
          have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
          filter_upwards [hpartial_avoid_tangent i (normal i j) (normal i j ∘L frozen S)
            (a : ℝ) (hnormal_single i j hij) hA ha'] with z hz
          intro t x hx hx0 hval hzero
          exact hz t x hx hx0 ⟨hval, hzero⟩
        have hae_double : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume,
            ∀ (i j k l : Fin n) (a b : ℤ),
              i ≠ j → i ≠ l → k ≠ j → k ≠ l → j ≠ l →
              ∀ (t : ℝ) (x : ℝ → Fin n → ℝ), Partial t x → x 0 = z →
                ¬ (normal i j (x t) = (a : ℝ) ∧ normal k l (x t) = (b : ℝ)) := by
          simp only [MeasureTheory.ae_all_iff]
          intro i j k l a b hij hil hkj hkl hjl
          have hdet : normal i j (Pi.single j 1) * normal k l (Pi.single l 1) -
              normal i j (Pi.single l 1) * normal k l (Pi.single j 1) ≠ 0 := by
            simp [hnormal, Ne.symm hij, Ne.symm hil, Ne.symm hkj, Ne.symm hkl, Ne.symm hjl]
          filter_upwards [hpartial_avoid_two j l (normal i j) (normal k l) (a : ℝ) (b : ℝ) hjl hdet] with z hz
          intro t x hx hx0
          exact hz t x hx hx0
        have hae_simple : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume,
            ∀ (t : ℝ) (x : ℝ → Fin n → ℝ), Partial t x → x 0 = z →
              ∀ i j : Fin n, |x t i - x t j| = 1 →
                ∀ k l : Fin n, |x t k - x t l| = 1 →
                  (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
          have hcast : ∀ r : ℝ, |r| = 1 → ∃ a : ℤ, r = (a : ℝ) := by
            intro r hr
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hr with hr | hr
            · exact ⟨1, by simpa using hr⟩
            · exact ⟨-1, by simpa using hr⟩
          filter_upwards [hae_double] with z hz
          intro t x hx hx0 i j hp k l hq
          have hforbid : ∀ (a b c d : Fin n), a ≠ b → a ≠ d → c ≠ b → c ≠ d → b ≠ d →
              |x t a - x t b| = 1 → |x t c - x t d| = 1 → False := by
            intro a b c d hab had hcb hcd hbd h₁ h₂
            obtain ⟨u, hu⟩ := hcast _ h₁
            obtain ⟨v, hv⟩ := hcast _ h₂
            exact hz a b c d u v hab had hcb hcd hbd t x hx hx0
              ⟨by simpa only [hnormal] using hu, by simpa only [hnormal] using hv⟩
          have hij : i ≠ j := by intro h; simp [h] at hp
          have hkl : k ≠ l := by intro h; simp [h] at hq
          by_cases hki : k = i
          · subst k
            by_cases hlj : l = j
            · exact Or.inl ⟨rfl, hlj⟩
            · exact False.elim (hforbid i j i l hij hkl hij hkl (Ne.symm hlj) hp hq)
          by_cases hkj : k = j
          · subst k
            by_cases hli : l = i
            · exact Or.inr ⟨rfl, hli⟩
            · have hp' : |x t j - x t i| = 1 := by rwa [abs_sub_comm]
              exact False.elim (hforbid j i j l hij.symm hkl hij.symm hkl (Ne.symm hli) hp' hq)
          by_cases hli : l = i
          · subst l
            have hq' : |x t i - x t k| = 1 := by rwa [abs_sub_comm]
            exact False.elim (hforbid i j i k hij (Ne.symm hki) hij (Ne.symm hki)
              (Ne.symm hkj) hp hq')
          by_cases hlj : l = j
          · subst l
            have hp' : |x t j - x t i| = 1 := by rwa [abs_sub_comm]
            have hq' : |x t j - x t k| = 1 := by rwa [abs_sub_comm]
            exact False.elim (hforbid j i j k hij.symm (Ne.symm hkj) hij.symm (Ne.symm hkj)
              (Ne.symm hki) hp' hq')
          exact False.elim (hforbid i j k l hij (Ne.symm hli) hkj hkl (Ne.symm hlj) hp hq)
        let flow : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) :=
          fun A t p => NormedSpace.exp (t • A) p
        have hflow_zero : ∀ A p, flow A 0 p = p := by
          intro A p
          simp [flow, NormedSpace.exp_zero]
        have hflow_deriv : ∀ A p t, HasDerivAt (fun s => flow A s p) (A (flow A t p)) t := by
          intro A p t
          simpa only [flow, ContinuousLinearMap.mul_apply, map_zero, add_zero] using
            (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t p)
        have hscalar_crossing : ∀ (f : ℝ → ℝ) (v : ℝ), HasDerivAt f v 0 → 0 < v →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, f 0 < f t := by
          intro f v hd hv
          have he : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), f 0 < f t := by
            filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hv), self_mem_nhdsWithin]
              with t ht htpos
            simp only [zero_add, smul_eq_mul] at ht
            have hh : 0 < f t - f 0 := (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht
            linarith
          obtain ⟨ε, hε, hεall⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
          refine ⟨ε, hε, ?_⟩
          intro t ht
          apply hεall ?_ ht.1
          simpa only [Real.dist_eq, sub_zero, abs_of_pos ht.1] using ht.2
        have hleft_eq : ∀ (f g : ℝ → ℝ) (T : ℝ), 0 < T → ContinuousAt f T → ContinuousAt g T →
            (∀ᶠ t : ℝ in nhdsWithin T (Set.Ioo 0 T), f t = g t) → f T = g T := by
          intro f g T hT hf hg heq
          have hmem : T ∈ closure (Set.Ioo 0 T) := by
            rw [closure_Ioo (ne_of_lt hT)]
            exact ⟨hT.le, le_rfl⟩
          letI : (nhdsWithin T (Set.Ioo 0 T)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
          have hf' : Filter.Tendsto f (nhdsWithin T (Set.Ioo 0 T)) (nhds (f T)) := hf.continuousWithinAt
          have hg' : Filter.Tendsto g (nhdsWithin T (Set.Ioo 0 T)) (nhds (g T)) := hg.continuousWithinAt
          have heq' : g =ᶠ[nhdsWithin T (Set.Ioo 0 T)] f := by
            filter_upwards [heq] with t ht
            exact ht.symm
          exact tendsto_nhds_unique hf' (hg'.congr' heq')
        have hleft_deriv_nonneg : ∀ (f : ℝ → ℝ) (v a b : ℝ), a < b → HasDerivAt f v b →
            (∀ t ∈ Set.Ioo a b, f t < f b) → 0 ≤ v := by
          intro f v a b hab hd hbelow
          by_contra h
          have hv : v < 0 := lt_of_not_ge h
          have hd' : HasDerivAt (fun t : ℝ => f (b - t)) (-v) 0 := by
            have hin : HasDerivAt (fun t : ℝ => b - t) (-1) 0 := by
              simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_sub b
            have hd0 : HasDerivAt f v (b - 0) := by simpa only [sub_zero] using hd
            simpa only [Function.comp_def, mul_neg_one] using hd0.comp 0 hin
          obtain ⟨ε, hε, hcross⟩ := hscalar_crossing (fun t => f (b - t)) (-v) hd' (by linarith)
          let δ : ℝ := min ε (b - a) / 2
          have hδ : 0 < δ := by dsimp [δ]; exact div_pos (lt_min hε (sub_pos.mpr hab)) (by norm_num)
          have hδε : δ < ε := by have hh := min_le_left ε (b - a); dsimp [δ]; linarith
          have hδab : δ < b - a := by have hh := min_le_right ε (b - a); dsimp [δ]; linarith
          have hh := hcross δ ⟨hδ, hδε⟩
          simp only [sub_zero] at hh
          have hh' := hbelow (b - δ) ⟨by linarith, by linarith⟩
          linarith
        have hleft_deriv_nonpos : ∀ (f : ℝ → ℝ) (v a b : ℝ), a < b → HasDerivAt f v b →
            (∀ t ∈ Set.Ioo a b, f b < f t) → v ≤ 0 := by
          intro f v a b hab hd habove
          have hh := hleft_deriv_nonneg (fun t => -f t) (-v) a b hab hd.neg
            (fun t ht => neg_lt_neg (habove t ht))
          linarith
        have hlinear_crossing : ∀ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            (p : Fin n → ℝ) (i j : Fin n), normal i j (A p) ≠ 0 →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε,
              if 0 < normal i j (A p) then p i - p j < flow A t p i - flow A t p j
              else flow A t p i - flow A t p j < p i - p j := by
          intro A p i j hne
          have hd : HasDerivAt (fun t => normal i j (flow A t p)) (normal i j (A p)) 0 := by
            have hh : HasDerivAt (fun t => normal i j (flow A t p))
                (normal i j (A (flow A 0 p))) 0 :=
              (normal i j).hasFDerivAt.comp_hasDerivAt 0 (hflow_deriv A p 0)
            rw [hflow_zero] at hh
            exact hh
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · obtain ⟨ε, hε, hεall⟩ := hscalar_crossing (fun t => -normal i j (flow A t p))
              (-normal i j (A p)) hd.neg (neg_pos.mpr hneg)
            refine ⟨ε, hε, ?_⟩
            intro t ht
            rw [if_neg (not_lt_of_gt hneg)]
            have hh := hεall t ht
            simpa only [hflow_zero, hnormal, neg_lt_neg_iff] using hh
          · obtain ⟨ε, hε, hεall⟩ := hscalar_crossing _ _ hd hpos
            refine ⟨ε, hε, ?_⟩
            intro t ht
            rw [if_pos hpos]
            simpa only [hflow_zero, hnormal] using hεall t ht
        have hfirst_exit : ∀ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            (p : Fin n → ℝ) (U : Set (Fin n → ℝ)), IsOpen U →
            (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, flow A t p ∈ U) →
            (∀ t : ℝ, 0 < t → flow A t p ∈ U) ∨
            ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Set.Ioo 0 T, flow A t p ∈ U) ∧
              flow A T p ∉ U ∧ flow A T p ∈ closure U := by
          intro A p U hU hentry
          by_cases hall : ∀ t : ℝ, 0 < t → flow A t p ∈ U
          · exact Or.inl hall
          right
          obtain ⟨ε, hε, hεin⟩ := hentry
          push_neg at hall
          obtain ⟨b, hb, hbnot⟩ := hall
          have hεb : ε ≤ b := by
            by_contra h
            exact hbnot (hεin b ⟨hb, lt_of_not_ge h⟩)
          let B : Set ℝ := {t | ε / 2 ≤ t ∧ flow A t p ∉ U}
          have hc : Continuous (fun t => flow A t p) := continuous_iff_continuousAt.mpr
            (fun t => (hflow_deriv A p t).continuousAt)
          have hB : IsClosed B := isClosed_Ici.inter (hU.isClosed_compl.preimage hc)
          have hBne : B.Nonempty := ⟨b, by dsimp [B]; exact ⟨by linarith, hbnot⟩⟩
          have hBlo : BddBelow B := ⟨ε / 2, fun t ht => ht.1⟩
          let T : ℝ := sInf B
          have hTmem : T ∈ B := hB.csInf_mem hBne hBlo
          have hT : 0 < T := by have hh := hTmem.1; linarith
          have hin : ∀ t ∈ Set.Ioo 0 T, flow A t p ∈ U := by
            intro t ht
            by_cases htε : t < ε / 2
            · exact hεin t ⟨ht.1, by linarith⟩
            · by_contra hnot
              have htB : t ∈ B := ⟨le_of_not_gt htε, hnot⟩
              have hTt : T ≤ t := csInf_le hBlo htB
              linarith [ht.2]
          refine ⟨T, hT, hin, hTmem.2, ?_⟩
          apply closure_mono (show (fun t => flow A t p) '' Set.Ioo 0 T ⊆ U by
            rintro q ⟨t, ht, rfl⟩
            exact hin t ht)
          apply (hc.continuousAt (x := T)).continuousWithinAt.mem_closure_image
          rw [closure_Ioo (ne_of_lt hT)]
          exact ⟨hT.le, le_rfl⟩
        have hfrozen_velocity_bound : ∀ (S : Finset (Fin n × Fin n)) (v : Fin n → ℝ),
            (∀ i, |v i| ≤ (n : ℝ)) → ∀ i, |frozen S v i| ≤ 2 * (n : ℝ) ^ 2 := by
          intro S v hv i
          rw [hfrozen_apply]
          calc
            |∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), (v j - v i)| ≤
                ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), |v j - v i| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), 2 * (n : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              have hh : |v j - v i| ≤ |v j| + |v i| := by
                simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (v j) (-v i)
              exact hh.trans (by linarith [hv i, hv j])
            _ = ((Finset.univ.filter (fun j => (i, j) ∈ S)).card : ℝ) * (2 * (n : ℝ)) := by simp
            _ ≤ (n : ℝ) * (2 * (n : ℝ)) := by
              apply mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (show (Finset.univ.filter (fun j => (i, j) ∈ S)).card ≤ n by
                simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => (i, j) ∈ S))
            _ = 2 * (n : ℝ) ^ 2 := by ring
        have hsegment_velocity : ∀ (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ)
            (a b : ℝ), a < b → (∀ t ∈ Set.Ioo a b, flow (frozen S) t p ∈ region S) →
            ∀ i, |frozen S (flow (frozen S) b p) i - frozen S (flow (frozen S) a p) i| ≤
              2 * (n : ℝ) ^ 2 * (b - a) := by
          intro S p a b hab hin i
          let f : ℝ → ℝ := fun t => frozen S (flow (frozen S) t p) i
          let f' : ℝ → ℝ := fun t => frozen S (frozen S (flow (frozen S) t p)) i
          have hd : ∀ t : ℝ, HasDerivAt f (f' t) t := by
            intro t
            exact ((ContinuousLinearMap.proj i ∘L frozen S).hasFDerivAt.comp_hasDerivAt t
              (hflow_deriv (frozen S) p t))
          have hb : ∀ t ∈ Set.Ioo a b, |f' t| ≤ 2 * (n : ℝ) ^ 2 := by
            intro t ht
            apply hfrozen_velocity_bound S _ ?_ i
            intro j
            rw [← hregion_rhs S _ (hin t ht)]
            exact hbound _ _
          let C : NNReal := ⟨2 * (n : ℝ) ^ 2, by positivity⟩
          have hLip : LipschitzOnWith C f (Set.Ioo a b) := by
            apply (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
              (fun t ht => (hd t).hasDerivWithinAt)
            intro t ht
            change ‖f' t‖ ≤ 2 * (n : ℝ) ^ 2
            simpa only [Real.norm_eq_abs] using hb t ht
          have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
          have hLip' := LipschitzOnWith.closure hc.continuousOn hLip
          rw [closure_Ioo hab.ne] at hLip'
          have hh := hLip'.dist_le_mul b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩
          have hC : (C : ℝ) = 2 * (n : ℝ) ^ 2 := rfl
          rw [hC, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab.le)] at hh
          exact hh
        have hpartial_of_deriv : ∀ (x : ℝ → Fin n → ℝ) (T : ℝ), 0 < T →
            ContinuousOn x (Set.Icc 0 T) →
            (∀ t ∈ Set.Ioo 0 T, HasDerivAt x (discreteRhs (x t)) t) → Partial T x := by
          intro x T hT hc hd
          have hLip : LipschitzOnWith (n : NNReal) x (Set.Ioo 0 T) := by
            apply (convex_Ioo 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
              (fun t ht => (hd t ht).hasDerivWithinAt)
            intro t ht
            apply pi_nnnorm_le_iff.mpr
            intro i
            change ‖discreteRhs (x t) i‖ ≤ (n : ℝ)
            simpa only [Real.norm_eq_abs] using hbound (x t) i
          have hcont : ContinuousOn x (closure (Set.Ioo 0 T)) := by
            rwa [closure_Ioo (ne_of_lt hT)]
          refine ⟨hT.le, ?_, ∅, ?_⟩
          · simpa only [closure_Ioo (ne_of_lt hT)] using LipschitzOnWith.closure hcont hLip
          · intro t ht hnot
            exact hd t ht
        have hzero_partial : ∀ x : ℝ → Fin n → ℝ, Partial 0 x := by
          intro x
          refine ⟨le_rfl, ?_, ∅, ?_⟩
          · apply LipschitzOnWith.of_dist_le_mul
            intro s hs t ht
            have hs0 : s = 0 := le_antisymm hs.2 hs.1
            have ht0 : t = 0 := le_antisymm ht.2 ht.1
            simp [hs0, ht0]
          · intro t ht hnot
            exact False.elim (by linarith [ht.1, ht.2])
        have hfrozen_partial : ∀ (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ) (T : ℝ),
            0 ≤ T → (∀ t ∈ Set.Ioo 0 T, flow (frozen S) t p ∈ region S) →
            Partial T (fun t => flow (frozen S) t p) := by
          intro S p T hT hin
          rcases eq_or_lt_of_le hT with hT | hT
          · subst T
            exact hzero_partial _
          apply hpartial_of_deriv _ T hT
          · exact (continuous_iff_continuousAt.mpr (fun t => (hflow_deriv (frozen S) p t).continuousAt)).continuousOn
          · intro t ht
            rw [hregion_rhs S _ (hin t ht)]
            exact hflow_deriv (frozen S) p t
        have hregular_entry : ∀ (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ), p ∈ region S →
            ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, flow (frozen S) t p ∈ region S := by
          intro S p hp
          have hlim : Filter.Tendsto (fun t => flow (frozen S) t p) (nhds 0) (nhds p) := by
            simpa only [ContinuousAt, hflow_zero] using (hflow_deriv (frozen S) p 0).continuousAt
          obtain ⟨ε, hε, hεall⟩ := Metric.eventually_nhds_iff.mp
            (hlim.eventually ((hregion_open S).mem_nhds hp))
          refine ⟨ε, hε, ?_⟩
          intro t ht
          apply hεall
          simpa only [Real.dist_eq, sub_zero, abs_of_pos ht.1] using ht.2
        have hflow_invariant : ∀ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            (L : (Fin n → ℝ) →L[ℝ] ℝ) (p : Fin n → ℝ), L ∘L A = 0 →
            ∀ t : ℝ, L (flow A t p) = L p := by
          intro A L p hLA
          have hd : ∀ t : ℝ, HasDerivAt (fun u => L (flow A u p)) 0 t := by
            intro t
            have heq : L (A (flow A t p)) = 0 := by
              change (L ∘L A) (flow A t p) = 0
              rw [hLA]
              rfl
            have hh : HasDerivAt (fun u => L (flow A u p)) (L (A (flow A t p))) t :=
              L.hasFDerivAt.comp_hasDerivAt t (hflow_deriv A p t)
            rw [heq] at hh
            exact hh
          have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
          intro t
          simpa only [hflow_zero] using hc t 0
        have hgood : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, ∀ i j, |z i - z j| ≠ 1 := by
          simp only [MeasureTheory.ae_all_iff]
          intro i j
          by_cases hij : i = j
          · subst j
            exact Filter.Eventually.of_forall (by intro z; simp)
          · have hp : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, z i - z j ≠ 1 := by
              simpa only [MeasureTheory.ae_iff, not_not] using hnull i j 1 hij
            have hm : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, z i - z j ≠ -1 := by
              simpa only [MeasureTheory.ae_iff, not_not] using hnull i j (-1) hij
            filter_upwards [hp, hm] with z hp hm
            intro h
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
            · exact hp h
            · exact hm h
        have hdistinct : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, Function.Injective z := by
          change ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, ∀ i j, z i = z j → i = j
          simp only [MeasureTheory.ae_all_iff]
          intro i j
          by_cases hij : i = j
          · exact Filter.Eventually.of_forall (fun z _ => hij)
          · have hh : ∀ᵐ z : Fin n → ℝ ∂MeasureTheory.volume, z i - z j ≠ 0 := by
              simpa only [MeasureTheory.ae_iff, not_not] using hnull i j 0 hij
            filter_upwards [hh] with z hz
            intro heq
            exact False.elim (hz (sub_eq_zero.mpr heq))
        have hlinear : ∀ z : Fin n → ℝ, (∀ i j, |z i - z j| ≠ 1) →
            ∃ A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
              (fun y : Fin n → ℝ => discreteRhs y) =ᶠ[nhds z] A := by
          intro z hz
          let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
            ContinuousLinearMap.pi fun i =>
              ∑ j ∈ Finset.univ.filter (fun j => |z i - z j| < 1),
                ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj i)
          have hevent : ∀ᶠ y : Fin n → ℝ in nhds z,
              ∀ i j, (|y i - y j| < 1 ↔ |z i - z j| < 1) := by
            simp only [Filter.eventually_all]
            intro i j
            have hc : Continuous (fun y : Fin n → ℝ => |y i - y j|) :=
              ((continuous_apply i).sub (continuous_apply j)).abs
            by_cases hij : |z i - z j| < 1
            · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hij)] with y hy
              exact iff_of_true hy hij
            · have hgt : 1 < |z i - z j| := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm (hz i j))
              filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hgt)] with y hy
              exact iff_of_false (not_lt_of_gt hy) hij
          have hA : (fun y : Fin n → ℝ => discreteRhs y) =ᶠ[nhds z] A := by
            filter_upwards [hevent] with y hy
            funext i
            simp only [discreteRhs, A, ContinuousLinearMap.pi_apply,
              ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply]
            congr 1
            ext j
            simp [hy i j]
          exact ⟨A, hA⟩
        have hsmooth : ∀ z : Fin n → ℝ, (∀ i j, |z i - z j| ≠ 1) →
            ContDiffAt ℝ 1 (fun y : Fin n → ℝ => discreteRhs y) z := by
          intro z hz
          obtain ⟨A, hA⟩ := hlinear z hz
          exact A.contDiff.contDiffAt.congr_of_eventuallyEq hA
        have hmeas : Measurable (fun y : Fin n → ℝ => discreteRhs y) := by
          apply measurable_pi_lambda
          intro i
          simp only [discreteRhs, Finset.sum_filter]
          apply Finset.measurable_sum
          intro j hj
          apply Measurable.ite
          · exact measurableSet_lt (((continuous_apply i).sub (continuous_apply j)).abs.measurable) measurable_const
          · exact (measurable_pi_apply j).sub (measurable_pi_apply i)
          · exact measurable_const
        have hpartial_solution : ∀ x : ℝ → Fin n → ℝ,
            (∀ T : ℝ, 0 ≤ T → Partial T x) → IsDiscreteSolution x := by
          intro x hx
          have hxc : ContinuousOn x (Set.Ici 0) := by
            intro t ht
            change 0 ≤ t at ht
            have hh := (hx (t + 1) (by linarith)).2.1.continuousOn t ⟨ht, by linarith⟩
            apply hh.mono_of_mem_nhdsWithin
            have hnear : Set.Iio (t + 1) ∈ nhdsWithin t (Set.Ici 0) :=
              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith : t < t + 1))
            filter_upwards [hnear, self_mem_nhdsWithin] with u hu hu0
            exact ⟨hu0, le_of_lt hu⟩
          let xp : ℝ → Fin n → ℝ := fun t => x (max 0 t)
          have hxp : Continuous xp :=
            hxc.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
          have hi : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n,
              IntervalIntegrable (fun u => discreteRhs (x u) i) MeasureTheory.volume 0 t := by
            intro t ht i
            have hm : MeasureTheory.AEStronglyMeasurable (fun u => discreteRhs (xp u) i)
                (MeasureTheory.volume.restrict (Set.uIoc 0 t)) :=
              ((measurable_pi_apply i).comp (hmeas.comp hxp.measurable)).stronglyMeasurable.aestronglyMeasurable
            have hm' : MeasureTheory.AEStronglyMeasurable (fun u => discreteRhs (x u) i)
                (MeasureTheory.volume.restrict (Set.uIoc 0 t)) := by
              apply hm.congr
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with u hu
              rw [Set.uIoc_of_le ht] at hu
              simp only [xp, max_eq_right hu.1.le]
            apply IntervalIntegrable.mono_fun' (g := fun _ : ℝ => (n : ℝ))
              intervalIntegrable_const hm'
            exact Filter.Eventually.of_forall (fun u => by simpa only [Real.norm_eq_abs] using hbound (x u) i)
          refine ⟨hxc, hi, ?_⟩
          intro t ht i
          obtain ⟨bad, hbad⟩ := (hx t ht).2.2
          have hh := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
            (fun u => x u i) (fun u => discreteRhs (x u) i)
            ht bad.finite_toSet.countable
            (((continuous_apply i).continuousOn).comp (hx t ht).2.1.continuousOn (fun _ _ => Set.mem_univ _))
            (fun u hu => (hasDerivAt_pi.mp (hbad u hu.1 hu.2)) i) (hi t ht i)
          linarith
        have hderivAt : ∀ y : ℝ → Fin n → ℝ, IsDiscreteSolution y →
            ∀ t : ℝ, 0 < t → (∀ i j, |y t i - y t j| ≠ 1) →
              HasDerivAt y (discreteRhs (y t)) t := by
          intro y hy t ht hz
          let yp : ℝ → Fin n → ℝ := fun u => y (max 0 u)
          have hyp : Continuous yp :=
            hy.1.comp_continuous (continuous_const.max continuous_id) (fun u => le_max_left 0 u)
          apply hasDerivAt_pi.mpr
          intro i
          have hsm : StronglyMeasurableAtFilter (fun u => discreteRhs (y u) i)
              (nhds t) MeasureTheory.volume := by
            refine ⟨Set.Ici 0, Ici_mem_nhds ht, ?_⟩
            have hm : MeasureTheory.AEStronglyMeasurable (fun u => discreteRhs (yp u) i)
                (MeasureTheory.volume.restrict (Set.Ici 0)) :=
              ((measurable_pi_apply i).comp (hmeas.comp hyp.measurable)).stronglyMeasurable.aestronglyMeasurable
            apply hm.congr
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with u hu
            simp only [yp, max_eq_right (show (0 : ℝ) ≤ u from hu)]
          have hcy : ContinuousAt y t := hy.1.continuousAt (Ici_mem_nhds ht)
          have hc : ContinuousAt (fun u => discreteRhs (y u) i) t :=
            ((continuous_apply i).continuousAt.comp (hsmooth (y t) hz).continuousAt).comp hcy
          have hd := (intervalIntegral.integral_hasDerivAt_right (hy.2.1 t ht.le i) hsm hc).const_add (y 0 i)
          apply hd.congr_of_eventuallyEq
          filter_upwards [Ici_mem_nhds ht] with u hu
          exact hy.2.2 u hu i
        have hlinear_unique : ∀ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
            (f g : ℝ → Fin n → ℝ) (a b : ℝ), a < b →
            ContinuousOn f (Set.Icc a b) → ContinuousOn g (Set.Icc a b) →
            (∀ t ∈ Set.Ioo a b, HasDerivAt f (A (f t)) t) →
            (∀ t ∈ Set.Ioo a b, HasDerivAt g (A (g t)) t) →
            f a = g a → ∀ t ∈ Set.Icc a b, f t = g t := by
          intro A f g a b hab hf hg hfd hgd heq
          have hext : ∀ (F : ℝ → Fin n → ℝ), ContinuousOn F (Set.Icc a b) →
              (∀ t ∈ Set.Ioo a b, HasDerivAt F (A (F t)) t) →
              ∀ t ∈ Set.Ico a b, HasDerivWithinAt F (A (F t)) (Set.Ici t) t := by
            intro F hc hd t ht
            by_cases hat : a = t
            · subst t
              apply hasDerivWithinAt_Ici_of_tendsto_deriv
                (s := Set.Ioo a b) (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
                ((hc a ⟨le_rfl, hab.le⟩).mono Set.Ioo_subset_Icc_self)
                (Ioo_mem_nhdsGT hab)
              have hlim : Filter.Tendsto (fun t => A (F t)) (nhdsWithin a (Set.Ioi a)) (nhds (A (F a))) :=
                A.continuous.continuousAt.tendsto.comp
                  ((hc a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin (by
                    filter_upwards [Ioo_mem_nhdsGT hab] with u hu
                    exact Set.Ioo_subset_Icc_self hu))
              apply hlim.congr'
              filter_upwards [Ioo_mem_nhdsGT hab] with u hu
              exact (hd u hu).deriv.symm
            · exact (hd t ⟨lt_of_le_of_ne ht.1 hat, ht.2⟩).hasDerivWithinAt
          exact ODE_solution_unique (v := fun _ => A) (fun _ => A.lipschitz)
            hf (hext f hf hfd) hg (hext g hg hgd) heq
        have hregular_stable : ∀ (p : Fin n → ℝ) (i j : Fin n),
            (∀ k l, |p k - p l| = 1 → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
            ∀ᶠ q : Fin n → ℝ in nhds p, ∀ k l,
              ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∨
                ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧
                (|q k - q l| < 1 ↔ |p k - p l| < 1) ∧ |q k - q l| ≠ 1 := by
          intro p i j hs
          simp only [Filter.eventually_all]
          intro k l
          by_cases hpair : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
          · exact Filter.Eventually.of_forall (fun _ => Or.inl hpair)
          have hn : |p k - p l| ≠ 1 := fun h => hpair (hs k l h)
          have hc : Continuous (fun q : Fin n → ℝ => |q k - q l|) := by fun_prop
          rcases lt_or_gt_of_ne hn with hl | hr
          · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl)] with q hq
            exact Or.inr ⟨hpair, iff_of_true hq hl, ne_of_lt hq⟩
          · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hr)] with q hq
            exact Or.inr ⟨hpair, iff_of_false (not_lt_of_gt hq) (not_lt_of_gt hr), ne_of_gt hq⟩
        have hswitch_graph : ∀ (p : Fin n → ℝ) (i j : Fin n), i ≠ j → p i - p j = 1 →
            (∀ k l, |p k - p l| = 1 → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
            ∀ Sout, Sout = Finset.univ.filter (fun q : Fin n × Fin n => |p q.1 - p q.2| < 1) →
            (normal i j (frozen Sout p) < 0 ∨ 2 < normal i j (frozen Sout p)) →
            ∃ Snew, (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, flow (frozen Snew) t p ∈ region Snew) ∧
              (∀ q k, frozen Snew q k = frozen Sout q k +
                (if normal i j (frozen Sout p) < 0 then
                  (if k = i then -(q i - q j) else if k = j then q i - q j else 0) else 0)) ∧
              (∀ k l, (k,l) ∈ Snew ↔ |p k - p l| < 1 ∨
                (normal i j (frozen Sout p) < 0 ∧ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)))) := by
          intro p i j hij hp hs Sout hS hsign
          let Sin := Finset.univ.filter (fun q : Fin n × Fin n =>
            |p q.1 - p q.2| < 1 ∨ (q.1 = i ∧ q.2 = j) ∨ (q.1 = j ∧ q.2 = i))
          have hSin : ∀ q k, frozen Sin q k = frozen Sout q k +
              (if k = i then -(q i - q j) else if k = j then q i - q j else 0) := by
            intro q k
            have hrev : |p j - p i| = 1 := by rw [abs_sub_comm, hp, abs_one]
            have hpoint : ∀ l : Fin n,
                (if |p k - p l| < 1 ∨ (k = i ∧ l = j) ∨ (k = j ∧ l = i) then q l - q k else 0) =
                (if |p k - p l| < 1 then q l - q k else 0) +
                  (if k = i ∧ l = j then q j - q i else if k = j ∧ l = i then q i - q j else 0) := by
              intro l
              by_cases h₁ : k = i ∧ l = j
              · rcases h₁ with ⟨rfl, rfl⟩
                simp [hp]
              by_cases h₂ : k = j ∧ l = i
              · rcases h₂ with ⟨rfl, rfl⟩
                simp only [hrev, lt_self_iff_false, false_or, and_self, or_true,
                  if_true, if_false, eq_self_iff_true, add_zero]
                simp [hij, Ne.symm hij]
              · simp only [h₁, h₂, or_false, if_false, add_zero]
            simp only [hfrozen_apply, Sin, hS, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.sum_filter]
            simp_rw [hpoint]
            rw [Finset.sum_add_distrib]
            congr 1
            by_cases hki : k = i
            · subst k
              simp [hij]
            by_cases hkj : k = j
            · subst k
              simp [Ne.symm hij]
            · simp [hki, hkj]
          let Snew := if normal i j (frozen Sout p) < 0 then Sin else Sout
          have hformula : ∀ q k, frozen Snew q k = frozen Sout q k +
              (if normal i j (frozen Sout p) < 0 then
                (if k = i then -(q i - q j) else if k = j then q i - q j else 0) else 0) := by
            intro q k
            by_cases h : normal i j (frozen Sout p) < 0
            · simp only [Snew, if_pos h]
              exact hSin q k
            · simp only [Snew, if_neg h, add_zero]
          have hn : normal i j (frozen Snew p) ≠ 0 := by
            rw [hnormal, hformula, hformula]
            simp only [ite_true, if_neg (Ne.symm hij), hp]
            rcases hsign with h | h
            · simp only [if_pos h]
              rw [hnormal] at h
              linarith
            · simp only [if_neg (by linarith : ¬normal i j (frozen Sout p) < 0)]
              rw [hnormal] at h
              linarith
          obtain ⟨ε, hε, hcross⟩ := hlinear_crossing (frozen Snew) p i j hn
          have hlim : Filter.Tendsto (fun t => flow (frozen Snew) t p) (nhds 0) (nhds p) := by
            simpa only [ContinuousAt, hflow_zero] using (hflow_deriv (frozen Snew) p 0).continuousAt
          have hlow : ∀ᶠ q : Fin n → ℝ in nhds p, -1 < q i - q j :=
            (show Continuous (fun q : Fin n → ℝ => q i - q j) by fun_prop).continuousAt.eventually
              (lt_mem_nhds (by rw [hp]; norm_num : (-1 : ℝ) < p i - p j))
          obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.mp
            (hlim.eventually ((hregular_stable p i j hs).and hlow))
          have hmembership : ∀ k l, (k,l) ∈ Snew ↔ |p k - p l| < 1 ∨
              (normal i j (frozen Sout p) < 0 ∧ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))) := by
            intro k l
            by_cases h : normal i j (frozen Sout p) < 0
            · simp only [Snew, if_pos h, Sin, Finset.mem_filter, Finset.mem_univ, true_and, h]
            · simp only [Snew, if_neg h, h, false_and, or_false]
              rw [hS]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Snew, ⟨min ε η, lt_min hε hη, ?_⟩, hformula, hmembership⟩
          intro t ht
          have hh := hηall (by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
            exact ht.2.trans_le (min_le_right _ _))
          have hc := hcross t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
          have hpair : if normal i j (frozen Sout p) < 0 then
              |flow (frozen Snew) t p i - flow (frozen Snew) t p j| < 1
              else 1 < |flow (frozen Snew) t p i - flow (frozen Snew) t p j| := by
            rcases hsign with h | h
            · have hn' : normal i j (frozen Snew p) < 0 := by
                rw [hnormal, hformula, hformula]
                simp only [if_pos h, ite_true, if_neg (Ne.symm hij), hp]
                rw [hnormal] at h
                linarith
              rw [if_neg (not_lt_of_gt hn'), hp] at hc
              simp only [if_pos h]
              exact abs_lt.mpr ⟨hh.2, hc⟩
            · have hn' : 0 < normal i j (frozen Snew p) := by
                rw [hnormal, hformula, hformula]
                simp only [if_neg (by linarith : ¬normal i j (frozen Sout p) < 0), add_zero]
                exact lt_trans (by norm_num) h
              rw [if_pos hn', hp] at hc
              simp only [if_neg (by linarith : ¬normal i j (frozen Sout p) < 0)]
              exact hc.trans_le (le_abs_self _)
          intro k l
          have hmem := hmembership k l
          rcases hh.1 k l with hkl | hkl
          · have hpp : |p k - p l| = 1 := by
              rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hp, abs_one]
              · rw [abs_sub_comm, hp, abs_one]
            have habs : |flow (frozen Snew) t p k - flow (frozen Snew) t p l| =
                |flow (frozen Snew) t p i - flow (frozen Snew) t p j| := by
              rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact abs_sub_comm _ _
            rw [habs]
            have hm : (k,l) ∈ Snew ↔ normal i j (frozen Sout p) < 0 := by
              rw [hmem, hpp]
              simp [hkl]
            simp only [hm]
            exact hpair
          · by_cases hm : (k,l) ∈ Snew
            · simp only [if_pos hm]
              apply hkl.2.1.mpr
              exact (hmem.mp hm).resolve_right (fun h => hkl.1 h.2)
            · simp only [if_neg hm]
              have hnot : ¬ |flow (frozen Snew) t p k - flow (frozen Snew) t p l| < 1 := by
                intro h
                exact hm (hmem.mpr (Or.inl (hkl.2.1.mp h)))
              exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hkl.2.2)
        have hpartial_restrict : ∀ a b x y, 0 ≤ a → a ≤ b → Partial b x →
            Set.EqOn y x (Set.Icc 0 a) → Partial a y := by
          intro a b x y ha hab hx heq
          have hsub : Set.Icc 0 a ⊆ Set.Icc 0 b := Set.Icc_subset_Icc le_rfl hab
          refine ⟨ha, ?_, ?_⟩
          · apply LipschitzOnWith.of_dist_le_mul
            intro u hu v hv
            rw [heq hu, heq hv]
            exact hx.2.1.dist_le_mul u (hsub hu) v (hsub hv)
          · obtain ⟨bad, hbad⟩ := hx.2.2
            refine ⟨bad, ?_⟩
            intro u hu hnot
            have hevent : y =ᶠ[nhds u] x := by
              filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
              exact heq ⟨ht.1.le, ht.2.le⟩
            rw [heq ⟨hu.1.le, hu.2.le⟩]
            exact (hbad u ⟨hu.1, hu.2.trans_le hab⟩ hnot).congr_of_eventuallyEq hevent
        let Entry : Finset (Fin n × Fin n) → (Fin n → ℝ) → Prop := fun S p =>
          (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, flow (frozen S) t p ∈ region S) ∧
          ∀ (y : ℝ → Fin n → ℝ), IsDiscreteSolution y →
            ∀ a : ℝ, 0 ≤ a → y a = p →
              ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo a (a + ε), y t ∈ region S
        have hentry_regular : ∀ S p, p ∈ region S → Entry S p := by
          intro S p hp
          refine ⟨hregular_entry S p hp, ?_⟩
          intro y hy a ha heq
          let yp : ℝ → Fin n → ℝ := fun u => y (max 0 u)
          have hc : Continuous yp := hy.1.comp_continuous
            (continuous_const.max continuous_id) (fun u => le_max_left 0 u)
          have hl : Filter.Tendsto yp (nhds a) (nhds p) := by
            rw [← heq]
            simpa only [ContinuousAt, yp, max_eq_right ha] using (hc.continuousAt (x := a))
          obtain ⟨ε, hε, hεall⟩ := Metric.eventually_nhds_iff.mp
            (hl.eventually ((hregion_open S).mem_nhds hp))
          refine ⟨ε, hε, ?_⟩
          intro t ht
          have hh := hεall (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [ht.2])
          change yp t ∈ region S at hh
          simpa only [yp, max_eq_right (ha.trans ht.1.le)] using hh
        have hentry_switch : ∀ p i j, i ≠ j → p i - p j = 1 →
            (∀ k l, |p k - p l| = 1 → (k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
            ∀ Sout, Sout = Finset.univ.filter (fun q : Fin n × Fin n => |p q.1 - p q.2| < 1) →
            (∀ᶠ q : Fin n → ℝ in nhds p, ∀ k,
              discreteRhs q k = frozen Sout q k +
                (if k = i then -g (q i - q j) else if k = j then g (q i - q j) else 0)) →
            (normal i j (frozen Sout p) < 0 ∨ 2 < normal i j (frozen Sout p)) →
            ∃ Snew, Entry Snew p ∧
              (∀ q k, frozen Snew q k = frozen Sout q k +
                (if normal i j (frozen Sout p) < 0 then
                  (if k = i then -(q i - q j) else if k = j then q i - q j else 0) else 0)) := by
          intro p i j hij hp hs Sout hS hrep hsign
          obtain ⟨Snew, hflowentry, hformula, hmem⟩ := hswitch_graph p i j hij hp hs Sout hS hsign
          refine ⟨Snew, ⟨hflowentry, ?_⟩, hformula⟩
          intro y hy a ha heq
          have hnrep := hpair_normal (frozen Sout) p i j hij hrep
          have hdepart : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo a (a + ε),
              if normal i j (frozen Sout p) < 0 then y t i - y t j < 1
              else 1 < y t i - y t j := by
            rcases hsign with hneg | hpos
            · obtain ⟨c, hc, hcq⟩ := hpair_negative (frozen Sout) p i j hp hnrep hneg
              obtain ⟨ε, hε, he⟩ := hdeparture y hy a j i c ha hc (by simpa only [heq] using hcq)
              refine ⟨ε, hε, ?_⟩
              intro t ht
              simp only [if_pos hneg]
              have hh := he t ht
              rw [heq] at hh
              linarith
            · obtain ⟨c, hc, hcq⟩ := hpair_positive (frozen Sout) p i j hp hnrep hpos
              obtain ⟨ε, hε, he⟩ := hdeparture y hy a i j c ha hc (by simpa only [heq] using hcq)
              refine ⟨ε, hε, ?_⟩
              intro t ht
              simp only [if_neg (by linarith : ¬normal i j (frozen Sout p) < 0)]
              simpa only [heq, hp] using he t ht
          obtain ⟨ε, hε, he⟩ := hdepart
          let yp : ℝ → Fin n → ℝ := fun u => y (max 0 u)
          have hc : Continuous yp := hy.1.comp_continuous
            (continuous_const.max continuous_id) (fun u => le_max_left 0 u)
          have hl : Filter.Tendsto yp (nhds a) (nhds p) := by
            rw [← heq]
            simpa only [ContinuousAt, yp, max_eq_right ha] using (hc.continuousAt (x := a))
          have hlow : ∀ᶠ q : Fin n → ℝ in nhds p, -1 < q i - q j :=
            (show Continuous (fun q : Fin n → ℝ => q i - q j) by fun_prop).continuousAt.eventually
              (lt_mem_nhds (by rw [hp]; norm_num : (-1 : ℝ) < p i - p j))
          obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.mp
            (hl.eventually ((hregular_stable p i j hs).and hlow))
          refine ⟨min ε η, lt_min hε hη, ?_⟩
          intro t ht
          have htε : t ∈ Set.Ioo a (a + ε) := ⟨ht.1, by linarith [min_le_left ε η, ht.2]⟩
          have hdist : dist t a < η := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [min_le_right ε η, ht.2]
          have hh := hηall hdist
          simp only [yp, max_eq_right (ha.trans ht.1.le)] at hh
          have hpairs : if normal i j (frozen Sout p) < 0 then |y t i - y t j| < 1
              else 1 < |y t i - y t j| := by
            have hd := he t htε
            split_ifs with h
            · rw [if_pos h] at hd
              exact abs_lt.mpr ⟨hh.2, hd⟩
            · rw [if_neg h] at hd
              exact hd.trans_le (le_abs_self _)
          intro k l
          rcases hh.1 k l with hkl | hkl
          · have hpp : |p k - p l| = 1 := by
              rcases hkl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · rw [hp, abs_one]
              · rw [abs_sub_comm, hp, abs_one]
            have habs : |y t k - y t l| = |y t i - y t j| := by
              rcases hkl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · rfl
              · exact abs_sub_comm _ _
            have hm : (k,l) ∈ Snew ↔ normal i j (frozen Sout p) < 0 := by
              rw [hmem, hpp]
              simp only [lt_self_iff_false, false_or, hkl, and_true]
            simp only [hm, habs]
            exact hpairs
          · by_cases hm : (k,l) ∈ Snew
            · simp only [if_pos hm]
              exact hkl.2.1.mpr ((hmem k l).mp hm |>.resolve_right (fun h => hkl.1 h.2))
            · simp only [if_neg hm]
              have hnot : ¬ |y t k - y t l| < 1 := by
                intro h
                exact hm ((hmem k l).mpr (Or.inl (hkl.2.1.mp h)))
              exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hkl.2.2)
        have hsegment_unique : ∀ S p, Entry S p → ∀ y,
            IsDiscreteSolution y → ∀ a, 0 ≤ a → y a = p →
            ∀ T, 0 < T → (∀ t ∈ Set.Ioo 0 T, flow (frozen S) t p ∈ region S) →
            ∀ t ∈ Set.Icc 0 T, y (a + t) = flow (frozen S) t p := by
          intro S p hentry y hy a ha heq T hT hin
          obtain ⟨ε, hε, he⟩ := hentry.2 y hy a ha heq
          let f : ℝ → Fin n → ℝ := fun t => y (a + t)
          let F : ℝ → Fin n → ℝ := fun t => flow (frozen S) t p
          have hfc : ContinuousOn f (Set.Icc 0 T) :=
            hy.1.comp (continuous_const.add continuous_id).continuousOn
              (fun t ht => (show 0 ≤ a+t from add_nonneg ha ht.1))
          have hFc : Continuous F := continuous_iff_continuousAt.mpr
            (fun t => (hflow_deriv (frozen S) p t).continuousAt)
          have hlin : ∀ b, 0 < b → b ≤ T → (∀ t ∈ Set.Ioo 0 b, f t ∈ region S) →
              ∀ t ∈ Set.Icc 0 b, f t = F t := by
            intro b hb hbT hyin
            apply hlinear_unique (frozen S) f F 0 b hb
              (hfc.mono (Set.Icc_subset_Icc le_rfl hbT)) hFc.continuousOn
            · intro t ht
              have hd := hderivAt y hy (a+t) (by linarith [ht.1])
                (hregion_regular S _ (hyin t ht))
              have hs : HasDerivAt (fun t : ℝ => a+t) 1 t := by
                simpa using (hasDerivAt_id t).const_add a
              have hd' := hd.scomp t hs
              have hdd : HasDerivAt f (discreteRhs (f t)) t := by
                simpa only [Function.comp_def, one_smul] using hd'
              rw [hregion_rhs S _ (hyin t ht)] at hdd
              exact hdd
            · intro t ht
              exact hflow_deriv (frozen S) p t
            · simpa only [f, F, add_zero, hflow_zero] using heq
          by_cases hall : ∀ t ∈ Set.Ioo 0 T, f t ∈ region S
          · exact hlin T hT le_rfl hall
          push_neg at hall
          obtain ⟨b, hb, hbnot⟩ := hall
          have hbε : ε ≤ b := by
            by_contra h
            exact hbnot (he (a+b) ⟨by linarith [hb.1], by linarith [lt_of_not_ge h]⟩)
          let B : Set ℝ := {t | t ∈ Set.Icc (ε/2) b ∧ f t ∉ region S}
          have hBne : B.Nonempty := ⟨b, ⟨⟨by linarith, le_rfl⟩, hbnot⟩⟩
          have hBlo : BddBelow B := ⟨ε/2, fun t ht => ht.1.1⟩
          have hBclosed : IsClosed B := by
            have hc : ContinuousOn f (Set.Icc (ε/2) b) :=
              hfc.mono (Set.Icc_subset_Icc (by linarith) hb.2.le)
            exact (hc.preimage_isClosed_of_isClosed isClosed_Icc (hregion_open S).isClosed_compl)
          let c : ℝ := sInf B
          have hcB : c ∈ B := hBclosed.csInf_mem hBne hBlo
          have hc : 0 < c := by linarith [hcB.1.1]
          have hcT : c < T := hcB.1.2.trans_lt hb.2
          have hyin : ∀ t ∈ Set.Ioo 0 c, f t ∈ region S := by
            intro t ht
            by_cases hsmall : t < ε/2
            · exact he (a+t) ⟨by linarith [ht.1], by linarith⟩
            · by_contra hnot
              have htB : t ∈ B := ⟨⟨le_of_not_gt hsmall, ht.2.le.trans hcB.1.2⟩, hnot⟩
              have hh : c ≤ t := csInf_le hBlo htB
              linarith [ht.2]
          have heqc := hlin c hc hcT.le hyin c ⟨hc.le, le_rfl⟩
          exact False.elim (hcB.2 (heqc.symm ▸ hin c ⟨hc, hcT⟩))
        have hvelocity_closure : ∀ S p, p ∈ closure (region S) →
            ∀ i, |frozen S p i| ≤ (n : ℝ) := by
          intro S p hp i
          apply closure_minimal (t := {q | |frozen S q i| ≤ (n : ℝ)}) ?_ ?_ hp
          · intro q hq
            change |frozen S q i| ≤ (n : ℝ)
            rw [← hregion_rhs S q hq]
            exact hbound q i
          · exact isClosed_le (by fun_prop) continuous_const
        have hentry_closure : ∀ S p, Entry S p → p ∈ closure (region S) := by
          intro S p hp
          obtain ⟨ε, hε, he⟩ := hp.1
          have hc : Continuous (fun t => flow (frozen S) t p) :=
            continuous_iff_continuousAt.mpr (fun t => (hflow_deriv (frozen S) p t).continuousAt)
          have hh := (hc.continuousAt (x := 0)).continuousWithinAt.mem_closure_image
            (s := Set.Ioo 0 ε) (by rw [closure_Ioo hε.ne]; exact ⟨le_rfl, hε.le⟩)
          rw [hflow_zero] at hh
          exact closure_mono (show (fun t => flow (frozen S) t p) '' Set.Ioo 0 ε ⊆ region S by
            rintro q ⟨t, ht, rfl⟩; exact he t ht) hh
        have hexit_switch : ∀ S p T, 0 < T →
            (∀ t ∈ Set.Ioo 0 T, flow (frozen S) t p ∈ region S) →
            flow (frozen S) T p ∉ region S → flow (frozen S) T p ∈ closure (region S) →
            (∀ i j, |flow (frozen S) T p i - flow (frozen S) T p j| = 1 →
              ∀ k l, |flow (frozen S) T p k - flow (frozen S) T p l| = 1 →
                (k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
            (∀ i j, i ≠ j → flow (frozen S) T p i - flow (frozen S) T p j = 1 →
              normal i j ∘L frozen S ≠ 0 →
                normal i j (frozen S (flow (frozen S) T p)) ≠ 0) →
            ∃ Snew, Entry Snew (flow (frozen S) T p) ∧
              (∑ i, frozen S (flow (frozen S) T p) i ^ 2) + 2 ≤
                ∑ i, frozen Snew (flow (frozen S) T p) i ^ 2 := by
          intro S p T hT hinside houtside hclosure hsimpall htransall
          let x : ℝ → Fin n → ℝ := fun t => flow (frozen S) t p
          obtain ⟨i, j, hval⟩ : ∃ i j : Fin n, x T i - x T j = 1 := by
            obtain ⟨i, j, hij_boundary⟩ := hregion_boundary S _ hclosure houtside
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hij_boundary with hval | hval
            · exact ⟨i, j, hval⟩
            · exact ⟨j, i, by linarith⟩
          have hij_boundary : |x T i - x T j| = 1 := by rw [hval, abs_one]
          have hsimp := hsimpall i j hij_boundary
          have hij : i ≠ j := by intro h; simp [h] at hij_boundary
          have hnormal_ne : normal i j ∘L frozen S ≠ 0 := by
            intro hzero
            have heq := hflow_invariant (frozen S) (normal i j) p hzero T
            have heq' := hflow_invariant (frozen S) (normal i j) p hzero (T/2)
            have hz' := hregion_regular S _ (hinside (T/2) ⟨by linarith, by linarith⟩) i j
            have hsame : normal i j (x (T/2)) = normal i j (x T) := heq'.trans heq.symm
            rw [hnormal, hnormal] at hsame
            exact hz' (by rw [hsame]; exact hij_boundary)
          have htransverse : normal i j (frozen S (x T)) ≠ 0 :=
            htransall i j hij hval hnormal_ne
          obtain ⟨Sout, hSout, hrep⟩ := hpair_linear (x T) i j hij hval hsimp
          have hnrep := hpair_normal (frozen Sout) (x T) i j hij hrep
          have hxc : Continuous x := continuous_iff_continuousAt.mpr
            (fun t => (hflow_deriv (frozen S) p t).continuousAt)
          have hlim : Filter.Tendsto x (nhdsWithin T (Set.Ioo 0 T)) (nhds (x T)) :=
            hxc.continuousAt.continuousWithinAt
          have hd : HasDerivAt (fun t => normal i j (x t)) (normal i j (frozen S (x T))) T :=
            (normal i j).hasFDerivAt.comp_hasDerivAt T (hflow_deriv (frozen S) p T)
          have hxn : Continuous (fun t => normal i j (x t)) := (normal i j).continuous.comp hxc
          have hxin : Continuous (fun t => normal i j (frozen S (x t))) :=
            (normal i j).continuous.comp ((frozen S).continuous.comp hxc)
          have hxout : Continuous (fun t => normal i j (frozen Sout (x t))) :=
            (normal i j).continuous.comp ((frozen Sout).continuous.comp hxc)
          have hdir : if (i,j) ∈ S then 2 < normal i j (frozen Sout (x T))
              else normal i j (frozen Sout (x T)) < 0 := by
            by_cases hedge : (i, j) ∈ S
            · simp only [if_pos hedge]
              have hbelow : ∀ t ∈ Set.Ioo 0 T, normal i j (x t) < normal i j (x T) := by
                intro t ht
                rw [hnormal, hnormal, hval]
                have hh := hinside t ht i j
                simp only [if_pos hedge] at hh
                exact (abs_lt.mp hh).2
              have hv := hleft_deriv_nonneg _ _ 0 T hT hd hbelow
              have hrelation : normal i j (frozen S (x T)) =
                  normal i j (frozen Sout (x T)) - 2 := by
                have hc₁ : Continuous (fun t => normal i j (frozen S (x t))) := hxin
                have hc₂ : Continuous (fun t => normal i j (frozen Sout (x t)) - 2 * normal i j (x t)) :=
                  hxout.sub (continuous_const.mul hxn)
                have heq : ∀ᶠ t : ℝ in nhdsWithin T (Set.Ioo 0 T),
                    normal i j (frozen S (x t)) = normal i j (frozen Sout (x t)) - 2 * normal i j (x t) := by
                  filter_upwards [hlim.eventually hnrep, self_mem_nhdsWithin] with t ht htin
                  have hh := hinside t htin i j
                  simp only [if_pos hedge] at hh
                  rw [hregion_rhs S _ (hinside t htin)] at ht
                  dsimp [g] at ht
                  rw [if_pos hh] at ht
                  exact ht
                have hh := hleft_eq _ _ T hT hc₁.continuousAt hc₂.continuousAt heq
                simpa only [hnormal, hval, mul_one] using hh
              have hv' : 0 < normal i j (frozen S (x T)) := lt_of_le_of_ne hv (Ne.symm htransverse)
              linarith
            · simp only [if_neg hedge]
              have hpos : 0 < normal i j (x T) := by rw [hnormal, hval]; norm_num
              have hcn : Continuous (fun t => normal i j (x t)) := hxn
              obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.mp
                (hcn.continuousAt.eventually (lt_mem_nhds hpos))
              let a : ℝ := max 0 (T - η / 2)
              have ha : a < T := max_lt hT (by linarith)
              have habove : ∀ t ∈ Set.Ioo a T, normal i j (x T) < normal i j (x t) := by
                intro t ht
                have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
                have hdist : dist t T < η := by
                  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
                  have hh : T - η / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
                  linarith
                have hp' := hηall hdist
                have hh := hinside t ⟨ht0, ht.2⟩ i j
                simp only [if_neg hedge] at hh
                rw [hnormal, hnormal, hval]
                rw [hnormal] at hp'
                rwa [abs_of_pos hp'] at hh
              have hv := hleft_deriv_nonpos _ _ a T ha hd habove
              have hrelation : normal i j (frozen S (x T)) = normal i j (frozen Sout (x T)) := by
                have hc₁ : Continuous (fun t => normal i j (frozen S (x t))) := hxin
                have hc₂ : Continuous (fun t => normal i j (frozen Sout (x t))) := hxout
                apply hleft_eq _ _ T hT hc₁.continuousAt hc₂.continuousAt
                filter_upwards [hlim.eventually hnrep, self_mem_nhdsWithin] with t ht htin
                have hh := hinside t htin i j
                simp only [if_neg hedge] at hh
                rw [hregion_rhs S _ (hinside t htin)] at ht
                dsimp [g] at ht
                rw [if_neg (not_lt_of_gt hh)] at ht
                simpa only [mul_zero, sub_zero] using ht
              have hv' : normal i j (frozen S (x T)) < 0 := lt_of_le_of_ne hv htransverse
              linarith
          have hsign : normal i j (frozen Sout (x T)) < 0 ∨ 2 < normal i j (frozen Sout (x T)) := by
            by_cases hedge : (i,j) ∈ S
            · exact Or.inr (by simpa only [if_pos hedge] using hdir)
            · exact Or.inl (by simpa only [if_neg hedge] using hdir)
          obtain ⟨Snew, hEntry, hnew⟩ := hentry_switch (x T) i j hij hval hsimp Sout hSout hrep hsign
          have hinformula : ∀ k, frozen S (x T) k = frozen Sout (x T) k +
              (if (i,j) ∈ S then (if k = i then -(1:ℝ) else if k = j then 1 else 0) else 0) := by
            intro k
            have hc₁ : Continuous (fun t => frozen S (x t) k) :=
              (continuous_apply k).comp ((frozen S).continuous.comp hxc)
            have hc₂ : Continuous (fun t => frozen Sout (x t) k +
                (if (i,j) ∈ S then
                  (if k = i then -(x t i - x t j) else if k = j then x t i - x t j else 0)
                  else 0)) := by
              apply ((continuous_apply k).comp ((frozen Sout).continuous.comp hxc)).add
              have hcoord : Continuous (fun t => x t i - x t j) :=
                ((continuous_apply i).comp hxc).sub ((continuous_apply j).comp hxc)
              by_cases hedge : (i,j) ∈ S
              · simp only [if_pos hedge]
                by_cases hki : k = i
                · simp only [if_pos hki]
                  exact hcoord.neg
                · simp only [if_neg hki]
                  by_cases hkj : k = j
                  · simp only [if_pos hkj]
                    exact hcoord
                  · simp only [if_neg hkj]
                    exact continuous_const
              · simp only [if_neg hedge]
                exact continuous_const
            have hev : ∀ᶠ t : ℝ in nhdsWithin T (Set.Ioo 0 T),
                frozen S (x t) k = frozen Sout (x t) k +
                  (if (i,j) ∈ S then
                    (if k = i then -(x t i - x t j) else if k = j then x t i - x t j else 0)
                    else 0) := by
              filter_upwards [hlim.eventually hrep, self_mem_nhdsWithin] with t ht htin
              rw [hregion_rhs S _ (hinside t htin)] at ht
              have hh := hinside t htin i j
              by_cases hedge : (i,j) ∈ S
              · simp only [if_pos hedge] at hh ⊢
                have hh' : |x t i - x t j| < 1 := hh
                simpa only [g, if_pos hh'] using ht k
              · simp only [if_neg hedge] at hh ⊢
                have hn : ¬ |x t i - x t j| < 1 := not_lt_of_gt hh
                have hk := ht k
                simp only [g, if_neg hn, neg_zero] at hk
                simpa only [ite_self, add_zero] using hk
            have hh := hleft_eq _ _ T hT hc₁.continuousAt hc₂.continuousAt hev
            simpa only [hval] using hh
          refine ⟨Snew, hEntry, ?_⟩
          by_cases hedge : (i,j) ∈ S
          · have hpos : 2 < normal i j (frozen Sout (x T)) := by
              simpa only [if_pos hedge] using hdir
            have hv : 0 ≤ frozen S (x T) i - frozen S (x T) j := by
              rw [hinformula, hinformula]
              simp only [if_pos hedge, ite_true, if_neg (Ne.symm hij)]
              rw [hnormal] at hpos
              linarith
            have heq : (fun k => frozen S (x T) k + (if k = i then (1:ℝ) else 0) -
                (if k = j then (1:ℝ) else 0)) = frozen Snew (x T) := by
              funext k
              rw [hnew, hinformula]
              simp only [if_pos hedge, if_neg (by linarith : ¬normal i j (frozen Sout (x T)) < 0), add_zero, hval]
              by_cases hki : k = i
              · subst k; simp only [ite_true, if_neg hij]; ring
              · by_cases hkj : k = j
                · subst k; simp only [if_neg (Ne.symm hij), ite_true]; ring
                · simp only [if_neg hki, if_neg hkj]; ring
            have hh := hswitch_jump (frozen S (x T)) i j 1 hij (by norm_num) (by simpa using hv)
            exact hh.trans_eq (Finset.sum_congr rfl (fun k _ =>
              congrArg (fun r : ℝ => r^2) (congrFun heq k)))
          · have hneg : normal i j (frozen Sout (x T)) < 0 := by
              simpa only [if_neg hedge] using hdir
            have hv : 0 ≤ (-1:ℝ) * (frozen S (x T) i - frozen S (x T) j) := by
              rw [hinformula, hinformula]
              simp only [if_neg hedge, add_zero]
              rw [hnormal] at hneg
              linarith
            have heq : (fun k => frozen S (x T) k + (if k = i then (-1:ℝ) else 0) -
                (if k = j then (-1:ℝ) else 0)) = frozen Snew (x T) := by
              funext k
              rw [hnew, hinformula]
              simp only [if_neg hedge, if_pos hneg, add_zero, hval]
              by_cases hki : k = i
              · subst k; simp only [ite_true, if_neg hij]; ring
              · by_cases hkj : k = j
                · subst k; simp only [if_neg (Ne.symm hij), ite_true]; ring
                · simp only [if_neg hki, if_neg hkj]; ring
            have hh := hswitch_jump (frozen S (x T)) i j (-1) hij (by norm_num) hv
            exact hh.trans_eq (Finset.sum_congr rfl (fun k _ =>
              congrArg (fun r : ℝ => r^2) (congrFun heq k)))
        have hproper_criterion : ∀ x : ℝ → Fin n → ℝ,
            IsDiscreteSolution x → Function.Injective (x 0) →
            (∀ y : ℝ → Fin n → ℝ, IsDiscreteSolution y → y 0 = x 0 →
              ∀ t : ℝ, 0 ≤ t → y t = x t) →
            (∀ T : ℝ, ∃ bad : Finset ℝ, ∀ t ∈ Set.Ioo 0 T, t ∉ bad →
              HasDerivAt x (discreteRhs (x t)) t) →
            IsProperDiscreteSolution x := by
          intro x hx hinj huni hpieces
          refine ⟨hx, huni, ?_, ?_⟩
          · intro T
            obtain ⟨bad, hbad⟩ := hpieces (T + 1)
            apply ((bad.finite_toSet).union (Set.finite_singleton (0 : ℝ))).subset
            intro t ht
            by_cases ht0 : t = 0
            · exact Or.inr ht0
            · apply Or.inl
              by_contra hnot
              have hd := hbad t ⟨lt_of_le_of_ne ht.1.1 (Ne.symm ht0), by linarith [ht.1.2]⟩ hnot
              exact ht.2 hd.differentiableAt
          · intro i j t ht heq t' htt'
            obtain ⟨bad, hbad⟩ := hpieces t
            have heq0 := hno_collision x bad 0 t ht
              (hx.1.mono (fun u hu => hu.1)) hbad i j heq
            have hij : i = j := hinj heq0
            rw [hij]
        filter_upwards [hgood, hdistinct, hae_simple, hae_tangent] with z hz hzinj hsimple htangent
        suffices htrajectory : ∃ x : ℝ → Fin n → ℝ, x 0 = z ∧
            (∀ T : ℝ, 0 ≤ T → Partial T x) ∧
            (∀ y : ℝ → Fin n → ℝ, IsDiscreteSolution y → y 0 = z →
              ∀ t : ℝ, 0 ≤ t → y t = x t) by
          obtain ⟨x, hx0, hx, huni⟩ := htrajectory
          refine ⟨x, hx0, hproper_criterion x (hpartial_solution x hx) ?_ ?_ ?_⟩
          · simpa only [hx0] using hzinj
          · intro y hy hy0
            exact huni y hy (hy0.trans hx0)
          · intro T
            by_cases hT : 0 ≤ T
            · exact (hx T hT).2.2
            · exact ⟨∅, fun t ht hnot => False.elim (by linarith [ht.1, ht.2])⟩
        by_contra hnot
        let Data := ℝ × (ℝ → Fin n → ℝ) × Finset (Fin n × Fin n)
        let Valid : Data → Prop := fun q =>
          Partial q.1 q.2.1 ∧ q.2.1 0 = z ∧ Entry q.2.2 (q.2.1 q.1) ∧
            ∀ y : ℝ → Fin n → ℝ, IsDiscreteSolution y → y 0 = z →
              ∀ u ∈ Set.Icc 0 q.1, y u = q.2.1 u
        let State := {q : Data // Valid q}
        let R : State → State → Prop := fun q r =>
          q.val.1 < r.val.1 ∧
          Set.EqOn r.val.2.1 q.val.2.1 (Set.Icc 0 q.val.1) ∧
          (∀ u ∈ Set.Icc q.val.1 r.val.1,
            r.val.2.1 u = flow (frozen q.val.2.2) (u-q.val.1) (q.val.2.1 q.val.1)) ∧
          (∀ u ∈ Set.Ioo 0 (r.val.1-q.val.1),
            flow (frozen q.val.2.2) u (q.val.2.1 q.val.1) ∈ region q.val.2.2) ∧
          (∀ i, |frozen q.val.2.2 (r.val.2.1 r.val.1) i| ≤ (n : ℝ)) ∧
          (∑ i, frozen q.val.2.2 (r.val.2.1 r.val.1) i ^ 2) + 2 ≤
            ∑ i, frozen r.val.2.2 (r.val.2.1 r.val.1) i ^ 2
        have hstep : ∀ q : State, ∃ r : State, R q r := by
          intro q
          let a := q.val.1
          let x := q.val.2.1
          let S := q.val.2.2
          let p := x a
          have hq : Partial a x ∧ x 0 = z ∧ Entry S p ∧
              ∀ y, IsDiscreteSolution y → y 0 = z →
                ∀ u ∈ Set.Icc 0 a, y u = x u := q.property
          have ha := hq.1.1
          rcases hfirst_exit (frozen S) p (region S) (hregion_open S) hq.2.2.1.1 with
            hforever | ⟨T, hT, hin, hout, hcl⟩
          · let X : ℝ → Fin n → ℝ := fun u => if u ≤ a then x u else flow (frozen S) (u-a) p
            have hX0 : X 0 = z := by simpa only [X, if_pos ha] using hq.2.1
            have hp : ∀ b, 0 ≤ b → Partial b X := by
              intro b hb
              by_cases hba : b ≤ a
              · exact hpartial_restrict b a x X hb hba hq.1
                  (fun u hu => by simp only [X, if_pos (hu.2.trans hba)])
              · have hbp : 0 < b-a := sub_pos.mpr (lt_of_not_ge hba)
                have hf := hfrozen_partial S p (b-a) hbp.le (fun t ht => hforever t ht.1)
                have hh := hpartial_concat a (b-a) x (fun t => flow (frozen S) t p)
                  hq.1 hf (hflow_zero (frozen S) p)
                simpa only [show a+(b-a)=b by ring] using hh
            have huni : ∀ y, IsDiscreteSolution y → y 0 = z →
                ∀ u, 0 ≤ u → y u = X u := by
              intro y hy hy0 u hu
              by_cases hua : u ≤ a
              · simpa only [X, if_pos hua] using hq.2.2.2 y hy hy0 u ⟨hu,hua⟩
              · have hay : y a = p := hq.2.2.2 y hy hy0 a ⟨ha,le_rfl⟩
                have hh := hsegment_unique S p hq.2.2.1 y hy a ha hay (u-a+1)
                  (by linarith [lt_of_not_ge hua]) (fun t ht => hforever t ht.1)
                  (u-a) ⟨by linarith [lt_of_not_ge hua], by linarith⟩
                simpa only [X, if_neg hua, show a+(u-a)=u by ring] using hh
            exact False.elim (hnot ⟨X,hX0,hp,huni⟩)
          · let X : ℝ → Fin n → ℝ := fun u => if u ≤ a then x u else flow (frozen S) (u-a) p
            have hX : Partial (a+T) X := hpartial_concat a T x
              (fun t => flow (frozen S) t p) hq.1 (hfrozen_partial S p T hT.le hin)
              (hflow_zero (frozen S) p)
            have hX0 : X 0 = z := by simpa only [X, if_pos ha] using hq.2.1
            have hXT : X (a+T) = flow (frozen S) T p := by
              simp only [X, if_neg (by linarith : ¬a+T ≤ a), add_sub_cancel_left]
            obtain ⟨Snew, hEntry, hjump⟩ := hexit_switch S p T hT hin hout hcl
              (by intro i j hij k l hkl
                  apply hsimple (a+T) X hX hX0 i j
                  · simpa only [hXT] using hij
                  · simpa only [hXT] using hkl)
              (by intro i j hij hval hne
                  have hh := htangent S i j 1 hij (by decide) hne (a+T) X hX hX0
                    (by simpa only [hXT, hnormal, Int.cast_one] using hval)
                  simpa only [hXT] using hh)
            have huniq : ∀ y, IsDiscreteSolution y → y 0 = z →
                ∀ u ∈ Set.Icc 0 (a+T), y u = X u := by
              intro y hy hy0 u hu
              by_cases hua : u ≤ a
              · simpa only [X, if_pos hua] using hq.2.2.2 y hy hy0 u ⟨hu.1,hua⟩
              · have hay : y a = p := hq.2.2.2 y hy hy0 a ⟨ha,le_rfl⟩
                have hh := hsegment_unique S p hq.2.2.1 y hy a ha hay T hT hin
                  (u-a) ⟨by linarith [lt_of_not_ge hua], by linarith [hu.2]⟩
                simpa only [X, if_neg hua, show a+(u-a)=u by ring] using hh
            let r : State := ⟨(a+T, X, Snew), hX, hX0, by simpa only [hXT] using hEntry, huniq⟩
            refine ⟨r, ?_⟩
            change a < a+T ∧ Set.EqOn X x (Set.Icc 0 a) ∧
              (∀ u ∈ Set.Icc a (a+T), X u = flow (frozen S) (u-a) p) ∧
              (∀ u ∈ Set.Ioo 0 (a+T-a), flow (frozen S) u p ∈ region S) ∧
              (∀ i, |frozen S (X (a+T)) i| ≤ (n : ℝ)) ∧
              (∑ i, frozen S (X (a+T)) i ^ 2) + 2 ≤ ∑ i, frozen Snew (X (a+T)) i ^ 2
            refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
            · intro u hu
              simp only [X, if_pos hu.2]
            · intro u hu
              by_cases hua : u ≤ a
              · have heq : u = a := le_antisymm hua hu.1
                subst u
                simp only [X, if_pos le_rfl, sub_self, hflow_zero]
                rfl
              · simp only [X, if_neg hua]
            · simpa only [add_sub_cancel_left] using hin
            · rw [hXT]
              exact hvelocity_closure S _ hcl
            · simpa only [hXT] using hjump
        obtain ⟨S₀,hS₀⟩ := hregion_start z hz
        let q₀ : State := ⟨(0, (fun _ => z), S₀), hzero_partial _, rfl,
          hentry_regular S₀ z hS₀, by intro y hy hy0 u hu; have hu0 : u=0 := le_antisymm hu.2 hu.1; simpa only [hu0] using hy0⟩
        let seq : ℕ → State := fun k => Nat.rec q₀ (fun _ q => Classical.choose (hstep q)) k
        have hseq : ∀ k, R (seq k) (seq (k+1)) := by
          intro k
          exact Classical.choose_spec (hstep (seq k))
        have hmono : Monotone (fun k => (seq k).val.1) :=
          monotone_nat_of_le_succ (fun k => (hseq k).1.le)
        have hcompat : ∀ k l : ℕ, k ≤ l → ∀ u ∈ Set.Icc 0 (seq k).val.1,
            (seq l).val.2.1 u = (seq k).val.2.1 u := by
          intro k l hkl
          induction l, hkl using Nat.le_induction with
          | base => intro u hu; rfl
          | succ l hkl ih =>
            intro u hu
            exact ((hseq l).2.1 ⟨hu.1, hu.2.trans (hmono hkl)⟩).trans (ih u hu)
        let t : ℕ → ℝ := fun k => (seq (k+1)).val.1
        let xs : ℕ → ℝ → Fin n → ℝ := fun k => (seq (k+1)).val.2.1
        let v : ℕ → Fin n → ℝ := fun k => frozen (seq k).val.2.2 (xs k (t k))
        let w : ℕ → Fin n → ℝ := fun k => frozen (seq (k+1)).val.2.2 (xs k (t k))
        have htmono : Monotone t := fun k l hkl => hmono (Nat.add_le_add_right hkl 1)
        have hv : ∀ k i, |v k i| ≤ (n : ℝ) := fun k => (hseq k).2.2.2.2.1
        have hw : ∀ k i, |w k i| ≤ (n : ℝ) := by
          intro k
          exact hvelocity_closure _ _ (hentry_closure _ _ (seq (k+1)).property.2.2.1)
        have hjump : ∀ k, (∑ i, v k i ^ 2)+2 ≤ ∑ i, w k i ^ 2 :=
          fun k => (hseq k).2.2.2.2.2
        have htravel : ∀ k i, |v (k+1) i - w k i| ≤
            2 * (n : ℝ)^2 * (t (k+1)-t k) := by
          intro k i
          have hR := hseq (k+1)
          have hpos : 0 < t (k+1)-t k := sub_pos.mpr hR.1
          have hh := hsegment_velocity (seq (k+1)).val.2.2 ((seq (k+1)).val.2.1 (t k))
            0 (t (k+1)-t k) hpos hR.2.2.2.1 i
          have hend := hR.2.2.1 (t (k+1)) ⟨hR.1.le,le_rfl⟩
          simpa only [v, w, xs, t, hend, hflow_zero, sub_zero] using hh
        have ht := hnoZeno_velocity t v w htmono hv hw hjump htravel
        have hparts : ∀ k, Partial (t k) (xs k) := fun k => (seq (k+1)).property.1
        have hstarts : ∀ k, xs k 0 = z := fun k => (seq (k+1)).property.2.1
        have hcompat' : ∀ k l : ℕ, k ≤ l → ∀ u ∈ Set.Icc 0 (t k), xs l u = xs k u :=
          fun k l hkl => hcompat (k+1) (l+1) (Nat.add_le_add_right hkl 1)
        obtain ⟨X, hX0, hX⟩ := hpartial_glue t xs z ht hparts hstarts hcompat'
        apply hnot
        refine ⟨X,hX0,hX,?_⟩
        intro y hy hy0 u hu
        have hXsol := hpartial_solution X hX
        obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ht) u)
        have huk : u ∈ Set.Icc 0 (t k) := ⟨hu,hk k le_rfl⟩
        exact ((seq (k+1)).property.2.2.2 y hy hy0 u huk).trans
          ((seq (k+1)).property.2.2.2 X hXsol hX0 u huk).symm
