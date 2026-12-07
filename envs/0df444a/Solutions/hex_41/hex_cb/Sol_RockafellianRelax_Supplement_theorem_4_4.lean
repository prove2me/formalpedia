-- Prove2me | solution 1 for RockafellianRelax.Supplement.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:26:34.19204+00:00
-- url     : https://prove2.me/submissions/2fb3bea8-5406-44ac-8a42-c8dc488afe6f

import Mathlib
import Definitions.hex_6c.hex_f2.Def_AubinLipschitz_effDom
import Definitions.hex_1d.hex_84.Def_PerspEpi_SeqEpiConv
import Definitions.hex_a0.hex_3b.Def_RockafellianRelax_IsExact
import Definitions.hex_59.hex_dc.Def_RockafellianRelax_IsStrictlyExact
import Definitions.hex_dd.hex_b5.Def_RockafellianRelax_IsStrictlyLimitExact
import Definitions.hex_3e.hex_c8.Def_RockafellianRelax_Supplement_IsProper
import Definitions.hex_c0.hex_14.Def_RockafellianRelax_Supplement_euclidNorm
import Definitions.hex_a7.hex_a0.Def_RockafellianRelax_Supplement_expObjective
import Definitions.hex_80.hex_24.Def_RockafellianRelax_Supplement_trivialRockafellian
import Definitions.hex_83.hex_56.Def_RockafellianRelax_Supplement_IsDivergenceFn
import Definitions.hex_67.hex_2d.Def_RockafellianRelax_Supplement_phiApprox
open Filter Topology

open RockafellianRelax
open RockafellianRelax.Supplement

/-- **Theorem 4.4 (exactness in expectation minimization; Φ-divergence), corrected at `φ ≡ ∞`.**
Royset, Chen & Eckstrand, arXiv:2204.04762v4, Theorem 4.4, p.15: "In the setting of Subsection 4.1 with p, pν ∈ ∆ and proper lsc
f_i : ℝⁿ → R̄, i = 0, 1, …, s, consider f from (4.2) and fν from (4.7). The functions {fν, ν ∈ ℕ}
are strictly limit-exact Rockafellians with f as their limit provided that θν → ∞ and
θν‖pν − p‖₂ → 0."

Conjuncts: (1) `fν` epi-converge to `f`; (2) `f` is exact, supported by every `ȳ`; (3) if
`dom φ ≠ ∅`, then `f` is strictly exact and the `fν` are strictly limit-exact, supported by every
`ȳ`. The premise in (3) is the correction: for `φ ≡ ∞`, which proper lsc data allow, `𝒱 ≡ ∞` and
the strict inequality of Definition 3.1 fails.

**Formalization Note.** (4.2) is `trivialRockafellian φ` with `φ = expObjective f0 fi p`. The limit
`f` is named in every conjunct, since `IsStrictlyLimitExact` by itself hides it. The rate is not
squared. "Any `ȳ`" is the support that Proposition 4.1 (p.10) gives for (4.2). -/
theorem solution {n s : ℕ} (f0 : (Fin n → ℝ) → EReal) (fi : Fin s → (Fin n → ℝ) → EReal)
    (p : Fin s → ℝ) (hp : p ∈ stdSimplex ℝ (Fin s))
    (hf0 : IsProper f0) (hf0lsc : LowerSemicontinuous f0)
    (hfi : ∀ i, IsProper (fi i)) (hfilsc : ∀ i, LowerSemicontinuous (fi i))
    (Φ : ℝ → EReal) (hΦ : IsDivergenceFn Φ)
    (pseq : ℕ → Fin s → ℝ) (hpseq : ∀ ν, pseq ν ∈ stdSimplex ℝ (Fin s))
    (θ : ℕ → ℝ) (hθ0 : ∀ ν, 0 ≤ θ ν) (hθ : Tendsto θ atTop atTop)
    (hrate : Tendsto (fun ν => θ ν * euclidNorm (pseq ν - p)) atTop (𝓝 0)) :
    let φ : (Fin n → ℝ) → EReal := expObjective f0 fi p
    let f : (Fin s → ℝ) × (Fin n → ℝ) → EReal := trivialRockafellian φ
    let F : ℕ → (Fin s → ℝ) × (Fin n → ℝ) → EReal := fun ν => phiApprox f0 fi Φ (pseq ν) (θ ν)
    PerspEpi.SeqEpiConv F f ∧
      (∀ ybar : Fin s → ℝ, IsExact f φ ybar) ∧
      ((AubinLipschitz.effDom φ).Nonempty →
        ∀ ybar : Fin s → ℝ, IsStrictlyExact f φ ybar ∧ IsStrictlyLimitExact F φ ybar) := by
          classical
          intro φ f F
          have hΦ1 : Φ 1 = 0 := hΦ.2.2.1
          have hΦnn : ∀ a, 0 ≤ Φ a := by
            intro a
            by_cases h : a = 1
            · rw [h, hΦ1]
            · exact (hΦ.2.2.2 a h).le
          have hΦfin : ∀ a : ℝ, 0 ≤ a → Φ a = (((Φ a).toReal : ℝ) : EReal) := fun a ha =>
            (EReal.coe_toReal (hΦ.2.1 a ha).1 (hΦ.2.1 a ha).2).symm
          have hΦr_nn : ∀ a : ℝ, 0 ≤ (Φ a).toReal := fun a => EReal.toReal_nonneg (hΦnn a)
          have hΦr_pos : ∀ a : ℝ, 0 ≤ a → a ≠ 1 → 0 < (Φ a).toReal := by
            intro a ha h1
            have := hΦ.2.2.2 a h1
            rw [hΦfin a ha] at this
            exact_mod_cast this
          have hΦr1 : (Φ 1).toReal = 0 := by rw [hΦ1]; rfl
          have hcvx : ∀ a b t : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → t ≤ 1 →
              (Φ (t*a + (1-t)*b)).toReal ≤ t * (Φ a).toReal + (1-t) * (Φ b).toReal := by
            intro a b t ha hb ht ht1
            have hA : ((a, (Φ a).toReal) : ℝ × ℝ) ∈ {q : ℝ × ℝ | Φ q.1 ≤ (q.2 : EReal)} := by
              show Φ a ≤ _; rw [← hΦfin a ha]
            have hB : ((b, (Φ b).toReal) : ℝ × ℝ) ∈ {q : ℝ × ℝ | Φ q.1 ≤ (q.2 : EReal)} := by
              show Φ b ≤ _; rw [← hΦfin b hb]
            have hC := hΦ.1 hA hB ht (by linarith : (0:ℝ) ≤ 1 - t) (by ring)
            simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at hC
            have hnn : 0 ≤ t*a + (1-t)*b := add_nonneg (mul_nonneg ht ha) (mul_nonneg (by linarith) hb)
            rw [hΦfin _ hnn] at hC
            exact_mod_cast hC
          have hlow : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ K : ℝ, 0 < K ∧
              ∀ a : ℝ, 0 ≤ a → 2 * K * (|a - 1| - ε) ≤ (Φ a).toReal := by
            intro ε hε hε2
            set c := min (Φ (1-ε)).toReal (Φ (1+ε)).toReal with hc
            have hc0 : 0 < c := lt_min (hΦr_pos _ (by linarith) (by linarith))
              (hΦr_pos _ (by linarith) (by linarith))
            refine ⟨c / (2*ε), by positivity, ?_⟩
            intro a ha
            have hK : 2 * (c / (2*ε)) = c / ε := by field_simp
            rw [hK]
            have hce : 0 < c * ε := mul_pos hc0 hε
            rcases le_or_gt (|a-1|) ε with h | h
            · have : |a-1| - ε ≤ 0 := by linarith
              have : c / ε * (|a - 1| - ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
              linarith [hΦr_nn a]
            · rcases le_or_gt a 1 with h1 | h1
              · rw [abs_of_nonpos (by linarith)] at h ⊢
                have h1a : 0 < 1 - a := by linarith
                have key := hcvx a 1 (ε/(1-a)) ha zero_le_one (by positivity)
                  (by rw [div_le_one h1a]; linarith)
                have he : ε/(1-a)*a + (1 - ε/(1-a))*1 = 1 - ε := by field_simp; ring
                rw [he, hΦr1] at key
                have hcl : c ≤ (Φ (1-ε)).toReal := min_le_left _ _
                have h2 : c * (1-a) ≤ ε * (Φ a).toReal := by
                  have h3 := le_trans hcl key
                  rw [mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ h1a] at h3
                  linarith
                rw [div_mul_eq_mul_div, div_le_iff₀ hε]
                nlinarith [hΦr_nn a]
              · rw [abs_of_pos (by linarith)] at h ⊢
                have h1a : 0 < a - 1 := by linarith
                have key := hcvx a 1 (ε/(a-1)) ha zero_le_one (by positivity)
                  (by rw [div_le_one h1a]; linarith)
                have he : ε/(a-1)*a + (1 - ε/(a-1))*1 = 1 + ε := by field_simp; ring
                rw [he, hΦr1] at key
                have hcl : c ≤ (Φ (1+ε)).toReal := min_le_right _ _
                have h2 : c * (a-1) ≤ ε * (Φ a).toReal := by
                  have h3 := le_trans hcl key
                  rw [mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ h1a] at h3
                  linarith
                rw [div_mul_eq_mul_div, div_le_iff₀ hε]
                nlinarith [hΦr_nn a]
          have hup : ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
              (Φ a).toReal ≤ max (Φ 0).toReal (Φ 2).toReal * |a - 1| := by
            intro a ha ha2
            rcases le_or_gt a 1 with h1 | h1
            · have key := hcvx 0 1 (1-a) le_rfl zero_le_one (by linarith) (by linarith)
              have he : (1-a)*0 + (1-(1-a))*1 = a := by ring
              rw [he, hΦr1] at key
              rw [abs_of_nonpos (by linarith)]
              have := le_max_left (Φ 0).toReal (Φ 2).toReal
              nlinarith
            · have key := hcvx 2 1 (a-1) (by norm_num) zero_le_one (by linarith) (by linarith)
              have he : (a-1)*2 + (1-(a-1))*1 = a := by ring
              rw [he, hΦr1] at key
              rw [abs_of_pos (by linarith)]
              have := le_max_right (Φ 0).toReal (Φ 2).toReal
              nlinarith
          have hmono : ∀ (c : ℝ) (a b : EReal), 0 ≤ c → a ≤ b → (c : EReal) * a ≤ (c : EReal) * b :=
            fun c a b hc hab => mul_le_mul_of_nonneg_left hab (by exact_mod_cast hc)
          have hcoesum : ∀ g : Fin s → ℝ, (((∑ i, g i : ℝ)) : EReal) = ∑ i, ((g i : ℝ) : EReal) := by
            intro g
            have : ∀ S : Finset (Fin s), (((∑ i ∈ S, g i : ℝ)) : EReal) = ∑ i ∈ S, ((g i : ℝ) : EReal) := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
            exact this _
          have hlimsup_nn : 0 ≤ Filter.limsup (fun α : ℝ => ((α⁻¹ : ℝ) : EReal) * Φ α) atTop := by
            apply le_limsup_of_frequently_le'
            apply Eventually.frequently
            filter_upwards [eventually_gt_atTop 0] with α hα
            exact EReal.mul_nonneg (by exact_mod_cast (inv_pos.2 hα).le) (hΦnn α)
          have hdiv_nn : ∀ q qbar : Fin s → ℝ, (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ qbar i) →
              0 ≤ phiDivergence Φ q qbar := by
            intro q qbar hq hqb
            unfold phiDivergence
            apply Finset.sum_nonneg
            intro i _
            split_ifs with h1 h2
            · exact EReal.mul_nonneg (by exact_mod_cast (hqb i)) (hΦnn _)
            · exact le_rfl
            · exact EReal.mul_nonneg (by exact_mod_cast (hq i)) hlimsup_nn
          have hdiv_low : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ K : ℝ, 0 < K ∧ ∀ q qbar : Fin s → ℝ,
              (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ qbar i) →
              (((K * ∑ i, (|q i - qbar i| - 2 * ε * qbar i) : ℝ)) : EReal) ≤ phiDivergence Φ q qbar := by
            intro ε hε hε2
            obtain ⟨K, hK0, hK⟩ := hlow ε hε hε2
            refine ⟨K, hK0, ?_⟩
            intro q qbar hq hqb
            have hL : (K : EReal) ≤ Filter.limsup (fun α : ℝ => ((α⁻¹ : ℝ) : EReal) * Φ α) atTop := by
              apply le_limsup_of_frequently_le'
              apply Eventually.frequently
              filter_upwards [eventually_ge_atTop 4] with α hα
              rw [hΦfin α (by linarith), ← EReal.coe_mul, EReal.coe_le_coe_iff,
                le_inv_mul_iff₀ (by linarith)]
              have := hK α (by linarith)
              rw [abs_of_pos (by linarith)] at this
              nlinarith
            unfold phiDivergence
            rw [Finset.mul_sum, hcoesum]
            apply Finset.sum_le_sum
            intro i _
            split_ifs with h1 h2
            · have hr : 0 ≤ q i / qbar i := div_nonneg (hq i) h1.le
              rw [hΦfin _ hr, ← EReal.coe_mul, EReal.coe_le_coe_iff]
              have e : |q i - qbar i| = qbar i * |q i / qbar i - 1| := by
                rw [← abs_of_pos h1, ← abs_mul, abs_of_pos h1, mul_sub, mul_div_cancel₀ _ h1.ne', mul_one]
              have := hK _ hr
              rw [e]
              have hd : 0 ≤ |q i / qbar i - 1| := abs_nonneg _
              nlinarith [mul_nonneg h1.le hd]
            · have h0 : qbar i = 0 := le_antisymm (not_lt.1 h1) (hqb i)
              rw [h0, h2]; norm_num
            · have h0 : qbar i = 0 := le_antisymm (not_lt.1 h1) (hqb i)
              simp only [h0, sub_zero, mul_zero]
              rw [abs_of_nonneg (hq i), EReal.coe_mul, mul_comm]
              exact hmono _ _ _ (hq i) hL
          have hdiv_up : ∀ q qbar : Fin s → ℝ, (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ qbar i) →
              (∀ i, q i ≤ 2 * qbar i) → phiDivergence Φ q qbar ≤
                (((max (Φ 0).toReal (Φ 2).toReal * ∑ i, |q i - qbar i| : ℝ)) : EReal) := by
            intro q qbar hq hqb h2q
            unfold phiDivergence
            rw [Finset.mul_sum, hcoesum]
            apply Finset.sum_le_sum
            intro i _
            split_ifs with h1 h2
            · have hr : 0 ≤ q i / qbar i := div_nonneg (hq i) h1.le
              rw [hΦfin _ hr, ← EReal.coe_mul, EReal.coe_le_coe_iff]
              have e : |q i - qbar i| = qbar i * |q i / qbar i - 1| := by
                rw [← abs_of_pos h1, ← abs_mul, abs_of_pos h1, mul_sub, mul_div_cancel₀ _ h1.ne', mul_one]
              have := hup _ hr (by rw [div_le_iff₀ h1]; linarith [h2q i])
              rw [e]
              nlinarith
            · exact EReal.coe_nonneg.2 (mul_nonneg (le_max_of_le_left (hΦr_nn 0)) (abs_nonneg _))
            · exfalso
              have h0 : qbar i = 0 := le_antisymm (not_lt.1 h1) (hqb i)
              have := h2q i
              rw [h0] at this
              exact h2 (le_antisymm (by linarith) (hq i))
          have hnorm_le : ∀ (v : Fin s → ℝ) (i : Fin s), |v i| ≤ euclidNorm v := by
            intro v i
            have := PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin s)) i
            simpa [euclidNorm] using this
          have hnorm_nn : ∀ v : Fin s → ℝ, 0 ≤ euclidNorm v := fun v => norm_nonneg _
          have hnormT : Tendsto (fun k => euclidNorm (pseq k - p)) atTop (𝓝 0) := by
            apply squeeze_zero' (Eventually.of_forall fun k => hnorm_nn _) _ hrate
            filter_upwards [hθ.eventually_ge_atTop 1] with k hk
            have := hnorm_nn (pseq k - p)
            nlinarith
          have hpk : Tendsto pseq atTop (𝓝 p) := by
            rw [tendsto_pi_nhds]
            intro i
            rw [tendsto_iff_norm_sub_tendsto_zero]
            apply squeeze_zero (fun k => norm_nonneg _) _ hnormT
            intro k
            have := hnorm_le (pseq k - p) i
            simpa [Real.norm_eq_abs] using this
          have sumL : ∀ g : Fin s → ℕ → EReal,
              ∑ i, liminf (g i) atTop ≤ liminf (fun k => ∑ i, g i k) atTop := by
            intro g
            have : ∀ S : Finset (Fin s), ∑ i ∈ S, liminf (g i) atTop ≤
                liminf (fun k => ∑ i ∈ S, g i k) atTop := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih =>
                rw [Finset.sum_insert ha]
                simp only [Finset.sum_insert ha]
                exact le_trans (add_le_add le_rfl ih)
                  (EReal.le_liminf_add (u := g a) (v := fun k => ∑ i ∈ S, g i k))
            exact this _
          have termL : ∀ (cs : ℕ → ℝ) (c : ℝ) (gs : ℕ → EReal) (g : EReal), (∀ k, 0 ≤ cs k) →
              Tendsto cs atTop (𝓝 c) → g ≠ ⊥ → (∀ y < g, ∀ᶠ k in atTop, y < gs k) →
              (c : EReal) * g ≤ liminf (fun k => (cs k : EReal) * gs k) atTop := by
            intro cs c gs g hcs hc hg hgs
            have hc0 : 0 ≤ c := ge_of_tendsto' hc hcs
            rcases hc0.lt_or_eq with hcp | hc0
            · have hmin : Tendsto (fun k => min (gs k) g) atTop (𝓝 g) := by
                rw [tendsto_order]
                constructor
                · intro a ha
                  filter_upwards [hgs a ha] with k hk
                  exact lt_min hk ha
                · intro a ha
                  exact Eventually.of_forall fun k => lt_of_le_of_lt (min_le_right _ _) ha
              have hprod : Tendsto (fun k => ((cs k : EReal), min (gs k) g)) atTop
                  (𝓝 ((c : EReal), g)) :=
                ((continuous_coe_real_ereal.tendsto c).comp hc).prodMk_nhds hmin
              have hcont := EReal.continuousAt_mul (p := ((c : EReal), g))
                (Or.inl (show (c:EReal) ≠ 0 by exact_mod_cast hcp.ne'))
                (Or.inl (show (c:EReal) ≠ 0 by exact_mod_cast hcp.ne'))
                (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))
              have hT := hcont.tendsto.comp hprod
              rw [← hT.liminf_eq]
              apply liminf_le_liminf (Eventually.of_forall fun k => ?_)
              exact hmono _ _ _ (hcs k) (min_le_left _ _)
            · subst hc0
              rw [EReal.coe_zero, zero_mul]
              obtain ⟨M, -, hM⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 hg)
              have hT : Tendsto (fun k => (((cs k * M : ℝ)) : EReal)) atTop (𝓝 0) := by
                have h1 : Tendsto (fun k => cs k * M) atTop (𝓝 0) := by simpa using hc.mul_const M
                have := (continuous_coe_real_ereal.tendsto 0).comp h1
                exact this
              rw [← hT.liminf_eq]
              refine liminf_le_liminf ?_
              filter_upwards [hgs _ hM] with k hk
              rw [EReal.coe_mul]
              exact hmono _ _ _ (hcs k) hk.le
          have L1 : ∀ (p' : Fin s → ℝ), (∀ i, 0 ≤ p' i) → ∀ (x : Fin n → ℝ) (qs : ℕ → Fin s → ℝ)
              (xs : ℕ → Fin n → ℝ), Tendsto qs atTop (𝓝 p') → Tendsto xs atTop (𝓝 x) →
              expObjective f0 fi p' x ≤
                liminf (fun k => expObjective f0 fi (fun i => max (qs k i) 0) (xs k)) atTop := by
            intro p' hp' x qs xs hqs hxs
            unfold expObjective
            refine le_trans (add_le_add ?_ ?_) (EReal.le_liminf_add (u := fun k => f0 (xs k))
              (v := fun k => ∑ i, ((max (qs k i) 0 : ℝ) : EReal) * fi i (xs k)))
            · apply le_of_forall_lt_imp_le_of_dense
              intro y hy
              refine le_liminf_of_le (by isBoundedDefault) ?_
              exact (hxs.eventually (hf0lsc x y hy)).mono fun k hk => hk.le
            · refine le_trans (Finset.sum_le_sum fun i _ => ?_)
                (sumL (fun i k => ((max (qs k i) 0 : ℝ) : EReal) * fi i (xs k)))
              apply termL (fun k => max (qs k i) 0) (p' i) (fun k => fi i (xs k)) (fi i x)
                (fun k => le_max_right _ _)
              · have : Tendsto (fun k => max (qs k i) 0) atTop (𝓝 (max (p' i) 0)) :=
                  ((tendsto_pi_nhds.1 hqs i).max tendsto_const_nhds)
                rwa [max_eq_left (hp' i)] at this
              · exact (hfi i).2 x
              · intro y hy; exact hxs.eventually (hfilsc i x y hy)
          have hmul_nb : ∀ (c : ℝ) (g : EReal), 0 ≤ c → g ≠ ⊥ → (c : EReal) * g ≠ ⊥ := by
            intro c g hc hg h
            have hc' : ¬ ((c : EReal) < 0) := by
              rw [not_lt]; exact_mod_cast hc
            rcases (EReal.mul_eq_bot _ _).1 h with h | h | h | h <;>
              first
              | exact EReal.coe_ne_bot _ h.1
              | exact EReal.coe_ne_top _ h.1
              | exact hg h.2
              | exact hc' h.1
          have hexp_ne_bot : ∀ q : Fin s → ℝ, (∀ i, 0 ≤ q i) → ∀ x, expObjective f0 fi q x ≠ ⊥ := by
            intro q hq x
            unfold expObjective
            rw [EReal.add_ne_bot_iff]
            refine ⟨hf0.2 x, ?_⟩
            refine Finset.sum_induction _ (fun a => a ≠ ⊥) (fun a b ha hb => EReal.add_ne_bot_iff.2 ⟨ha, hb⟩)
              (EReal.zero_ne_bot) (fun i _ => hmul_nb _ _ (hq i) ((hfi i).2 x))
          have hSEC : PerspEpi.SeqEpiConv F f := by
            intro z
            obtain ⟨u, x⟩ := z
            constructor
            · intro zs hzs
              have hus : Tendsto (fun k => (zs k).1) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hzs
              have hxs : Tendsto (fun k => (zs k).2) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hzs
              have hqs : Tendsto (fun k => pseq k + (zs k).1) atTop (𝓝 (p + u)) := hpk.add hus
              have hFE : ∀ k, pseq k + (zs k).1 ∈ stdSimplex ℝ (Fin s) →
                  F k (zs k) = expObjective f0 fi (fun i => max ((pseq k + (zs k).1) i) 0) (zs k).2 +
                    (θ k : EReal) * phiDivergence Φ (pseq k + (zs k).1) (pseq k) := by
                intro k hk
                have : (fun i => max ((pseq k + (zs k).1) i) 0) = pseq k + (zs k).1 :=
                  funext fun i => max_eq_left (hk.1 i)
                rw [this]
                show phiApprox f0 fi Φ (pseq k) (θ k) (zs k) = _
                unfold phiApprox
                rw [if_pos hk]
              by_cases hu : u = 0
              · subst hu
                have hfx : f (0, x) = φ x := by simp [f, trivialRockafellian]
                rw [hfx]
                have h1 := L1 p hp.1 x _ _ (by simpa using hqs) hxs
                refine le_trans h1 (liminf_le_liminf (Eventually.of_forall fun k => ?_))
                by_cases hk : pseq k + (zs k).1 ∈ stdSimplex ℝ (Fin s)
                · rw [hFE k hk]
                  exact le_add_of_nonneg_right (EReal.mul_nonneg (by exact_mod_cast hθ0 k)
                    (hdiv_nn _ _ hk.1 (hpseq k).1))
                · show _ ≤ phiApprox f0 fi Φ (pseq k) (θ k) (zs k)
                  unfold phiApprox; rw [if_neg hk]; exact le_top
              · have hfx : f (u, x) = ⊤ := by simp [f, trivialRockafellian, hu]
                rw [hfx]
                by_cases hpu : p + u ∈ stdSimplex ℝ (Fin s)
                · set E : ℕ → EReal := fun k => expObjective f0 fi
                    (fun i => max ((pseq k + (zs k).1) i) 0) (zs k).2 with hE
                  set G : ℕ → EReal := fun k => if pseq k + (zs k).1 ∈ stdSimplex ℝ (Fin s) then
                    (θ k : EReal) * phiDivergence Φ (pseq k + (zs k).1) (pseq k) else ⊤ with hG
                  have hFEG : ∀ k, G k + E k ≤ F k (zs k) := by
                    intro k
                    by_cases hk : pseq k + (zs k).1 ∈ stdSimplex ℝ (Fin s)
                    · rw [hFE k hk, add_comm]; simp only [hE, hG, if_pos hk]; exact le_rfl
                    · show _ ≤ phiApprox f0 fi Φ (pseq k) (θ k) (zs k)
                      unfold phiApprox; rw [if_neg hk]; exact le_top
                  have hEl : expObjective f0 fi (p + u) x ≤ liminf E atTop := L1 (p+u) hpu.1 x _ _ hqs hxs
                  have hEnb : liminf E atTop ≠ ⊥ := ne_bot_of_le_ne_bot (hexp_ne_bot _ hpu.1 x) hEl
                  have hGt : Tendsto G atTop (𝓝 ⊤) := by
                    have hS : 0 < ∑ i, |u i| := by
                      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
                        by_contra hcon; push Not at hcon; exact hu (funext hcon)
                      exact lt_of_lt_of_le (abs_pos.2 hi) (Finset.single_le_sum (f := fun i => |u i|)
                        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
                    set S := ∑ i, |u i| with hSdef
                    set ε := min (1/2 : ℝ) (S/8) with hεdef
                    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
                    have hε2 : ε ≤ 1/2 := min_le_left _ _
                    have hε3 : ε ≤ S/8 := min_le_right _ _
                    obtain ⟨K, hK0, hK⟩ := hdiv_low ε hε0 hε2
                    have hsumT : Tendsto (fun k => ∑ i, |(zs k).1 i|) atTop (𝓝 S) :=
                      tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 hus i).abs
                    rw [EReal.tendsto_nhds_top_iff_real]
                    intro M
                    filter_upwards [hsumT.eventually (lt_mem_nhds (half_lt_self hS)),
                      (Tendsto.atTop_mul_const (by positivity : 0 < K * (S/4)) hθ).eventually
                        (eventually_gt_atTop M)] with k hk1 hk2
                    simp only [hG]
                    split_ifs with hk
                    · have hD := hK _ _ hk.1 (hpseq k).1
                      have e1 : ∑ i, (|(pseq k + (zs k).1) i - pseq k i| - 2 * ε * pseq k i) =
                          ∑ i, |(zs k).1 i| - 2 * ε := by
                        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (hpseq k).2]
                        simp
                      rw [e1] at hD
                      have h2 : K * (S/4) ≤ K * (∑ i, |(zs k).1 i| - 2 * ε) :=
                        mul_le_mul_of_nonneg_left (by linarith) hK0.le
                      have h3 : ((K * (S/4) : ℝ) : EReal) ≤
                          phiDivergence Φ (pseq k + (zs k).1) (pseq k) :=
                        le_trans (by exact_mod_cast h2) hD
                      have h4 := hmono _ _ _ (hθ0 k) h3
                      rw [← EReal.coe_mul] at h4
                      exact lt_of_lt_of_le (by exact_mod_cast hk2) h4
                    · exact EReal.coe_lt_top M
                  have hlim := EReal.liminf_add_top_of_ne_bot (hGt.liminf_eq) hEnb
                  rw [← hlim]
                  exact liminf_le_liminf (Eventually.of_forall hFEG)
                · have hev : ∀ᶠ k in atTop, pseq k + (zs k).1 ∉ stdSimplex ℝ (Fin s) :=
                    hqs.eventually ((isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin s)).isOpen_compl.mem_nhds hpu)
                  refine le_liminf_of_le (by isBoundedDefault) ?_
                  filter_upwards [hev] with k hk
                  show _ ≤ phiApprox f0 fi Φ (pseq k) (θ k) (zs k)
                  unfold phiApprox; rw [if_neg hk]
            · by_cases hu : u = 0
              · subst hu
                refine ⟨fun k => (p - pseq k, x), ?_, ?_⟩
                · have h1 : Tendsto (fun k => p - pseq k) atTop (𝓝 0) := by
                    simpa using (tendsto_const_nhds (x := p)).sub hpk
                  exact h1.prodMk_nhds tendsto_const_nhds
                · have hfx : f (0, x) = φ x := by simp [f, trivialRockafellian]
                  rw [hfx]
                  have hFk : ∀ k, F k (p - pseq k, x) =
                      φ x + (θ k : EReal) * phiDivergence Φ p (pseq k) := by
                    intro k
                    show phiApprox f0 fi Φ (pseq k) (θ k) (p - pseq k, x) = _
                    unfold phiApprox
                    have e : pseq k + (p - pseq k) = p := by ext i; simp
                    have hmem : pseq k + (p - pseq k) ∈ stdSimplex ℝ (Fin s) := by rw [e]; exact hp
                    rw [if_pos hmem]
                    simp only [e]
                    rfl
                  simp only [hFk]
                  by_cases htop : φ x = ⊤
                  · rw [htop]; exact le_top
                  have hbot : φ x ≠ ⊥ := hexp_ne_bot p hp.1 x
                  set r := (φ x).toReal with hrdef
                  have hr : φ x = (r : EReal) := (EReal.coe_toReal htop hbot).symm
                  rw [hr]
                  apply le_of_forall_gt_imp_ge_of_dense
                  intro b hb
                  by_cases hbt : b = ⊤
                  · rw [hbt]; exact le_top
                  have hbb : b ≠ ⊥ := ne_bot_of_gt hb
                  obtain ⟨b, rfl⟩ : ∃ b' : ℝ, b = b' := ⟨b.toReal, (EReal.coe_toReal hbt hbb).symm⟩
                  have hb' : r < b := by exact_mod_cast hb
                  refine limsup_le_of_le (by isBoundedDefault) ?_
                  set C := max (Φ 0).toReal (Φ 2).toReal with hC
                  have hC0 : 0 ≤ C := le_max_of_le_left (hΦr_nn 0)
                  have hev2 : ∀ᶠ k in atTop, ∀ i, p i ≤ 2 * pseq k i := by
                    rw [eventually_all]
                    intro i
                    rcases (hp.1 i).lt_or_eq with hpi | hpi
                    · filter_upwards [(tendsto_pi_nhds.1 hpk i).eventually
                        (lt_mem_nhds (half_lt_self hpi))] with k hk
                      linarith
                    · exact Eventually.of_forall fun k => by rw [← hpi]; linarith [(hpseq k).1 i]
                  have hδ : 0 < (b - r) / (C * s + 1) := div_pos (by linarith) (by positivity)
                  filter_upwards [hev2, (hrate.eventually (gt_mem_nhds hδ))] with k hk2 hk3
                  have hD := hdiv_up p (pseq k) hp.1 (hpseq k).1 hk2
                  have hsum : ∑ i, |p i - pseq k i| ≤ s * euclidNorm (pseq k - p) := by
                    calc ∑ i, |p i - pseq k i| ≤ ∑ i : Fin s, euclidNorm (pseq k - p) :=
                          Finset.sum_le_sum fun i _ => by
                            rw [abs_sub_comm]; exact hnorm_le (pseq k - p) i
                      _ = s * euclidNorm (pseq k - p) := by simp
                  have h3 := hmono _ _ _ (hθ0 k) hD
                  rw [← EReal.coe_mul] at h3
                  calc (r : EReal) + (θ k : EReal) * phiDivergence Φ p (pseq k)
                      ≤ (r : EReal) + ((θ k * (C * ∑ i, |p i - pseq k i|) : ℝ) : EReal) :=
                        add_le_add le_rfl h3
                    _ = ((r + θ k * (C * ∑ i, |p i - pseq k i|) : ℝ) : EReal) := by rw [EReal.coe_add]
                    _ ≤ (b : EReal) := by
                      rw [EReal.coe_le_coe_iff]
                      have h4 : θ k * (C * ∑ i, |p i - pseq k i|) ≤
                          C * s * (θ k * euclidNorm (pseq k - p)) := by
                        have := mul_le_mul_of_nonneg_left hsum (mul_nonneg (hθ0 k) hC0)
                        nlinarith
                      have h5 : C * s * (θ k * euclidNorm (pseq k - p)) ≤
                          C * s * ((b - r) / (C * s + 1)) :=
                        mul_le_mul_of_nonneg_left hk3.le (by positivity)
                      have h6 : (C * s + 1) * ((b - r) / (C * s + 1)) = b - r := by field_simp
                      nlinarith
              · refine ⟨fun _ => (u, x), tendsto_const_nhds, ?_⟩
                have hfx : f (u, x) = ⊤ := by simp [f, trivialRockafellian, hu]
                rw [hfx]; exact le_top
          have hmin0 : ∀ u : Fin s → ℝ, u ≠ 0 → RockafellianRelax.minValue f u = ⊤ := by
            intro u hu
            unfold RockafellianRelax.minValue
            simp [f, trivialRockafellian, hu]
          have hRock : RockafellianRelax.IsRockafellian f φ := by
            intro x; simp [f, trivialRockafellian]
          refine ⟨hSEC, fun ybar => ⟨hRock, fun u => ?_⟩, fun hdom ybar => ?_⟩
          · by_cases hu : u = 0
            · subst hu; simp
            · rw [hmin0 u hu]; exact le_top
          · have hSE : RockafellianRelax.IsStrictlyExact f φ ybar := by
              refine ⟨hRock, fun u hu => ?_⟩
              rw [hmin0 u hu]
              obtain ⟨x0, hx0⟩ := hdom
              have h1 : RockafellianRelax.minValue f 0 ≠ ⊤ := by
                unfold RockafellianRelax.minValue
                refine ne_top_of_le_ne_top hx0 ?_
                exact (iInf_le _ x0).trans (by simp [f, trivialRockafellian])
              exact EReal.add_lt_top h1 (EReal.coe_ne_top _)
            exact ⟨hSE, f, hSE, hSEC⟩
