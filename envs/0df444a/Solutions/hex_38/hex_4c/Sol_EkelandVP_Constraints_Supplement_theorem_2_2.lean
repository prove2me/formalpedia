-- Prove2me | solution 1 for EkelandVP.Constraints.Supplement.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:38.145398+00:00
-- url     : https://prove2.me/submissions/019aae4e-a52e-4845-a8ab-6126b9fa2848

import Mathlib
import Definitions.hex_db.hex_5f.Def_EkelandVP_General_IsGateauxDiff
set_option autoImplicit false

open EkelandVP

/-- All three conclusions of Theorem 2.2, including the strict radius at equality
in the starting objective gap. No continuity of the derivative is assumed. -/
theorem solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (F : V → EReal) (F' : V → V →L[ℝ] ℝ)
    (hlsc : LowerSemicontinuous F)
    (hgateaux : EkelandVP.General.IsGateauxDiff F F')
    (hbelow : ⊥ < iInf F) (hproper : iInf F < ⊤)
    (ε : ℝ) (hε : 0 < ε) (u : V)
    (hu : F u ≤ iInf F + (ε : EReal)) (lam : ℝ) (hlam : 0 < lam) :
    ∃ v : V, F v ≠ ⊤ ∧ F v ≤ F u ∧ ‖v - u‖ < lam ∧ ‖F' v‖ ≤ ε / lam := by
      classical
      have hMe : (((iInf F).toReal : ℝ) : EReal) = iInf F := EReal.coe_toReal hproper.ne hbelow.ne'
      have hFbot : ∀ w, F w ≠ ⊥ := fun w => ne_bot_of_le_ne_bot hbelow.ne' (iInf_le F w)
      have hFcoe : ∀ w, F w ≠ ⊤ → (((F w).toReal : ℝ) : EReal) = F w :=
        fun w hw => EReal.coe_toReal hw (hFbot w)
      have hFM : ∀ w, F w ≠ ⊤ → (iInf F).toReal ≤ (F w).toReal := fun w hw =>
        EReal.toReal_le_toReal (iInf_le F w) hbelow.ne' hw
      -- Ekeland's variational principle
      have ekeland : ∀ κ : ℝ, 0 < κ → ∀ x0 : V, F x0 ≠ ⊤ → ∃ v : V, F v ≠ ⊤ ∧
          (F v).toReal + κ * ‖v - x0‖ ≤ (F x0).toReal ∧
          ∀ w, w ≠ v → F w ≠ ⊤ → (F v).toReal < (F w).toReal + κ * ‖w - v‖ := by
        intro κ hκ x0 hx0
        let S : V → Set V := fun x => {w | F w ≠ ⊤ ∧ (F w).toReal + κ * ‖w - x‖ ≤ (F x).toReal}
        have hSself : ∀ x, F x ≠ ⊤ → x ∈ S x := fun x hx => ⟨hx, by simp⟩
        have hStrans : ∀ x y, y ∈ S x → S y ⊆ S x := by
          intro x y hy w hw
          refine ⟨hw.1, ?_⟩
          have h1 := hw.2
          have h2 := hy.2
          have : ‖w - x‖ ≤ ‖w - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub w y x
          nlinarith
        have hSclosed : ∀ x, IsClosed (S x) := by
          intro x
          have hepi := hlsc.isClosed_epigraph
          have hcont : Continuous (fun w : V => (w, ((((F x).toReal - κ * ‖w - x‖ : ℝ)) : EReal))) := by
            refine continuous_id.prodMk ?_
            exact continuous_coe_real_ereal.comp (by fun_prop)
          convert hepi.preimage hcont using 1
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
          constructor
          · rintro ⟨hw, hle⟩
            rw [← hFcoe w hw]
            exact EReal.coe_le_coe_iff.2 (by linarith)
          · intro hle
            have hw : F w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
            refine ⟨hw, ?_⟩
            rw [← hFcoe w hw] at hle
            have := EReal.coe_le_coe_iff.1 hle
            linarith
        have hnext : ∀ (n : ℕ) (x : V), ∃ y : V, F x ≠ ⊤ →
            (y ∈ S x ∧ ∀ w ∈ S x, (F y).toReal ≤ (F w).toReal + 1 / ((n:ℝ) + 1)) := by
          intro n x
          by_cases hx : F x ≠ ⊤
          · have hne : ((fun w => (F w).toReal) '' S x).Nonempty := ⟨(F x).toReal, x, hSself x hx, rfl⟩
            have hbdd : BddBelow ((fun w => (F w).toReal) '' S x) :=
              ⟨(iInf F).toReal, by rintro _ ⟨w, hw, rfl⟩; exact hFM w hw.1⟩
            have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
            obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
              (lt_add_of_pos_right (sInf ((fun w => (F w).toReal) '' S x)) hpos)
            refine ⟨y, fun _ => ⟨hy, fun w hw => ?_⟩⟩
            have := csInf_le hbdd ⟨w, hw, rfl⟩
            linarith
          · exact ⟨x, fun h => absurd h hx⟩
        choose g hg using hnext
        let xs : ℕ → V := fun n => Nat.rec x0 (fun k xk => g k xk) n
        have hxs0 : xs 0 = x0 := rfl
        have hxsS : ∀ n, xs (n+1) = g n (xs n) := fun n => rfl
        have hfin : ∀ n, F (xs n) ≠ ⊤ := by
          intro n
          induction n with
          | zero => exact hx0
          | succ k ih => rw [hxsS]; exact ((hg k (xs k) ih).1).1
        have hstep : ∀ n, xs (n+1) ∈ S (xs n) := fun n => by rw [hxsS]; exact (hg n (xs n) (hfin n)).1
        have hanti : ∀ n m, n ≤ m → S (xs m) ⊆ S (xs n) := by
          intro n m hnm
          induction m, hnm using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih => exact (hStrans _ _ (hstep k)).trans ih
        have hmem : ∀ n m, n ≤ m → xs m ∈ S (xs n) := fun n m h => hanti n m h (hSself _ (hfin m))
        have hdiam : ∀ n, ∀ w ∈ S (xs (n+1)), κ * ‖w - xs (n+1)‖ ≤ 1 / ((n:ℝ)+1) := by
          intro n w hw
          have h1 := hw.2
          have h2 : (F (xs (n+1))).toReal ≤ (F w).toReal + 1 / ((n:ℝ)+1) := by
            rw [hxsS]; exact (hg n (xs n) (hfin n)).2 w (hStrans _ _ (hstep n) hw)
          linarith
        have hcauchy : CauchySeq xs := by
          rw [Metric.cauchySeq_iff']
          intro e he
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hκ he)
          refine ⟨N+1, fun n hn => ?_⟩
          have := hdiam N (xs n) (hmem _ _ hn)
          rw [dist_eq_norm]
          by_contra hcon
          push Not at hcon
          nlinarith
        obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
        have hvS : ∀ n, v ∈ S (xs n) := by
          intro n
          apply (hSclosed (xs n)).mem_of_tendsto hv
          rw [Filter.eventually_atTop]
          exact ⟨n, fun m hm => hmem n m hm⟩
        refine ⟨v, (hvS 0).1, ?_, ?_⟩
        · have := (hvS 0).2
          rw [hxs0] at this
          exact this
        · intro w hwv hw
          by_contra hcon
          push Not at hcon
          have hwS : w ∈ S v := ⟨hw, hcon⟩
          have hpos : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos (mul_pos hκ hpos))
          have h1 := hdiam N w (hStrans _ _ (hvS (N+1)) hwS)
          have h2 := hdiam N v (hvS (N+1))
          have : ‖w - v‖ ≤ ‖w - xs (N+1)‖ + ‖v - xs (N+1)‖ := by
            have := norm_sub_le (w - xs (N+1)) (v - xs (N+1))
            simpa using this
          nlinarith
      have hκ : 0 < ε / lam := div_pos hε hlam
      have hFu_ne : F u ≠ ⊤ := by
        have : iInf F + (ε : EReal) < ⊤ := EReal.add_lt_top hproper.ne (EReal.coe_ne_top ε)
        exact ne_top_of_le_ne_top this.ne hu
      have hfu : (F u).toReal ≤ (iInf F).toReal + ε := by
        have h := hu
        rw [← hFcoe u hFu_ne, ← hMe, ← EReal.coe_add] at h
        exact EReal.coe_le_coe_iff.1 h
      by_cases hsmall : ‖F' u‖ ≤ ε / lam
      · exact ⟨u, hFu_ne, le_rfl, by simpa using hlam, hsmall⟩
      push Not at hsmall
      obtain ⟨d, hd⟩ : ∃ d : V, F' u d < -(ε / lam * ‖d‖) := by
        by_contra hcon
        push Not at hcon
        apply hsmall.not_ge
        refine ContinuousLinearMap.opNorm_le_bound _ hκ.le (fun d => ?_)
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have := hcon d; linarith
        · have := hcon (-d); simp at this; linarith
      have hGd := hgateaux u hFu_ne d
      have hslope := hGd.2.tendsto_slope_zero_right
      have hev1 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
          t⁻¹ • ((fun t : ℝ => (F (u + t • d)).toReal) (0 + t)
            - (fun t : ℝ => (F (u + t • d)).toReal) 0) < -(ε / lam * ‖d‖) :=
        hslope (Iio_mem_nhds hd)
      have hev2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), F (u + t • d) ≠ ⊤ :=
        Filter.Eventually.mono (nhdsWithin_le_nhds hGd.1) (fun t ht => ht.1)
      have hev3 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht1, ht2, ht3⟩ := (hev1.and (hev2.and hev3)).exists
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht1
      have hn : ‖(u + t • d) - u‖ = t * ‖d‖ := by simp [norm_smul, abs_of_pos ht3]
      have hfu' : (F (u + t • d)).toReal + ε / lam * ‖(u + t • d) - u‖ < (F u).toReal := by
        rw [hn]
        have : (F (u + t • d)).toReal - (F u).toReal < t * (-(ε / lam * ‖d‖)) := by
          rw [inv_mul_lt_iff₀ ht3] at ht1
          exact ht1
        nlinarith
      obtain ⟨v, hvfin, hv1, hv2⟩ := ekeland (ε / lam) hκ (u + t • d) ht2
      have hnn1 := norm_nonneg (v - (u + t • d))
      have hnn2 := norm_nonneg ((u + t • d) - u)
      refine ⟨v, hvfin, ?_, ?_, ?_⟩
      · rw [← hFcoe v hvfin, ← hFcoe u hFu_ne]
        exact EReal.coe_le_coe_iff.2 (by nlinarith)
      · have htri : ‖v - u‖ ≤ ‖v - (u + t • d)‖ + ‖(u + t • d) - u‖ :=
          norm_sub_le_norm_sub_add_norm_sub v (u + t • d) u
        have hMv := hFM v hvfin
        have h1 : ε / lam * ‖v - u‖ < ε := by nlinarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hlam] at h1
        nlinarith
      · have hlow : ∀ e : V, -(ε / lam * ‖e‖) ≤ F' v e := by
          intro e
          by_cases he : e = 0
          · simp [he]
          have hGe := hgateaux v hvfin e
          have hsl := hGe.2.tendsto_slope_zero_right
          apply ge_of_tendsto hsl
          have hev4 : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), F (v + s • e) ≠ ⊤ :=
            Filter.Eventually.mono (nhdsWithin_le_nhds hGe.1) (fun s hs => hs.1)
          filter_upwards [hev4, self_mem_nhdsWithin] with s hs1 hs2
          have hs2' : 0 < s := hs2
          have hne : v + s • e ≠ v := by
            intro h
            apply he
            have : s • e = 0 := by simpa using h
            exact (smul_eq_zero.1 this).resolve_left hs2'.ne'
          have := hv2 _ hne hs1
          have hn' : ‖v + s • e - v‖ = s * ‖e‖ := by simp [norm_smul, abs_of_pos hs2']
          rw [hn'] at this
          simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
          rw [le_inv_mul_iff₀ hs2']
          nlinarith
        refine ContinuousLinearMap.opNorm_le_bound _ hκ.le (fun e => ?_)
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨by linarith [hlow e], ?_⟩
        have := hlow (-e)
        simp at this
        linarith
