-- Prove2me | solution 1 for PerishablePricing.Backlog.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:40:20.459068+00:00
-- url     : https://prove2.me/submissions/ffa4fa92-3736-41a3-930f-6e4d8e7f0d8a

import Mathlib
import Definitions.hex_2c.hex_6a.Def_PerishablePricing_Backlog_Supplement_LostSalesModel
import Definitions.hex_99.hex_a5.Def_PerishablePricing_Backlog_Supplement_IntegerLostSalesModel

open PerishablePricing
open PerishablePricing.Backlog
open PerishablePricing.Backlog.Supplement
set_option maxHeartbeats 0

/-- Every clause of Theorem 2 (including its reference to (7),(8)), together with
the obstruction to a nondegenerate pricing interval under its printed assumptions. -/
theorem solution :
    (∀ {L : ℕ} (M : LostSalesModel L),
      M.toDemandData.C1 → M.toDemandData.C2 →
    M.dlo = M.dhi ∧
    (∀ n : ℕ, LNatConcaveOn (Vplus L L) (M.f n)) ∧
    (∀ (n : ℕ) (ε : ℝ), LNatConcaveOn (Vplus (L + 2) (L + 1)) (M.gJoint n ε)) ∧
    (∀ (n : ℕ) (ε : ℝ), LNatConcaveOn (Vplus (L + 3) (L + 1)) (M.phiJoint n ε)) ∧
    (∀ (n : ℕ) (s s' : Fin L → ℝ) (S D S' D' : ℝ),
      s ∈ LostSalesModel.stateSpace L → s' ∈ LostSalesModel.stateSpace L → s ≤ s' →
      M.IsLargestOptOrder n s S D → M.IsLargestOptOrder n s' S' D' →
      S ≤ S' ∧ D ≤ D' ∧ M.P D' ≤ M.P D) ∧
    (∀ (n : ℕ) (s : Fin L → ℝ) (ω S D S' D' : ℝ),
      s ∈ LostSalesModel.stateSpace L → 0 ≤ ω →
      M.IsLargestOptOrder n s S D → M.IsLargestOptOrder n (s + ω • (1 : Fin L → ℝ)) S' D' →
      S' ≤ S + ω ∧ D' ≤ D + ω) ∧
    (∀ (n : ℕ) (ε : ℝ) (s s' : Fin L → ℝ) (sl sl' d d' a a' : ℝ),
      s ∈ LostSalesModel.stateSpace L → LostSalesModel.sLast s ≤ sl →
      s' ∈ LostSalesModel.stateSpace L → LostSalesModel.sLast s' ≤ sl' →
      s ≤ s' → sl ≤ sl' → d ≤ d' →
      M.IsLargestOptDepletion n s sl d ε a → M.IsLargestOptDepletion n s' sl' d' ε a' →
      a ≤ a') ∧
    (∀ (n : ℕ) (ε : ℝ) (s : Fin L → ℝ) (sl d ω a a' : ℝ),
      s ∈ LostSalesModel.stateSpace L → LostSalesModel.sLast s ≤ sl → 0 ≤ ω →
      M.IsLargestOptDepletion n s sl d ε a →
      M.IsLargestOptDepletion n (s + ω • (1 : Fin L → ℝ)) (sl + ω) (d + ω) ε a' →
      a' ≤ a + ω)
    ) ∧
    (∀ {L : ℕ} (M : IntegerLostSalesModel L),
      M.toIntegerDemandData.C1 → M.toIntegerDemandData.C2 →
    M.lower = M.upper ∧
    (∀ n : ℕ, LNatConcaveOnZ (VplusZ L L) (M.f n)) ∧
    (∀ (n : ℕ) (ε : ℤ), LNatConcaveOnZ (VplusZ (L + 2) (L + 1)) (M.gJoint n ε)) ∧
    (∀ (n : ℕ) (ε : ℤ), LNatConcaveOnZ (VplusZ (L + 3) (L + 1)) (M.phiJoint n ε)) ∧
    (∀ (n : ℕ) (s s' : Fin L → ℤ) (S D S' D' : ℤ),
      s ∈ IntegerLostSalesModel.stateSpace L → s' ∈ IntegerLostSalesModel.stateSpace L → s ≤ s' →
      M.IsLargestOptOrder n s S D → M.IsLargestOptOrder n s' S' D' →
      S ≤ S' ∧ D ≤ D' ∧ M.P (D' : ℝ) ≤ M.P (D : ℝ)) ∧
    (∀ (n : ℕ) (s : Fin L → ℤ) (ω S D S' D' : ℤ),
      s ∈ IntegerLostSalesModel.stateSpace L → 0 ≤ ω →
      M.IsLargestOptOrder n s S D → M.IsLargestOptOrder n (s + ω • (1 : Fin L → ℤ)) S' D' →
      S' ≤ S + ω ∧ D' ≤ D + ω) ∧
    (∀ (n : ℕ) (ε : ℤ) (s s' : Fin L → ℤ) (sl sl' d d' a a' : ℤ),
      s ∈ IntegerLostSalesModel.stateSpace L → IntegerLostSalesModel.sLast s ≤ sl →
      s' ∈ IntegerLostSalesModel.stateSpace L → IntegerLostSalesModel.sLast s' ≤ sl' →
      s ≤ s' → sl ≤ sl' → d ≤ d' →
      M.IsLargestOptDepletion n s sl d ε a → M.IsLargestOptDepletion n s' sl' d' ε a' →
      a ≤ a') ∧
    (∀ (n : ℕ) (ε : ℤ) (s : Fin L → ℤ) (sl d ω a a' : ℤ),
      s ∈ IntegerLostSalesModel.stateSpace L → IntegerLostSalesModel.sLast s ≤ sl → 0 ≤ ω →
      M.IsLargestOptDepletion n s sl d ε a →
      M.IsLargestOptDepletion n (s + ω • (1 : Fin L → ℤ)) (sl + ω) (d + ω) ε a' →
      a' ≤ a + ω)
    ) := by
      set_option maxHeartbeats 0 in
        set_option maxRecDepth 4000 in
          classical
          have cdf_zero_below (Q : DemandData) (z : ℝ) (hz : z < Q.A) : Q.cdf z = 0 := by
            have hsub : Set.Iic z ⊆ (Set.Icc Q.A Q.B)ᶜ := by
              intro x hx hx'
              exact (not_le_of_gt hz) (le_trans hx'.1 hx)
            have hμ : Q.μ (Set.Iic z) = 0 := MeasureTheory.measure_mono_null hsub Q.support
            simp [DemandData.cdf, hμ]
          have deriv_cdf_zero_below (Q : DemandData) (z : ℝ) (hz : z < Q.A) :
              deriv Q.cdf z = 0 := by
            have heq : Q.cdf =ᶠ[nhds z] (fun _ : ℝ => (0 : ℝ)) := by
              filter_upwards [Iio_mem_nhds hz] with x hx
              exact cdf_zero_below Q x hx
            simpa using heq.deriv_eq
          have demand_range_singleton (Q : DemandData) (hC2 : Q.C2) : Q.dlo = Q.dhi := by
            apply le_antisymm Q.dlo_le_dhi
            by_contra hn
            have hlt : Q.dlo < Q.dhi := lt_of_not_ge hn
            have hz : -Q.dhi < Q.A := by linarith [Q.demand_nonneg]
            have hF : Q.cdf (0 - Q.dhi) = 0 := by
              simpa using cdf_zero_below Q (-Q.dhi) hz
            have hF' : deriv Q.cdf (0 - Q.dhi) = 0 := by
              simpa using deriv_cdf_zero_below Q (-Q.dhi) hz
            have htail : 0 < Q.tail (0 - Q.dhi) := by
              change 0 < 1 - Q.cdf (0 - Q.dhi)
              rw [hF]
              norm_num
            have hr := (hC2 Q.dhi ⟨Q.dlo_le_dhi, le_rfl⟩ 0 le_rfl htail).2.2
            have hrho : Q.rho Q.dhi 0 = 0 := by
              unfold DemandData.rho
              rw [hF']
              simp
            rw [hrho] at hr
            norm_num at hr
          have integer_demand_range_singleton (Q : IntegerDemandData) (hC2 : Q.C2) :
              Q.lower = Q.upper := by
            have hlo : (Q.lower : ℝ) ≤ (Q.upper : ℝ) := by
              simpa [Q.lower_eq, Q.upper_eq] using Q.dlo_le_dhi
            have hle : Q.lower ≤ Q.upper := by exact_mod_cast hlo
            apply le_antisymm hle
            by_contra hn
            have hlt : Q.lower < Q.upper := lt_of_not_ge hn
            have hltR : (Q.lower : ℝ) < (Q.upper : ℝ) := by exact_mod_cast hlt
            have hz : -(Q.upper : ℝ) < Q.A := by
              have hnonneg := Q.demand_nonneg
              rw [Q.lower_eq] at hnonneg
              linarith
            have hF : Q.toDemandData.cdf ((0 : ℝ) - (Q.upper : ℝ)) = 0 := by
              simpa using cdf_zero_below Q.toDemandData (-(Q.upper : ℝ)) hz
            have hF' : deriv Q.toDemandData.cdf ((0 : ℝ) - (Q.upper : ℝ)) = 0 := by
              simpa using deriv_cdf_zero_below Q.toDemandData (-(Q.upper : ℝ)) hz
            have htail : 0 < Q.toDemandData.tail ((0 : ℝ) - (Q.upper : ℝ)) := by
              change 0 < 1 - Q.toDemandData.cdf ((0 : ℝ) - (Q.upper : ℝ))
              rw [hF]
              norm_num
            have hr : 1 ≤ Q.toDemandData.rho (Q.upper : ℝ) 0 := by
              simpa only [Int.cast_zero] using
                (hC2 Q.upper ⟨hle, le_rfl⟩ 0 le_rfl (by simpa only [Int.cast_zero] using htail)).2.2
            have hrho : Q.toDemandData.rho (Q.upper : ℝ) 0 = 0 := by
              unfold DemandData.rho
              rw [hF']
              simp
            rw [hrho] at hr
            norm_num at hr
          have boundary_zero (Q : DemandData) (d : ℝ) (hd : 0 ≤ d + Q.A)
              (hc : 0 < Q.tail (0 - d) →
                DifferentiableAt ℝ Q.cdf (0 - d) ∧ 1 ≤ Q.rho d 0) :
              d = 0 ∧ ∀ᵐ x ∂Q.μ, x = 0 := by
            letI : MeasureTheory.IsProbabilityMeasure Q.μ := Q.isProb
            have hz : 0 - d ≤ Q.A := by linarith
            have hnot : ¬ 0 < Q.tail (0 - d) := by
              intro ht
              obtain ⟨hf, hr⟩ := hc ht
              have hzero : Q.cdf (0 - d) = 0 := by
                have heq : Q.cdf =ᶠ[nhdsWithin (0 - d) (Set.Iio (0 - d))]
                    (fun _ : ℝ => (0 : ℝ)) := by
                  filter_upwards [self_mem_nhdsWithin] with x hx
                  exact cdf_zero_below Q x (lt_of_lt_of_le hx hz)
                haveI : (nhdsWithin (0 - d) (Set.Iio (0 - d))).NeBot :=
                  nhdsWithin_Iio_neBot le_rfl
                exact tendsto_nhds_unique
                  (Filter.Tendsto.congr' heq hf.continuousAt.continuousWithinAt)
                  tendsto_const_nhds
              have hmin : IsLocalMin Q.cdf (0 - d) := by
                apply Filter.Eventually.of_forall
                intro x
                rw [hzero]
                exact ENNReal.toReal_nonneg
              have hderiv : deriv Q.cdf (0 - d) = 0 := hmin.deriv_eq_zero
              have hrho : Q.rho d 0 = 0 := by
                unfold DemandData.rho
                rw [hderiv]
                simp
              rw [hrho] at hr
              norm_num at hr
            have hF : Q.cdf (0 - d) = 1 := by
              have hle : Q.cdf (0 - d) ≤ 1 := by
                simpa [DemandData.cdf] using
                  ENNReal.toReal_mono ENNReal.one_ne_top (MeasureTheory.prob_le_one (μ := Q.μ) (s := Set.Iic (0 - d)))
              have ht : Q.tail (0 - d) ≤ 0 := le_of_not_gt hnot
              dsimp [DemandData.tail] at ht
              linarith
            have hμ : Q.μ (Set.Iic (0 - d)) = 1 :=
              (ENNReal.toReal_eq_one_iff _).mp hF
            have hxle : ∀ᵐ x ∂Q.μ, x ≤ 0 - d := by
              have hcμ := (MeasureTheory.prob_compl_eq_zero_iff measurableSet_Iic).mpr hμ
              apply MeasureTheory.ae_iff.mpr
              change Q.μ (Set.Iic (0 - d))ᶜ = 0
              exact hcμ
            have hxge : ∀ᵐ x ∂Q.μ, Q.A ≤ x := by
              have hs := (MeasureTheory.measure_eq_zero_iff_ae_notMem.mp Q.support)
              filter_upwards [hs] with x hx
              exact (not_not.mp hx).1
            have heq : ∀ᵐ x ∂Q.μ, x = 0 - d := by
              filter_upwards [hxle, hxge] with x hxl hxg
              exact le_antisymm hxl (le_trans hz hxg)
            have hi : (∫ x, x ∂Q.μ) = 0 - d := by
              calc
                (∫ x, x ∂Q.μ) = ∫ _, (0 - d) ∂Q.μ := MeasureTheory.integral_congr_ae heq
                _ = 0 - d := by simp
            have hd0 : d = 0 := by rw [Q.mean_zero] at hi; linarith
            exact ⟨hd0, by simpa [hd0] using heq⟩
          have real_domain (n k : ℕ) : LNatConvexSet (Vplus n k) := by
            intro u hu v hv α hα
            constructor
            · constructor
              · intro i j hij hj
                simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_comm] using min_le_min (add_le_add_right (hu.1 i j hij hj) α) (hv.1 i j hij hj)
              · intro i hi
                simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] using le_min (add_nonneg (hu.2 i hi) hα) (hv.2 i hi)
            · constructor
              · intro i j hij hj
                simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] using max_le_max (hu.1 i j hij hj) (sub_le_sub_right (hv.1 i j hij hj) α)
              · intro i hi
                exact le_trans (hu.2 i hi) (le_max_left _ _)
          have int_domain (n k : ℕ) : LNatConvexSetZ (VplusZ n k) := by
            intro u hu v hv α hα
            constructor
            · constructor
              · intro i j hij hj
                simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_comm] using min_le_min (add_le_add_right (hu.1 i j hij hj) α) (hv.1 i j hij hj)
              · intro i hi
                simpa using le_min (add_nonneg (hu.2 i hi) hα) (hv.2 i hi)
            · constructor
              · intro i j hij hj
                simpa using max_le_max (hu.1 i j hij hj) (sub_le_sub_right (hv.1 i j hij hj) α)
              · intro i hi
                exact le_trans (hu.2 i hi) (le_max_left _ _)
          let dom {K : Type} [Zero K] [LE K] (n k : ℕ) : Set (Fin n → K) :=
            {s | (∀ i j : Fin n, i ≤ j → (j : ℕ) < k → s i ≤ s j) ∧
              ∀ i : Fin n, (i : ℕ) < k → 0 ≤ s i}
          let mn {K : Type} [Add K] [Min K] {n : ℕ} (u v : Fin n → K) (α : K) :=
            fun i => min (u i + α) (v i)
          let mx {K : Type} [Sub K] [Max K] {n : ℕ} (u v : Fin n → K) (α : K) :=
            fun i => max (u i) (v i - α)
          let lc {K : Type} [Add K] [Sub K] [Min K] [Max K] [Zero K] [LE K]
              {n : ℕ} (k : ℕ) (F : (Fin n → K) → ℝ) : Prop :=
            ∀ u ∈ dom n k, ∀ v ∈ dom n k, ∀ α : K, 0 ≤ α →
              F u + F v ≤ F (mn u v α) + F (mx u v α)
          let last {K : Type} [Zero K] {L : ℕ} (s : Fin L → K) : K :=
            if h : 0 < L then s ⟨L - 1, by omega⟩ else 0
          let first {K : Type} {L : ℕ} (s : Fin L → K) (S : K) : K :=
            if h : 0 < L then s ⟨0, h⟩ else S
          let nxt {K : Type} [Zero K] [Max K] [Sub K] {L : ℕ}
              (s : Fin L → K) (S a : K) : Fin L → K :=
            fun i => max ((Fin.snoc s S : Fin (L + 1) → K) i.succ - a) 0
          let pp {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ} (r : K →+ ℝ)
              (c hp hm θ γ κ : ℝ) (F : (Fin L → K) → ℝ)
              (s : Fin L → K) (S d a ε : K) : ℝ :=
            (hm - c) * r S - (hm + θ) * r a + θ * (r d + r ε)
              - (hp + hm - κ) * max (r S - r a) 0 + γ * F (nxt s S a)
          let gg {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
              (r : K →+ ℝ) (c hp hm θ γ κ : ℝ) (F : (Fin L → K) → ℝ)
              (s : Fin L → K) (S d ε : K) : ℝ :=
            sSup ((fun a => pp r c hp hm θ γ κ F s S d a ε) ''
              Set.Icc (max (first s S) (d + ε)) (max S (d + ε)))
          have dom_ops {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              (n k : ℕ) (u : Fin n → K) (hu : u ∈ dom n k)
              (v : Fin n → K) (hv : v ∈ dom n k) (α : K) (hα : 0 ≤ α) :
              mn u v α ∈ dom n k ∧ mx u v α ∈ dom n k := by
            constructor
            · exact ⟨fun i j hij hj => min_le_min (by simpa [add_comm] using add_le_add_right (hu.1 i j hij hj) α)
                  (hv.1 i j hij hj),
                fun i hi => le_min (add_nonneg (hu.2 i hi) hα) (hv.2 i hi)⟩
            · exact ⟨fun i j hij hj => max_le_max (hu.1 i j hij hj)
                  (sub_le_sub_right (hv.1 i j hij hj) α),
                fun i hi => le_trans (hu.2 i hi) (le_max_left _ _)⟩
          have pos_dom {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {n : ℕ} (x : Fin n → K) (hx : ∀ i j, i ≤ j → x i ≤ x j) (a : K) :
              (fun i => max (x i - a) 0) ∈ dom n n := by
            exact ⟨fun i j hij _ => max_le_max (sub_le_sub_right (hx i j hij) a) le_rfl,
              fun i _ => le_max_right _ _⟩
          have sup_sum_le (A B : Set ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (C : ℝ)
              (h : ∀ a ∈ A, ∀ b ∈ B, a + b ≤ C) : sSup A + sSup B ≤ C := by
            have hb (a : ℝ) (ha : a ∈ A) : sSup B ≤ C - a :=
              csSup_le hB (fun b hb => by linarith [h a ha b hb])
            have ha : sSup A ≤ C - sSup B :=
              csSup_le hA (fun a ha => by linarith [hb a ha])
            linarith
          have conserve {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              (x y α : K) : min (x + α) y + max x (y - α) = x + y := by
            by_cases h : x + α ≤ y
            · rw [min_eq_left h, max_eq_right (by linarith : x ≤ y - α)]
              ring
            · rw [min_eq_right (by linarith : y ≤ x + α), max_eq_left (by linarith : y - α ≤ x)]
              ring
          have lift_lc {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {n : ℕ} (F : (Fin n → K) → ℝ) (hF : lc n F)
              (hmono : ∀ u ∈ dom n n, ∀ v ∈ dom n n, u ≤ v → F v ≤ F u)
              (x y : Fin n → K)
              (hx : ∀ i j, i ≤ j → x i ≤ x j) (hy : ∀ i j, i ≤ j → y i ≤ y j)
              (a b α : K) (hα : 0 ≤ α) :
              F (fun i => max (x i - a) 0) + F (fun i => max (y i - b) 0) ≤
                F (fun i => max (min (x i + α) (y i) - min (a + α) b) 0) +
                  F (fun i => max (max (x i) (y i - α) - max a (b - α)) 0) := by
            let p : Fin n → K := fun i => max (x i - a) 0
            let q : Fin n → K := fun i => max (y i - b) 0
            let R : Fin n → K := fun i => max (min (x i + α) (y i) - min (a + α) b) 0
            let T : Fin n → K := fun i => max (max (x i) (y i - α) - max a (b - α)) 0
            have hp : p ∈ dom n n := pos_dom x hx a
            have hq : q ∈ dom n n := pos_dom y hy b
            have hR : R ∈ dom n n := pos_dom _
              (fun i j hij => min_le_min (by simpa [add_comm] using add_le_add_right (hx i j hij) α) (hy i j hij)) _
            by_cases hab : a + α ≤ b
            · let δ := b - a - α
              have hδ : 0 ≤ δ := by dsimp [δ]; linarith
              have hRb : R ≤ mn q p δ := by
                intro i
                change max (min (x i + α) (y i) - min (a + α) b) 0 ≤
                  min (max (y i - b) 0 + δ) (max (x i - a) 0)
                rw [min_eq_left hab]
                apply le_min
                · apply max_le
                  · have h1 := min_le_right (x i + α) (y i)
                    have h2 := le_max_left (y i - b) (0 : K)
                    dsimp [δ]
                    linarith
                  · exact add_nonneg (le_max_right _ _) hδ
                · apply max_le_max_right
                  have h := min_le_left (x i + α) (y i)
                  linarith
              have hT : T = mx q p δ := by
                funext i
                dsimp [T, mx, q, p, δ]
                rw [max_eq_right (by linarith : a ≤ b - α)]
                simp only [max_def]
                split_ifs <;> linarith
              have h := hF q hq p hp δ hδ
              have hdec := hmono R hR _ (dom_ops n n q hq p hp δ hδ).1 hRb
              change F p + F q ≤ F R + F T
              rw [hT]
              linarith
            · let δ := a + α - b
              have hδ : 0 ≤ δ := by dsimp [δ]; linarith
              have hRb : R ≤ mn p q δ := by
                intro i
                change max (min (x i + α) (y i) - min (a + α) b) 0 ≤
                  min (max (x i - a) 0 + δ) (max (y i - b) 0)
                rw [min_eq_right (le_of_not_ge hab)]
                apply le_min
                · apply max_le
                  · have h1 := min_le_left (x i + α) (y i)
                    have h2 := le_max_left (x i - a) (0 : K)
                    dsimp [δ]
                    linarith
                  · exact add_nonneg (le_max_right _ _) hδ
                · exact max_le_max_right 0 (sub_le_sub_right (min_le_right _ _) b)
              have hT : T = mx p q δ := by
                funext i
                dsimp [T, mx, q, p, δ]
                rw [max_eq_left (by linarith : b - α ≤ a)]
                simp only [max_def]
                split_ifs <;> linarith
              have h := hF p hp q hq δ hδ
              have hdec := hmono R hR _ (dom_ops n n p hp q hq δ hδ).1 hRb
              change F p + F q ≤ F R + F T
              rw [hT]
              linarith
          have scalar_max (x y a b α : ℝ) (hα : 0 ≤ α) :
              max (min (x + α) y - min (a + α) b) 0 +
                max (max x (y - α) - max a (b - α)) 0 ≤
                  max (x - a) 0 + max (y - b) 0 := by
            let F : (Fin 1 → ℝ) → ℝ := fun w => -w 0
            have hF : lc 1 F := by
              intro u hu v hv β hβ
              dsimp [F, mn, mx]
              have hc := conserve (u 0) (v 0) β
              linarith
            have hm : ∀ u ∈ dom 1 1, ∀ v ∈ dom 1 1, u ≤ v → F v ≤ F u := by
              intro u hu v hv huv
              exact neg_le_neg (huv 0)
            have h := lift_lc F hF hm (fun _ => x) (fun _ => y)
              (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) a b α hα
            dsimp [F] at h
            linarith
          have last_nonneg {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s : Fin L → K) (hs : s ∈ dom L L) : 0 ≤ last s := by
            dsimp [last]
            split_ifs with h
            · exact hs.2 _ (by omega)
            · exact le_rfl
          have all_le_last {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s : Fin L → K) (hs : s ∈ dom L L) (i : Fin L) : s i ≤ last s := by
            dsimp [last]
            split_ifs with h
            · exact hs.1 i ⟨L - 1, by omega⟩ (by change i.val ≤ L - 1; omega) (by change L - 1 < L; omega)
            · exact False.elim (by have hi := i.isLt; omega)
          have ext_dom {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s : Fin L → K) (hs : s ∈ dom L L) (S : K) (hS : last s ≤ S) :
              (Fin.snoc s S : Fin (L + 1) → K) ∈ dom (L + 1) (L + 1) := by
            have hsS (i : Fin L) : s i ≤ S := le_trans (all_le_last s hs i) hS
            constructor
            · intro i j hij _
              revert hij
              refine Fin.lastCases ?_ (fun j => ?_) j
              · intro hij
                refine Fin.lastCases ?_ (fun i => ?_) i
                · simp
                · simpa using hsS i
              · refine Fin.lastCases ?_ (fun i => ?_) i
                · intro hij; exact False.elim (by simpa using hij)
                · intro hij; simpa using hs.1 i j (by simpa using hij) j.isLt
            · intro i _
              refine Fin.lastCases ?_ (fun i => ?_) i
              · simpa using le_trans (last_nonneg s hs) hS
              · simpa using hs.2 i i.isLt
          have first_eq {K : Type} {L : ℕ} (s : Fin L → K) (S : K) :
              first s S = (Fin.snoc s S : Fin (L + 1) → K) 0 := by
            cases L with
            | zero =>
              change S = (Fin.snoc s S : Fin 1 → K) (Fin.last 0)
              exact (@Fin.snoc_last 0 (fun _ : Fin 1 => K) S s).symm
            | succ L => simp [first, Fin.snoc]
          have first_le {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s : Fin L → K) (hs : s ∈ dom L L) (S : K) (hS : last s ≤ S) :
              0 ≤ first s S ∧ first s S ≤ S := by
            have h := ext_dom s hs S hS
            rw [first_eq]
            exact ⟨h.2 0 (by omega), by simpa using h.1 0 (Fin.last L) (Fin.zero_le _) (Fin.last L).isLt⟩
          have nxt_dom {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s : Fin L → K) (hs : s ∈ dom L L) (S : K) (hS : last s ≤ S) (a : K) :
              nxt s S a ∈ dom L L := by
            have h := ext_dom s hs S hS
            exact pos_dom _ (fun i j hij => h.1 i.succ j.succ (by simpa using hij) (by omega)) a
          have snoc_mn {K : Type} [Add K] [Min K] {L : ℕ}
              (s t : Fin L → K) (S T α : K) :
              (Fin.snoc (mn s t α) (min (S + α) T) : Fin (L + 1) → K) =
                mn (Fin.snoc s S) (Fin.snoc t T) α := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [mn]
          have snoc_mx {K : Type} [Sub K] [Max K] {L : ℕ}
              (s t : Fin L → K) (S T α : K) :
              (Fin.snoc (mx s t α) (max S (T - α)) : Fin (L + 1) → K) =
                mx (Fin.snoc s S) (Fin.snoc t T) α := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [mx]
          have valid_ops {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s t : Fin L → K) (hs : s ∈ dom L L) (ht : t ∈ dom L L)
              (S T α : K) (hS : last s ≤ S) (hT : last t ≤ T) (hα : 0 ≤ α) :
              last (mn s t α) ≤ min (S + α) T ∧ last (mx s t α) ≤ max S (T - α) := by
            dsimp [last, mn, mx]
            split_ifs with h
            · simp only [last, dif_pos h] at hS hT
              exact ⟨min_le_min (by simpa [add_comm] using add_le_add_right hS α) hT,
                max_le_max hS (sub_le_sub_right hT α)⟩
            · exact ⟨le_min (add_nonneg (le_trans (last_nonneg s hs) hS) hα)
                (le_trans (last_nonneg t ht) hT),
                le_trans (le_trans (last_nonneg s hs) hS) (le_max_left _ _)⟩
          have pp_lc {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hγ : 0 ≤ γ) (hk : κ ≤ hp + hm)
              (F : (Fin L → K) → ℝ) (hF : lc L F)
              (hmono : ∀ u ∈ dom L L, ∀ v ∈ dom L L, u ≤ v → F v ≤ F u)
              (s t : Fin L → K) (hs : s ∈ dom L L) (ht : t ∈ dom L L)
              (S T d e a b ε α : K) (hS : last s ≤ S) (hT : last t ≤ T) (hα : 0 ≤ α) :
              pp r c hp hm θ γ κ F s S d a ε + pp r c hp hm θ γ κ F t T e b ε ≤
                pp r c hp hm θ γ κ F (mn s t α) (min (S + α) T)
                  (min (d + α) e) (min (a + α) b) ε +
                pp r c hp hm θ γ κ F (mx s t α) (max S (T - α))
                  (max d (e - α)) (max a (b - α)) ε := by
            have hsx := ext_dom s hs S hS
            have htx := ext_dom t ht T hT
            have h := lift_lc F hF hmono
              (fun i : Fin L => (Fin.snoc s S : Fin (L + 1) → K) i.succ)
              (fun i : Fin L => (Fin.snoc t T : Fin (L + 1) → K) i.succ)
              (fun i j hij => hsx.1 _ _ (by simpa using hij) (by omega))
              (fun i j hij => htx.1 _ _ (by simpa using hij) (by omega)) a b α hα
            have hn : F (nxt s S a) + F (nxt t T b) ≤
                F (nxt (mn s t α) (min (S + α) T) (min (a + α) b)) +
                F (nxt (mx s t α) (max S (T - α)) (max a (b - α))) := by
              simpa only [nxt, snoc_mn, snoc_mx, mn, mx] using h
            have hSm := hr.monotone.map_min (a := S + α) (b := T)
            have hSM := hr.monotone.map_max (a := S) (b := T - α)
            have ham := hr.monotone.map_min (a := a + α) (b := b)
            have haM := hr.monotone.map_max (a := a) (b := b - α)
            have hSsum : r (min (S + α) T) + r (max S (T - α)) = r S + r T := by
              simpa only [map_add] using congrArg r (conserve S T α)
            have hasum : r (min (a + α) b) + r (max a (b - α)) = r a + r b := by
              simpa only [map_add] using congrArg r (conserve a b α)
            have hdsum : r (min (d + α) e) + r (max d (e - α)) = r d + r e := by
              simpa only [map_add] using congrArg r (conserve d e α)
            have hm' := scalar_max (r S) (r T) (r a) (r b) (r α)
              (by simpa using hr.monotone hα)
            have hm'' :
                max (r (min (S + α) T) - r (min (a + α) b)) 0 +
                max (r (max S (T - α)) - r (max a (b - α))) 0 ≤
                max (r S - r a) 0 + max (r T - r b) 0 := by
              simpa only [hr.monotone.map_min, hr.monotone.map_max, map_add, map_sub] using hm'
            dsimp [pp]
            linarith only [congrArg (fun z => (hm - c) * z) hSsum,
              congrArg (fun z => (hm + θ) * z) hasum, congrArg (fun z => θ * z) hdsum,
              mul_le_mul_of_nonneg_left hn hγ,
              mul_le_mul_of_nonneg_left hm'' (show 0 ≤ hp + hm - κ by linarith)]
          have nxt_zero {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s : Fin L → K) (hs : s ∈ dom L L) (S a : K)
              (hS : last s ≤ S) (ha : S ≤ a) : nxt s S a = 0 := by
            have he := ext_dom s hs S hS
            funext i
            change max ((Fin.snoc s S : Fin (L + 1) → K) i.succ - a) 0 = 0
            apply max_eq_right
            have h := he.1 i.succ (Fin.last L) (Fin.le_last _) (Fin.last L).isLt
            simp only [Fin.snoc_last] at h
            linarith
          have pp_bound {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c)
              (F : (Fin L → K) → ℝ) (hF : ∀ u ∈ dom L L, F u ≤ 0)
              (s : Fin L → K) (hs : s ∈ dom L L) (S d a ε : K)
              (hS : last s ≤ S) (ha : max (first s S) (d + ε) ≤ a) :
              pp r c hp hm θ γ κ F s S d a ε ≤ 0 := by
            have hS0 : 0 ≤ r S := by simpa using hr.monotone (le_trans (last_nonneg s hs) hS)
            have ha0 : 0 ≤ r a := by
              simpa using hr.monotone (le_trans (first_le s hs S hS).1 (le_trans (le_max_left _ _) ha))
            have hat : r d + r ε ≤ r a := by
              simpa only [map_add] using hr.monotone (le_trans (le_max_right _ _) ha)
            have hFn := mul_nonpos_of_nonneg_of_nonpos hγ (hF _ (nxt_dom s hs S hS a))
            dsimp [pp]
            by_cases h : r a ≤ r S
            · rw [max_eq_left (by linarith : 0 ≤ r S - r a)]
              linarith only [hFn, mul_nonneg (sub_nonneg.mpr hκc) hS0, mul_nonneg hκ ha0,
                mul_nonneg hhp (sub_nonneg.mpr h), mul_nonneg hθ (sub_nonneg.mpr hat)]
            · rw [max_eq_right (by linarith : r S - r a ≤ 0)]
              linarith only [hFn, mul_nonneg hc hS0, mul_nonneg hhm (show 0 ≤ r a - r S by linarith),
                mul_nonneg hθ (sub_nonneg.mpr hat)]
          have pp_after {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hhm : 0 ≤ hm) (hθ : 0 ≤ θ)
              (F : (Fin L → K) → ℝ) (s : Fin L → K) (hs : s ∈ dom L L)
              (S d a b ε : K) (hS : last s ≤ S) (hba : b ≤ a) (hb : S ≤ b) :
              pp r c hp hm θ γ κ F s S d a ε ≤ pp r c hp hm θ γ κ F s S d b ε := by
            have ha : S ≤ a := le_trans hb hba
            have hbr := hr.monotone hb
            have har := hr.monotone ha
            have hbar := hr.monotone hba
            dsimp [pp]
            rw [nxt_zero s hs S a hS ha, nxt_zero s hs S b hS hb,
              max_eq_right (by linarith : r S - r a ≤ 0),
              max_eq_right (by linarith : r S - r b ≤ 0)]
            linarith only [mul_nonneg (show 0 ≤ hm + θ by linarith) (sub_nonneg.mpr hbar)]
          have gg_bounds {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c)
              (F : (Fin L → K) → ℝ) (hF : ∀ u ∈ dom L L, F u ≤ 0)
              (s : Fin L → K) (hs : s ∈ dom L L) (S d ε : K) (hS : last s ≤ S) :
              gg r c hp hm θ γ κ F s S d ε ≤ 0 ∧
              ∀ a : K, max (first s S) (d + ε) ≤ a →
                pp r c hp hm θ γ κ F s S d a ε ≤ gg r c hp hm θ γ κ F s S d ε := by
            let A := Set.Icc (max (first s S) (d + ε)) (max S (d + ε))
            have hne : A.Nonempty := Set.nonempty_Icc.mpr (max_le_max_right _ (first_le s hs S hS).2)
            have hbd : BddAbove ((fun a => pp r c hp hm θ γ κ F s S d a ε) '' A) := by
              refine ⟨0, ?_⟩
              rintro _ ⟨a, ha, rfl⟩
              exact pp_bound r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF s hs S d a ε hS ha.1
            constructor
            · exact csSup_le (hne.image _) (by
                rintro _ ⟨a, ha, rfl⟩
                exact pp_bound r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF s hs S d a ε hS ha.1)
            · intro a ha
              let b := min a (max S (d + ε))
              have hb : b ∈ A := ⟨le_min ha (max_le_max_right _ (first_le s hs S hS).2), min_le_right _ _⟩
              have hle : pp r c hp hm θ γ κ F s S d a ε ≤ pp r c hp hm θ γ κ F s S d b ε := by
                by_cases h : a ≤ max S (d + ε)
                · simp [b, min_eq_left h]
                · dsimp [b]
                  rw [min_eq_right (le_of_not_ge h)]
                  exact pp_after r hr c hp hm θ γ κ hhm hθ F s hs S d a _ ε hS
                    (le_of_not_ge h) (le_max_left _ _)
              exact le_trans hle (le_csSup hbd ⟨b, hb, rfl⟩)
          have first_mn {K : Type} [Add K] [Min K] {L : ℕ}
              (s t : Fin L → K) (S T α : K) :
              first (mn s t α) (min (S + α) T) = min (first s S + α) (first t T) := by
            simp only [first_eq, snoc_mn, mn]
          have first_mx {K : Type} [Sub K] [Max K] {L : ℕ}
              (s t : Fin L → K) (S T α : K) :
              first (mx s t α) (max S (T - α)) = max (first s S) (first t T - α) := by
            simp only [first_eq, snoc_mx, mx]
          have gg_lc {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c) (hk : κ ≤ hp + hm)
              (F : (Fin L → K) → ℝ) (hnon : ∀ u ∈ dom L L, F u ≤ 0) (hF : lc L F)
              (hmono : ∀ u ∈ dom L L, ∀ v ∈ dom L L, u ≤ v → F v ≤ F u)
              (s t : Fin L → K) (hs : s ∈ dom L L) (ht : t ∈ dom L L)
              (S T d e ε α : K) (hS : last s ≤ S) (hT : last t ≤ T) (hα : 0 ≤ α) :
              gg r c hp hm θ γ κ F s S d ε + gg r c hp hm θ γ κ F t T e ε ≤
                gg r c hp hm θ γ κ F (mn s t α) (min (S + α) T) (min (d + α) e) ε +
                gg r c hp hm θ γ κ F (mx s t α) (max S (T - α)) (max d (e - α)) ε := by
            have hmeet := (dom_ops L L s hs t ht α hα).1
            have hM := (dom_ops L L s hs t ht α hα).2
            have hvm := (valid_ops s t hs ht S T α hS hT hα).1
            have hvM := (valid_ops s t hs ht S T α hS hT hα).2
            have hne (u : Fin L → K) (hu : u ∈ dom L L) (U z : K) (hU : last u ≤ U) :
                (Set.Icc (max (first u U) (z + ε)) (max U (z + ε))).Nonempty :=
              Set.nonempty_Icc.mpr (max_le_max_right _ (first_le u hu U hU).2)
            apply sup_sum_le _ _ ((hne s hs S d hS).image _) ((hne t ht T e hT).image _)
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            have haa := (max_le_iff.mp ha.1)
            have hbb := (max_le_iff.mp hb.1)
            have ham : max (first (mn s t α) (min (S + α) T)) (min (d + α) e + ε) ≤
                min (a + α) b := by
              rw [first_mn]
              apply max_le
              · exact min_le_min (by linarith [haa.1]) hbb.1
              · have h1 : d + α + ε ≤ a + α := by linarith [haa.2]
                have h2 : e + ε ≤ b := hbb.2
                simpa only [min_add_add_right] using min_le_min h1 h2
            have haM : max (first (mx s t α) (max S (T - α))) (max d (e - α) + ε) ≤
                max a (b - α) := by
              rw [first_mx]
              apply max_le
              · exact max_le_max haa.1 (sub_le_sub_right hbb.1 α)
              · have h1 : d + ε ≤ a := haa.2
                have h2 : e - α + ε ≤ b - α := by linarith [hbb.2]
                simpa only [max_add_add_right] using max_le_max h1 h2
            have hmle := (gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc
              F hnon _ hmeet _ _ ε hvm).2 _ ham
            have hMle := (gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc
              F hnon _ hM _ _ ε hvM).2 _ haM
            exact le_trans (pp_lc r hr c hp hm θ γ κ hγ hk F hF hmono s t hs ht
              S T d e a b ε α hS hT hα) (add_le_add hmle hMle)
          have last_mono {K : Type} [Zero K] [Preorder K] {L : ℕ}
              (s t : Fin L → K) (h : s ≤ t) : last s ≤ last t := by
            dsimp [last]
            split_ifs
            · exact h _
            · exact le_rfl
          have first_mono {K : Type} [Preorder K] {L : ℕ}
              (s t : Fin L → K) (S T : K) (h : s ≤ t) (hS : S ≤ T) : first s S ≤ first t T := by
            dsimp [first]
            split_ifs
            · exact h _
            · exact hS
          have nxt_mono {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {L : ℕ}
              (s t : Fin L → K) (S : K) (a : K) (h : s ≤ t) : nxt s S a ≤ nxt t S a := by
            have he : (Fin.snoc s S : Fin (L + 1) → K) ≤ Fin.snoc t S := by
              intro i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp
              · simpa using h j
            intro i
            exact max_le_max_right 0 (sub_le_sub_right (he i.succ) a)
          have gg_mono {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c)
              (F : (Fin L → K) → ℝ) (hnon : ∀ u ∈ dom L L, F u ≤ 0)
              (hmono : ∀ u ∈ dom L L, ∀ v ∈ dom L L, u ≤ v → F v ≤ F u)
              (s t : Fin L → K) (hs : s ∈ dom L L) (ht : t ∈ dom L L)
              (S d ε : K) (hS : last s ≤ S) (hT : last t ≤ S) (hst : s ≤ t) :
              gg r c hp hm θ γ κ F t S d ε ≤ gg r c hp hm θ γ κ F s S d ε := by
            apply csSup_le ((Set.nonempty_Icc.mpr
              (max_le_max_right (d + ε) (first_le t ht S hT).2)).image _)
            rintro _ ⟨a, ha, rfl⟩
            have hlow : max (first s S) (d + ε) ≤ a :=
              le_trans (max_le_max_right _ (first_mono s t S S hst le_rfl)) ha.1
            have hval : pp r c hp hm θ γ κ F t S d a ε ≤ pp r c hp hm θ γ κ F s S d a ε := by
              have h := hmono _ (nxt_dom s hs S hS a) _ (nxt_dom t ht S hT a) (nxt_mono s t S a hst)
              dsimp [pp]
              linarith [mul_le_mul_of_nonneg_left h hγ]
            exact le_trans hval ((gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc
              F hnon s hs S d ε hS).2 a hlow)
          let vv {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (c hp hm θ γ κ : ℝ) (F : (Fin L → K) → ℝ)
              (s : Fin L → K) : ℝ :=
            sSup ((fun S => gg r c hp hm θ γ κ F s S 0 0) '' Set.Ici (last s))
          let good {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (F : (Fin L → K) → ℝ) : Prop :=
            (∀ s ∈ dom L L, F s ≤ 0) ∧
            (∀ s ∈ dom L L, ∀ t ∈ dom L L, s ≤ t → F t ≤ F s) ∧ lc L F
          have vv_good {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c) (hk : κ ≤ hp + hm)
              (F : (Fin L → K) → ℝ) (hF : good F) : good (vv r c hp hm θ γ κ F) := by
            have hne (s : Fin L → K) : (Set.Ici (last s)).Nonempty := ⟨last s, le_rfl⟩
            have hbd (s : Fin L → K) (hs : s ∈ dom L L) :
                BddAbove ((fun S => gg r c hp hm θ γ κ F s S 0 0) '' Set.Ici (last s)) := by
              refine ⟨0, ?_⟩
              rintro _ ⟨S, hS, rfl⟩
              exact (gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF.1 s hs S 0 0 hS).1
            have hval (s : Fin L → K) (hs : s ∈ dom L L) (S : K) (hS : last s ≤ S) :
                gg r c hp hm θ γ κ F s S 0 0 ≤ vv r c hp hm θ γ κ F s :=
              le_csSup (hbd s hs) ⟨S, hS, rfl⟩
            constructor
            · intro s hs
              exact csSup_le ((hne s).image _) (by
                rintro _ ⟨S, hS, rfl⟩
                exact (gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF.1 s hs S 0 0 hS).1)
            constructor
            · intro s hs t ht hst
              apply csSup_le ((hne t).image _)
              rintro _ ⟨S, hS, rfl⟩
              have hsS := le_trans (last_mono s t hst) hS
              exact le_trans (gg_mono r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc
                F hF.1 hF.2.1 s t hs ht S 0 0 hsS hS hst) (hval s hs S hsS)
            · intro s hs t ht α hα
              apply sup_sum_le _ _ ((hne s).image _) ((hne t).image _)
              rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
              have h := gg_lc r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc hk F hF.1 hF.2.2 hF.2.1
                s t hs ht S T 0 0 0 α hS hT hα
              have hz : min ((0 : K) + α) 0 = 0 := by simp [min_eq_right hα]
              have hZ : max (0 : K) (0 - α) = 0 := by simp [max_eq_left (neg_nonpos.mpr hα)]
              rw [hz, hZ] at h
              exact le_trans h (add_le_add
                (hval _ (dom_ops L L s hs t ht α hα).1 _ (valid_ops s t hs ht S T α hS hT hα).1)
                (hval _ (dom_ops L L s hs t ht α hα).2 _ (valid_ops s t hs ht S T α hS hT hα).2))
          have engine {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c) (hk : κ ≤ hp + hm)
              (F : ℕ → (Fin L → K) → ℝ) (hzero : ∀ s, F 0 s = 0)
              (hstep : ∀ n s, s ∈ dom L L → F (n + 1) s = vv r c hp hm θ γ κ (F n) s) :
              ∀ n, good (F n) := by
            intro n
            induction n with
            | zero =>
              refine ⟨fun s _ => by simp [hzero], fun s _ t _ _ => by simp [hzero], ?_⟩
              intro s hs t ht α hα
              simp [hzero]
            | succ n ih =>
              have h := vv_good r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc hk (F n) ih
              refine ⟨?_, ?_, ?_⟩
              · intro s hs
                rw [hstep n s hs]
                exact h.1 s hs
              · intro s hs t ht hst
                rw [hstep n s hs, hstep n t ht]
                exact h.2.1 s hs t ht hst
              · intro s hs t ht α hα
                rw [hstep n s hs, hstep n t ht,
                  hstep n _ (dom_ops L L s hs t ht α hα).1,
                  hstep n _ (dom_ops L L s hs t ht α hα).2]
                exact h.2.2 s hs t ht α hα
          have last_nxt {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (s : Fin L → K) (S a : K) :
              last (nxt s S a) = if L = 0 then 0 else max (S - a) 0 := by
            cases L with
            | zero => simp [last]
            | succ L =>
              simp only [last, dif_pos (Nat.zero_lt_succ L), Nat.succ_ne_zero, ite_false]
              change max ((Fin.snoc s S : Fin (L + 2) → K)
                ((⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)).succ) - a) 0 = max (S - a) 0
              have hi : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)).succ = Fin.last (L + 1) := by
                apply Fin.ext
                rfl
              rw [hi, Fin.snoc_last]
          have pp_original {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ : ℝ) (F : (Fin L → K) → ℝ)
              (s : Fin L → K) (S d a ε : K) :
              pp r c hp hm θ γ (if L = 0 then 0 else γ * c) F s S d a ε =
                γ * c * r (last (nxt s S a)) - c * r S - θ * (r a - (r d + r ε))
                - hp * r (max (S - a) 0) - hm * r (max (a - S) 0) + γ * F (nxt s S a) := by
            have hmax : max (r a - r S) 0 = max (r S - r a) 0 + (r a - r S) := by
              by_cases h : r a ≤ r S
              · rw [max_eq_right (by linarith : r a - r S ≤ 0),
                  max_eq_left (by linarith : 0 ≤ r S - r a)]
                ring
              · rw [max_eq_left (by linarith : 0 ≤ r a - r S),
                  max_eq_right (by linarith : r S - r a ≤ 0)]
                ring
            rw [last_nxt]
            simp only [hr.monotone.map_max, map_sub, map_zero]
            rw [hmax]
            dsimp [pp]
            by_cases hL : L = 0
            · simp only [if_pos hL, map_zero]; ring
            · simp only [if_neg hL, hr.monotone.map_max, map_sub, map_zero]; ring
          have scalar_exchange {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              (A B : K → ℝ) (U V : ℝ) (a b α : K)
              (ha : A a = U) (hb : B b = V)
              (hA : A (max a (b - α)) ≤ U) (hB : B (min (a + α) b) ≤ V)
              (hlargest : A (max a (b - α)) = U → max a (b - α) ≤ a)
              (h : A a + B b ≤ B (min (a + α) b) + A (max a (b - α))) : b ≤ a + α := by
            have heq : A (max a (b - α)) = U := by linarith
            have hc := le_trans (le_max_right a (b - α)) (hlargest heq)
            linarith
          have vv_le {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c)
              (F : (Fin L → K) → ℝ) (hnon : ∀ u ∈ dom L L, F u ≤ 0)
              (s : Fin L → K) (hs : s ∈ dom L L) (S : K) (hS : last s ≤ S) :
              gg r c hp hm θ γ κ F s S 0 0 ≤ vv r c hp hm θ γ κ F s := by
            refine le_csSup (s := (fun T => gg r c hp hm θ γ κ F s T 0 0) '' Set.Ici (last s)) ?_ ⟨S, hS, rfl⟩
            refine ⟨0, ?_⟩
            rintro _ ⟨T, hT, rfl⟩
            exact (gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hnon s hs T 0 0 hT).1
          have order_exchange {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c) (hk : κ ≤ hp + hm)
              (F : (Fin L → K) → ℝ) (hF : good F)
              (s t : Fin L → K) (hs : s ∈ dom L L) (ht : t ∈ dom L L)
              (S T α : K) (hS : last s ≤ S) (hT : last t ≤ T) (hα : 0 ≤ α)
              (hst : ∀ i, t i ≤ s i + α)
              (hsval : gg r c hp hm θ γ κ F s S 0 0 = vv r c hp hm θ γ κ F s)
              (htval : gg r c hp hm θ γ κ F t T 0 0 = vv r c hp hm θ γ κ F t)
              (hlarge : ∀ U, last s ≤ U → gg r c hp hm θ γ κ F s U 0 0 = vv r c hp hm θ γ κ F s → U ≤ S) :
              T ≤ S + α := by
            have hmn : mn s t α = t := by funext i; exact min_eq_right (hst i)
            have hM : mx s t α = s := by funext i; exact max_eq_left (by linarith [hst i])
            have hv := valid_ops s t hs ht S T α hS hT hα
            rw [hmn, hM] at hv
            have h := gg_lc r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc hk F hF.1 hF.2.2 hF.2.1
              s t hs ht S T 0 0 0 α hS hT hα
            have hz : min ((0 : K) + α) 0 = 0 := by simp [min_eq_right hα]
            have hZ : max (0 : K) (0 - α) = 0 := by simp [max_eq_left (neg_nonpos.mpr hα)]
            rw [hmn, hM, hz, hZ] at h
            exact scalar_exchange
              (fun U => gg r c hp hm θ γ κ F s U 0 0)
              (fun U => gg r c hp hm θ γ κ F t U 0 0)
              _ _ S T α hsval htval
              (vv_le r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF.1 s hs _ hv.2)
              (vv_le r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF.1 t ht _ hv.1)
              (hlarge _ hv.2) h
          have depletion_exchange {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
              {L : ℕ} (r : K →+ ℝ) (hr : StrictMono r)
              (c hp hm θ γ κ : ℝ) (hc : 0 ≤ c) (hhp : 0 ≤ hp) (hhm : 0 ≤ hm)
              (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hκc : κ ≤ c) (hk : κ ≤ hp + hm)
              (F : (Fin L → K) → ℝ) (hF : good F)
              (s t : Fin L → K) (hs : s ∈ dom L L) (ht : t ∈ dom L L)
              (S T d e a b ε α : K) (hS : last s ≤ S) (hT : last t ≤ T) (hα : 0 ≤ α)
              (hst : ∀ i, t i ≤ s i + α) (hTS : T ≤ S + α) (hed : e ≤ d + α)
              (ha : IsGreatest {z | z ∈ Set.Icc (max (first s S) (d + ε)) (max S (d + ε)) ∧
                pp r c hp hm θ γ κ F s S d z ε = gg r c hp hm θ γ κ F s S d ε} a)
              (hb : b ∈ Set.Icc (max (first t T) (e + ε)) (max T (e + ε)) ∧
                pp r c hp hm θ γ κ F t T e b ε = gg r c hp hm θ γ κ F t T e ε) : b ≤ a + α := by
            have hmn : mn s t α = t := by funext i; exact min_eq_right (hst i)
            have hmx : mx s t α = s := by funext i; exact max_eq_left (by linarith [hst i])
            have hfirst : first t T ≤ first s S + α := by
              have h := first_mn s t S T α
              rw [hmn, min_eq_right hTS] at h
              exact le_trans (le_of_eq h) (min_le_left _ _)
            have hupper : max T (e + ε) ≤ max S (d + ε) + α := by
              apply max_le
              · linarith [le_max_left S (d + ε)]
              · linarith [le_max_right S (d + ε)]
            have hca : max a (b - α) ∈ Set.Icc (max (first s S) (d + ε)) (max S (d + ε)) := by
              exact ⟨le_trans ha.1.1.1 (le_max_left _ _),
                max_le ha.1.1.2 (by linarith [hb.1.2, hupper])⟩
            have hcb : min (a + α) b ∈ Set.Icc (max (first t T) (e + ε)) (max T (e + ε)) := by
              constructor
              · apply le_min
                · apply max_le
                  · linarith [(max_le_iff.mp ha.1.1.1).1]
                  · linarith [(max_le_iff.mp ha.1.1.1).2]
                · exact hb.1.1
              · exact le_trans (min_le_right _ _) hb.1.2
            have h := pp_lc r hr c hp hm θ γ κ hγ hk F hF.2.2 hF.2.1
              s t hs ht S T d e a b ε α hS hT hα
            rw [hmn, hmx, min_eq_right hTS, max_eq_left (by linarith : T - α ≤ S),
              min_eq_right hed, max_eq_left (by linarith : e - α ≤ d)] at h
            exact scalar_exchange
              (fun z => pp r c hp hm θ γ κ F s S d z ε)
              (fun z => pp r c hp hm θ γ κ F t T e z ε)
              _ _ a b α ha.1.2 hb.2
              ((gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF.1 s hs S d ε hS).2 _ hca.1)
              ((gg_bounds r hr c hp hm θ γ κ hc hhp hhm hθ hγ hκ hκc F hF.1 t ht T e ε hT).2 _ hcb.1)
              (fun heq => ha.2 ⟨hca, heq⟩) h
          have prefix_valid {K : Type} [Zero K] [Preorder K] {L n : ℕ}
              (w : Fin n → K) (hw : w ∈ dom n (L + 1)) (hn : L < n := by omega) :
              (fun i : Fin L => w ⟨i, by omega⟩) ∈ dom L L ∧
                last (fun i : Fin L => w ⟨i, by omega⟩) ≤ w ⟨L, hn⟩ := by
            constructor
            · constructor
              · intro i j hij hj
                exact hw.1 _ _ (by simpa using hij) (by simpa using Nat.lt_succ_of_lt hj)
              · intro i hi
                exact hw.2 _ (by simpa using Nat.lt_succ_of_lt hi)
            · dsimp [last]
              split_ifs with h
              · exact hw.1 _ _ (by change L - 1 ≤ L; omega) (by change L < L + 1; omega)
              · exact hw.2 _ (by change L < L + 1; omega)
          constructor
          ·
            intro L M hC1 hC2
            let r : ℝ →+ ℝ := AddMonoidHom.id ℝ
            have hr : StrictMono r := fun _ _ h => h
            let κ : ℝ := if L = 0 then 0 else M.γ * M.c
            have hκ : 0 ≤ κ := by
              dsimp [κ]; split_ifs
              · exact le_rfl
              · exact mul_nonneg M.γ_nonneg M.c_nonneg
            have hκc : κ ≤ M.c := by
              dsimp [κ]; split_ifs
              · exact M.c_nonneg
              · simpa using mul_le_mul_of_nonneg_right M.γ_le_one M.c_nonneg
            have hk : κ ≤ M.hp + M.hm := by
              dsimp [κ]; split_ifs
              · linarith [M.hp_nonneg, M.hm_nonneg]
              · exact M.cost_condition
            have hp : ∀ (F : (Fin L → ℝ) → ℝ) s S d a ε,
                pp r M.c M.hp M.hm M.θ M.γ κ F s S d a ε = M.phi F s S d a ε := by
              intro F s S d a ε
              exact pp_original r hr M.c M.hp M.hm M.θ M.γ F s S d a ε
            have hg : ∀ (F : (Fin L → ℝ) → ℝ) s S d ε,
                gg r M.c M.hp M.hm M.θ M.γ κ F s S d ε = M.g F s S d ε := by
              intros
              simp only [gg, hp, first, LostSalesModel.g, LostSalesModel.depletionSet, LostSalesModel.sFirst]
            have heq := demand_range_singleton M.toDemandData hC2
            have hz := boundary_zero M.toDemandData M.dlo M.demand_nonneg (fun ht =>
              ⟨(hC2 M.dlo ⟨le_rfl, M.dlo_le_dhi⟩ 0 le_rfl ht).1,
                (hC2 M.dlo ⟨le_rfl, M.dlo_le_dhi⟩ 0 le_rfl ht).2.2⟩)
            have hdlo : M.dlo = 0 := hz.1
            have hdhi : M.dhi = 0 := by rw [← heq]; exact hdlo
            haveI : MeasureTheory.IsProbabilityMeasure M.μ := M.isProb
            have hG (F : (Fin L → ℝ) → ℝ) (s : Fin L → ℝ) (S : ℝ) (hS : 0 ≤ S) :
                M.G F s S 0 = gg r M.c M.hp M.hm M.θ M.γ κ F s S 0 0 := by
              have hi : (∫ ε, min ε S ∂M.μ) = 0 := by
                calc
                  _ = ∫ _, (0 : ℝ) ∂M.μ := MeasureTheory.integral_congr_ae (by
                    filter_upwards [hz.2] with ε hε
                    simp [hε, hS])
                  _ = 0 := by simp
              have hj : (∫ ε, M.g F s S 0 ε ∂M.μ) = M.g F s S 0 0 := by
                calc
                  _ = ∫ _, M.g F s S 0 0 ∂M.μ := MeasureTheory.integral_congr_ae (by
                    filter_upwards [hz.2] with ε hε
                    rw [hε])
                  _ = _ := by simp
              simp only [LostSalesModel.G, DemandData.revenue, zero_add, hi, hj, mul_zero, zero_add, hg]
            have hstep (n : ℕ) (s : Fin L → ℝ) (hs : s ∈ dom L L) :
                M.f (n + 1) s = vv r M.c M.hp M.hm M.θ M.γ κ (M.f n) s := by
              rw [LostSalesModel.f]
              change sSup _ = sSup _
              congr 1
              ext z
              constructor
              · rintro ⟨⟨S, D⟩, hSD, rfl⟩
                have hSD' : last s ≤ S ∧ D = 0 := by
                  simpa only [LostSalesModel.orderSet, Set.mem_ofPred_eq, DemandData.demandSet,
                    hdlo, hdhi, Set.Icc_self, Set.mem_singleton_iff, last, LostSalesModel.sLast] using hSD
                rcases hSD' with ⟨hS, rfl⟩
                exact ⟨S, hS, (hG (M.f n) s S (le_trans (last_nonneg s hs) hS)).symm⟩
              · rintro ⟨S, hS, rfl⟩
                change last s ≤ S at hS
                refine ⟨(S, 0), ?_, hG (M.f n) s S (le_trans (last_nonneg s hs) hS)⟩
                simpa only [LostSalesModel.orderSet, Set.mem_ofPred_eq, DemandData.demandSet,
                  hdlo, hdhi, Set.Icc_self, Set.mem_singleton_iff, last, LostSalesModel.sLast, and_true] using hS
            have hgood := engine r hr M.c M.hp M.hm M.θ M.γ κ M.c_nonneg M.hp_nonneg M.hm_nonneg
              M.θ_nonneg M.γ_nonneg hκ hκc hk M.f (by intro s; rfl) hstep
            have hglc (n : ℕ) := gg_lc r hr M.c M.hp M.hm M.θ M.γ κ
              M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
              (M.f n) (hgood n).1 (hgood n).2.2 (hgood n).2.1
            have hplc (n : ℕ) := pp_lc r hr M.c M.hp M.hm M.θ M.γ κ M.γ_nonneg hk
              (M.f n) (hgood n).2.2 (hgood n).2.1
            have horder (n : ℕ) (s : Fin L → ℝ) (hs : s ∈ dom L L) (S D : ℝ)
                (h : M.IsLargestOptOrder n s S D) :
                D = 0 ∧ last s ≤ S ∧
                gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S 0 0 = vv r M.c M.hp M.hm M.θ M.γ κ (M.f n) s ∧
                ∀ U, last s ≤ U →
                  gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s U 0 0 = vv r M.c M.hp M.hm M.θ M.γ κ (M.f n) s → U ≤ S := by
              have hf : last s ≤ S ∧ D = 0 := by
                simpa only [LostSalesModel.orderSet, Set.mem_ofPred_eq, DemandData.demandSet,
                  hdlo, hdhi, Set.Icc_self, Set.mem_singleton_iff, last, LostSalesModel.sLast] using h.1.1
              refine ⟨hf.2, hf.1, ?_, ?_⟩
              · rw [← hG (M.f n) s S (le_trans (last_nonneg s hs) hf.1), ← hf.2, ← hstep n s hs]
                exact h.1.2
              · intro U hU hval
                apply (h.2 U 0 ?_).1
                constructor
                · simpa only [LostSalesModel.orderSet, Set.mem_ofPred_eq, DemandData.demandSet,
                    hdlo, hdhi, Set.Icc_self, Set.mem_singleton_iff, last, LostSalesModel.sLast, and_true] using hU
                · rw [hG (M.f n) s U (le_trans (last_nonneg s hs) hU), hval, hstep n s hs]
            refine ⟨heq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro n
              refine ⟨real_domain L L, ?_⟩
              intro u hu v hv α hα
              have h := (hgood n).2.2 u hu v hv α hα
              have hm : (u + α • (1 : Fin L → ℝ)) ⊓ v = mn u v α := by ext i; simp [mn]
              have hM : u ⊔ (v - α • (1 : Fin L → ℝ)) = mx u v α := by ext i; simp [mx]
              change -M.f n ((u + α • 1) ⊓ v) + -M.f n (u ⊔ (v - α • 1)) ≤ -M.f n u + -M.f n v
              rw [hm, hM]
              linarith
            · intro n ε
              refine ⟨real_domain _ _, ?_⟩
              intro u hu v hv α hα
              have h := hglc n _ _ (prefix_valid u hu).1 (prefix_valid v hv).1
                (u ⟨L, by omega⟩) (v ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) (v ⟨L + 1, by omega⟩) ε α
                (prefix_valid u hu).2 (prefix_valid v hv).2 hα
              simp only [hg] at h
              simpa [LostSalesModel.gJoint, mn, mx, neg_add, add_comm, add_left_comm, add_assoc] using neg_le_neg h
            · intro n ε
              refine ⟨real_domain _ _, ?_⟩
              intro u hu v hv α hα
              have h := hplc n _ _ (prefix_valid u hu).1 (prefix_valid v hv).1
                (u ⟨L, by omega⟩) (v ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) (v ⟨L + 1, by omega⟩)
                (u ⟨L + 2, by omega⟩) (v ⟨L + 2, by omega⟩) ε α
                (prefix_valid u hu).2 (prefix_valid v hv).2 hα
              simp only [hp] at h
              simpa [LostSalesModel.phiJoint, mn, mx, neg_add, add_comm, add_left_comm, add_assoc] using neg_le_neg h
            · intro n s t S D T E hs ht hst ha hb
              have hA := horder n s hs S D ha
              have hB := horder n t ht T E hb
              have h := order_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) t s ht hs T S 0 hB.2.1 hA.2.1 le_rfl
                (fun i => by simpa using hst i) hB.2.2.1 hA.2.2.1 hB.2.2.2
              exact ⟨by simpa using h, by simp [hA.1, hB.1], by simp [hA.1, hB.1]⟩
            · intro n s ω S D T E hs hω ha hb
              have ht : s + ω • (1 : Fin L → ℝ) ∈ dom L L := by
                constructor
                · intro i j hij hj
                  simpa [add_comm] using add_le_add_right (hs.1 i j hij hj) ω
                · intro i hi
                  simpa using add_nonneg (hs.2 i hi) hω
              have hA := horder n s hs S D ha
              have hB := horder n _ ht T E hb
              have h := order_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) s _ hs ht S T ω hA.2.1 hB.2.1 hω
                (fun i => by simp) hA.2.2.1 hB.2.2.1 hA.2.2.2
              exact ⟨h, by simp [hA.1, hB.1, hω]⟩
            · intro n ε s t S T d e a b hs hS ht hT hst hST hde ha hb
              have hA : IsGreatest {z | z ∈ Set.Icc (max (first t T) (e + ε)) (max T (e + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) t T e z ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) t T e ε} b := by
                simpa only [hp, hg, first, LostSalesModel.IsLargestOptDepletion,
                  LostSalesModel.depletionSet, LostSalesModel.sFirst] using hb
              have hB : a ∈ Set.Icc (max (first s S) (d + ε)) (max S (d + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d a ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d ε := by
                simpa only [Set.mem_ofPred_eq, hp, hg, first, LostSalesModel.depletionSet, LostSalesModel.sFirst] using ha.1
              have h := depletion_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) t s ht hs T S e d b a ε 0 hT hS le_rfl
                (fun i => by simpa using hst i) (by simpa using hST) (by simpa using hde) hA hB
              simpa using h
            · intro n ε s S d ω a b hs hS hω ha hb
              have ht : s + ω • (1 : Fin L → ℝ) ∈ dom L L := by
                constructor
                · intro i j hij hj
                  simpa [add_comm] using add_le_add_right (hs.1 i j hij hj) ω
                · intro i hi
                  simpa using add_nonneg (hs.2 i hi) hω
              have hT : last (s + ω • (1 : Fin L → ℝ)) ≤ S + ω := by
                by_cases hL : 0 < L
                · have hS' : s ⟨L - 1, by omega⟩ ≤ S := by
                    simpa only [LostSalesModel.sLast, dif_pos hL] using hS
                  simpa [last, hL, add_comm] using add_le_add_right hS' ω
                · have hS' : 0 ≤ S := by simpa only [LostSalesModel.sLast, dif_neg hL] using hS
                  simpa only [last, dif_neg hL] using add_nonneg hS' hω
              have hA : IsGreatest {z | z ∈ Set.Icc (max (first s S) (d + ε)) (max S (d + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d z ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d ε} a := by
                simpa only [hp, hg, first, LostSalesModel.IsLargestOptDepletion,
                  LostSalesModel.depletionSet, LostSalesModel.sFirst] using ha
              have hB : b ∈ Set.Icc (max (first (s + ω • (1 : Fin L → ℝ)) (S + ω)) (d + ω + ε)) (max (S + ω) (d + ω + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) (s + ω • 1) (S + ω) (d + ω) b ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) (s + ω • 1) (S + ω) (d + ω) ε := by
                simpa only [Set.mem_ofPred_eq, hp, hg, first, LostSalesModel.depletionSet, LostSalesModel.sFirst] using hb.1
              exact depletion_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) s _ hs ht S (S + ω) d (d + ω) a b ε ω hS hT hω
                (fun i => by simp) le_rfl le_rfl hA hB
          ·
            intro L M hC1 hC2
            let r : ℤ →+ ℝ := Int.castAddHom ℝ
            have hr : StrictMono r := Int.cast_strictMono
            let κ : ℝ := if L = 0 then 0 else M.γ * M.c
            have hκ : 0 ≤ κ := by
              dsimp [κ]; split_ifs
              · exact le_rfl
              · exact mul_nonneg M.γ_nonneg M.c_nonneg
            have hκc : κ ≤ M.c := by
              dsimp [κ]; split_ifs
              · exact M.c_nonneg
              · simpa using mul_le_mul_of_nonneg_right M.γ_le_one M.c_nonneg
            have hk : κ ≤ M.hp + M.hm := by
              dsimp [κ]; split_ifs
              · linarith [M.hp_nonneg, M.hm_nonneg]
              · exact M.cost_condition
            have hp : ∀ (F : (Fin L → ℤ) → ℝ) s S d a ε,
                pp r M.c M.hp M.hm M.θ M.γ κ F s S d a ε = M.phi F s S d a ε := by
              intro F s S d a ε
              exact pp_original r hr M.c M.hp M.hm M.θ M.γ F s S d a ε
            have hg : ∀ (F : (Fin L → ℤ) → ℝ) s S d ε,
                gg r M.c M.hp M.hm M.θ M.γ κ F s S d ε = M.g F s S d ε := by
              intros
              simp only [gg, hp, first, IntegerLostSalesModel.g, IntegerLostSalesModel.depletionSet, IntegerLostSalesModel.sFirst]
            have heq := integer_demand_range_singleton M.toIntegerDemandData hC2
            have hz := boundary_zero M.toIntegerDemandData.toDemandData (M.lower : ℝ)
              (by simpa only [← M.lower_eq] using M.demand_nonneg) (fun ht => by
                have h := hC2 M.lower ⟨le_rfl, le_of_eq heq⟩ 0 le_rfl (by simpa only [Int.cast_zero] using ht)
                exact ⟨by simpa only [Int.cast_zero] using h.1, by simpa only [Int.cast_zero] using h.2.2⟩)
            have hlower : M.lower = 0 := by exact_mod_cast hz.1
            have hupper : M.upper = 0 := by rw [← heq]; exact hlower
            haveI : MeasureTheory.IsProbabilityMeasure M.μ := M.isProb
            have hG (F : (Fin L → ℤ) → ℝ) (s : Fin L → ℤ) (S : ℤ) (hS : 0 ≤ S) :
                M.G F s S 0 = gg r M.c M.hp M.hm M.θ M.γ κ F s S 0 0 := by
              have hi : (∫ ε, min ε (S : ℝ) ∂M.μ) = 0 := by
                calc
                  _ = ∫ _, (0 : ℝ) ∂M.μ := MeasureTheory.integral_congr_ae (by
                    filter_upwards [hz.2] with ε hε
                    simp [hε, show (0 : ℝ) ≤ (S : ℝ) by exact_mod_cast hS])
                  _ = 0 := by simp
              have hj : (∫ ε : ℝ, M.g F s S 0 (Int.floor ε) ∂M.μ) = M.g F s S 0 0 := by
                calc
                  _ = ∫ _, M.g F s S 0 0 ∂M.μ := MeasureTheory.integral_congr_ae (by
                    filter_upwards [hz.2] with ε hε
                    simp only [hε, Int.floor_zero])
                  _ = _ := by simp
              simp only [IntegerLostSalesModel.G, IntegerDemandData.revenue, DemandData.revenue, Int.cast_zero, zero_add, hi, hj, mul_zero, zero_add, hg]
            have hstep (n : ℕ) (s : Fin L → ℤ) (hs : s ∈ dom L L) :
                M.f (n + 1) s = vv r M.c M.hp M.hm M.θ M.γ κ (M.f n) s := by
              rw [IntegerLostSalesModel.f]
              change sSup _ = sSup _
              congr 1
              ext z
              constructor
              · rintro ⟨⟨S, D⟩, hSD, rfl⟩
                have hSD' : last s ≤ S ∧ D = 0 := by
                  simpa only [IntegerLostSalesModel.orderSet, Set.mem_ofPred_eq, IntegerDemandData.demandSet,
                    hlower, hupper, Set.Icc_self, Set.mem_singleton_iff, last, IntegerLostSalesModel.sLast] using hSD
                rcases hSD' with ⟨hS, rfl⟩
                exact ⟨S, hS, (hG (M.f n) s S (le_trans (last_nonneg s hs) hS)).symm⟩
              · rintro ⟨S, hS, rfl⟩
                change last s ≤ S at hS
                refine ⟨(S, 0), ?_, hG (M.f n) s S (le_trans (last_nonneg s hs) hS)⟩
                simpa only [IntegerLostSalesModel.orderSet, Set.mem_ofPred_eq, IntegerDemandData.demandSet,
                  hlower, hupper, Set.Icc_self, Set.mem_singleton_iff, last, IntegerLostSalesModel.sLast, and_true] using hS
            have hgood := engine r hr M.c M.hp M.hm M.θ M.γ κ M.c_nonneg M.hp_nonneg M.hm_nonneg
              M.θ_nonneg M.γ_nonneg hκ hκc hk M.f (by intro s; rfl) hstep
            have hglc (n : ℕ) := gg_lc r hr M.c M.hp M.hm M.θ M.γ κ
              M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
              (M.f n) (hgood n).1 (hgood n).2.2 (hgood n).2.1
            have hplc (n : ℕ) := pp_lc r hr M.c M.hp M.hm M.θ M.γ κ M.γ_nonneg hk
              (M.f n) (hgood n).2.2 (hgood n).2.1
            have horder (n : ℕ) (s : Fin L → ℤ) (hs : s ∈ dom L L) (S D : ℤ)
                (h : M.IsLargestOptOrder n s S D) :
                D = 0 ∧ last s ≤ S ∧
                gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S 0 0 = vv r M.c M.hp M.hm M.θ M.γ κ (M.f n) s ∧
                ∀ U, last s ≤ U →
                  gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s U 0 0 = vv r M.c M.hp M.hm M.θ M.γ κ (M.f n) s → U ≤ S := by
              have hf : last s ≤ S ∧ D = 0 := by
                simpa only [IntegerLostSalesModel.orderSet, Set.mem_ofPred_eq, IntegerDemandData.demandSet,
                  hlower, hupper, Set.Icc_self, Set.mem_singleton_iff, last, IntegerLostSalesModel.sLast] using h.1.1
              refine ⟨hf.2, hf.1, ?_, ?_⟩
              · rw [← hG (M.f n) s S (le_trans (last_nonneg s hs) hf.1), ← hf.2, ← hstep n s hs]
                exact h.1.2
              · intro U hU hval
                apply (h.2 U 0 ?_).1
                constructor
                · simpa only [IntegerLostSalesModel.orderSet, Set.mem_ofPred_eq, IntegerDemandData.demandSet,
                    hlower, hupper, Set.Icc_self, Set.mem_singleton_iff, last, IntegerLostSalesModel.sLast, and_true] using hU
                · rw [hG (M.f n) s U (le_trans (last_nonneg s hs) hU), hval, hstep n s hs]
            refine ⟨heq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro n
              refine ⟨int_domain L L, ?_⟩
              intro u hu v hv α hα
              have h := (hgood n).2.2 u hu v hv α hα
              have hm : (u + α • (1 : Fin L → ℤ)) ⊓ v = mn u v α := by ext i; simp [mn]
              have hM : u ⊔ (v - α • (1 : Fin L → ℤ)) = mx u v α := by ext i; simp [mx]
              change -M.f n ((u + α • 1) ⊓ v) + -M.f n (u ⊔ (v - α • 1)) ≤ -M.f n u + -M.f n v
              rw [hm, hM]
              linarith
            · intro n ε
              refine ⟨int_domain _ _, ?_⟩
              intro u hu v hv α hα
              have h := hglc n _ _ (prefix_valid u hu).1 (prefix_valid v hv).1
                (u ⟨L, by omega⟩) (v ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) (v ⟨L + 1, by omega⟩) ε α
                (prefix_valid u hu).2 (prefix_valid v hv).2 hα
              simp only [hg] at h
              simpa [IntegerLostSalesModel.gJoint, mn, mx, neg_add, add_comm, add_left_comm, add_assoc] using neg_le_neg h
            · intro n ε
              refine ⟨int_domain _ _, ?_⟩
              intro u hu v hv α hα
              have h := hplc n _ _ (prefix_valid u hu).1 (prefix_valid v hv).1
                (u ⟨L, by omega⟩) (v ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) (v ⟨L + 1, by omega⟩)
                (u ⟨L + 2, by omega⟩) (v ⟨L + 2, by omega⟩) ε α
                (prefix_valid u hu).2 (prefix_valid v hv).2 hα
              simp only [hp] at h
              simpa [IntegerLostSalesModel.phiJoint, mn, mx, neg_add, add_comm, add_left_comm, add_assoc] using neg_le_neg h
            · intro n s t S D T E hs ht hst ha hb
              have hA := horder n s hs S D ha
              have hB := horder n t ht T E hb
              have h := order_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) t s ht hs T S 0 hB.2.1 hA.2.1 le_rfl
                (fun i => by simpa using hst i) hB.2.2.1 hA.2.2.1 hB.2.2.2
              exact ⟨by simpa using h, by simp [hA.1, hB.1], by simp [hA.1, hB.1]⟩
            · intro n s ω S D T E hs hω ha hb
              have ht : s + ω • (1 : Fin L → ℤ) ∈ dom L L := by
                constructor
                · intro i j hij hj
                  simpa [add_comm] using add_le_add_right (hs.1 i j hij hj) ω
                · intro i hi
                  simpa using add_nonneg (hs.2 i hi) hω
              have hA := horder n s hs S D ha
              have hB := horder n _ ht T E hb
              have h := order_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) s _ hs ht S T ω hA.2.1 hB.2.1 hω
                (fun i => by simp) hA.2.2.1 hB.2.2.1 hA.2.2.2
              exact ⟨h, by simp [hA.1, hB.1, hω]⟩
            · intro n ε s t S T d e a b hs hS ht hT hst hST hde ha hb
              have hA : IsGreatest {z | z ∈ Set.Icc (max (first t T) (e + ε)) (max T (e + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) t T e z ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) t T e ε} b := by
                simpa only [hp, hg, first, IntegerLostSalesModel.IsLargestOptDepletion,
                  IntegerLostSalesModel.depletionSet, IntegerLostSalesModel.sFirst] using hb
              have hB : a ∈ Set.Icc (max (first s S) (d + ε)) (max S (d + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d a ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d ε := by
                simpa only [Set.mem_ofPred_eq, hp, hg, first, IntegerLostSalesModel.depletionSet, IntegerLostSalesModel.sFirst] using ha.1
              have h := depletion_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) t s ht hs T S e d b a ε 0 hT hS le_rfl
                (fun i => by simpa using hst i) (by simpa using hST) (by simpa using hde) hA hB
              simpa using h
            · intro n ε s S d ω a b hs hS hω ha hb
              have ht : s + ω • (1 : Fin L → ℤ) ∈ dom L L := by
                constructor
                · intro i j hij hj
                  simpa [add_comm] using add_le_add_right (hs.1 i j hij hj) ω
                · intro i hi
                  simpa using add_nonneg (hs.2 i hi) hω
              have hT : last (s + ω • (1 : Fin L → ℤ)) ≤ S + ω := by
                by_cases hL : 0 < L
                · have hS' : s ⟨L - 1, by omega⟩ ≤ S := by
                    simpa only [IntegerLostSalesModel.sLast, dif_pos hL] using hS
                  simpa [last, hL, add_comm] using add_le_add_right hS' ω
                · have hS' : 0 ≤ S := by simpa only [IntegerLostSalesModel.sLast, dif_neg hL] using hS
                  simpa only [last, dif_neg hL] using add_nonneg hS' hω
              have hA : IsGreatest {z | z ∈ Set.Icc (max (first s S) (d + ε)) (max S (d + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d z ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) s S d ε} a := by
                simpa only [hp, hg, first, IntegerLostSalesModel.IsLargestOptDepletion,
                  IntegerLostSalesModel.depletionSet, IntegerLostSalesModel.sFirst] using ha
              have hB : b ∈ Set.Icc (max (first (s + ω • (1 : Fin L → ℤ)) (S + ω)) (d + ω + ε)) (max (S + ω) (d + ω + ε)) ∧
                  pp r M.c M.hp M.hm M.θ M.γ κ (M.f n) (s + ω • 1) (S + ω) (d + ω) b ε =
                    gg r M.c M.hp M.hm M.θ M.γ κ (M.f n) (s + ω • 1) (S + ω) (d + ω) ε := by
                simpa only [Set.mem_ofPred_eq, hp, hg, first, IntegerLostSalesModel.depletionSet, IntegerLostSalesModel.sFirst] using hb.1
              exact depletion_exchange r hr M.c M.hp M.hm M.θ M.γ κ
                M.c_nonneg M.hp_nonneg M.hm_nonneg M.θ_nonneg M.γ_nonneg hκ hκc hk
                (M.f n) (hgood n) s _ hs ht S (S + ω) d (d + ω) a b ε ω hS hT hω
                (fun i => by simp) le_rfl le_rfl hA hB
