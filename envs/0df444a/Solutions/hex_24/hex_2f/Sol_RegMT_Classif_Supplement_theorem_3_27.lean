-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_3_27
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:30:36.957932+00:00
-- url     : https://prove2.me/submissions/d934e325-19d2-4bec-b0e3-ea799a20c7a0

import Mathlib
import Definitions.hex_4e.hex_18.Def_RegMT_Classif_Supplement_Kernels

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] (R : RKHSData (Set.univ : Set V) H)
    {N : ℕ} (hN : 0 < N) (x : Fin N → (Set.univ : Set V)) (y : Fin N → Bool)
    (L : ℝ → ℝ) (hconvex : ConvexOn ℝ Set.univ L) (hnonneg : ∀ t, 0 ≤ L t)
    (hlip : ∃ K, LipschitzWith K L) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) :
    (⨅ h : H, liftedClass (fun i => R.feature (x i)) y (fun s t => L (DRLogReg.Reformulation.sgn t * s)) κ ρ h) =
      kernelClassValue (gram R x) y L κ ρ ∧
    (0 < ρ → ∃ q : (Fin N → ℝ) × (ℝ × (Fin N → ℝ)), kernelClassFeasible (gram R x) y L κ q ∧
      kernelClassObjective ρ q = kernelClassValue (gram R x) y L κ ρ) ∧
    (∀ q : (Fin N → ℝ) × (ℝ × (Fin N → ℝ)), kernelClassFeasible (gram R x) y L κ q →
      kernelClassObjective ρ q = kernelClassValue (gram R x) y L κ ρ →
      liftedClass (fun i => R.feature (x i)) y (fun s t => L (DRLogReg.Reformulation.sgn t * s)) κ ρ
        (kernelHyp R x q.1) =
          (⨅ h : H, liftedClass (fun i => R.feature (x i)) y (fun s t => L (DRLogReg.Reformulation.sgn t * s)) κ ρ h) ∧
      ∀ t : (Set.univ : Set V), R.eval (kernelHyp R x q.1) t = ∑ i, q.1 i * R.kernel t (x i)) := by
        classical
        set u : Fin N → H := fun i => R.feature (x i) with hu
        set ℓ : ℝ → Bool → ℝ := fun s t => L (DRLogReg.Reformulation.sgn t * s) with hℓ
        set Lm : ℝ := (WassersteinDRO.Duality.lipschitzModulus L).toReal with hLm
        set a : H → Fin N → ℝ := fun h i => DRLogReg.Reformulation.sgn (y i) * inner ℝ h (u i) with ha
        set φ : H → ℝ → ℝ := fun h lam =>
          lam * ρ + (N : ℝ)⁻¹ * ∑ i, max (L (a h i)) (L (-(a h i)) - κ * lam) with hφ
        -- kernel identities
        have hinner : ∀ (β : Fin N → ℝ) i, inner ℝ (kernelHyp R x β) (u i) = ∑ j, gram R x i j * β j := by
          intro β i
          simp only [kernelHyp, sum_inner, inner_smul_left, gram, R.rkhs.1, hu]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [real_inner_comm, mul_comm]
        have hnorm : ∀ β : Fin N → ℝ, Real.sqrt (kernelQuadratic (gram R x) β) = ‖kernelHyp R x β‖ := by
          intro β
          have : kernelQuadratic (gram R x) β = ‖kernelHyp R x β‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]
            conv_rhs => rw [kernelHyp, sum_inner]
            simp only [kernelQuadratic, inner_smul_left, conj_trivial]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := hinner β i
            rw [real_inner_comm, ← kernelHyp, this, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [this, Real.sqrt_sq (norm_nonneg _)]
        have hLmnn : 0 ≤ Lm := ENNReal.toReal_nonneg
        obtain ⟨K0, hK0⟩ := hlip
        have hmodfin : WassersteinDRO.Duality.lipschitzModulus L ≠ ⊤ := by
          refine ne_top_of_le_ne_top (b := ((K0 : NNReal) : ℝ≥0∞)) ENNReal.coe_ne_top ?_
          refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
          have hpos : 0 < ‖s - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hst)
          have := hK0.dist_le_mul s t
          rw [Real.dist_eq, Real.dist_eq] at this
          rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
            div_le_iff₀ hpos, Real.norm_eq_abs]
          exact this
        have hLL : ∀ s t, |L s - L t| ≤ Lm * |s - t| := by
          intro s t
          by_cases hst : s = t
          · simp [hst]
          have hpos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
          have h1 : ENNReal.ofReal (|L s - L t| / ‖s - t‖) ≤ WassersteinDRO.Duality.lipschitzModulus L :=
            le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))
          rw [ENNReal.ofReal_le_iff_le_toReal hmodfin, Real.norm_eq_abs, div_le_iff₀ hpos] at h1
          exact h1
        -- weak duality
        have weak : ∀ (h : H) (lam : ℝ) (s : Fin N → ℝ), Lm * ‖h‖ ≤ lam →
            (∀ i, L (a h i) ≤ s i) → (∀ i, L (-(a h i)) - κ * lam ≤ s i) →
            liftedClass u y ℓ κ ρ h ≤ ENNReal.ofReal (lam * ρ + (N : ℝ)⁻¹ * ∑ i, s i) := by
          intro h lam s hlam hs1 hs2
          have hlam0 : 0 ≤ lam := (mul_nonneg hLmnn (norm_nonneg h)).trans hlam
          have hs0 : ∀ i, 0 ≤ s i := fun i => (hnonneg _).trans (hs1 i)
          have hpt : ∀ j (z : H) (t : Bool), L (DRLogReg.Reformulation.sgn t * inner ℝ h z) ≤
              s j + lam * DRLogReg.Reformulation.featureLabelDist κ (z, t) (u j, y j) := by
            intro j z t
            have hsg : |DRLogReg.Reformulation.sgn t| = 1 := by
              cases t <;> simp [DRLogReg.Reformulation.sgn]
            have h1 : L (DRLogReg.Reformulation.sgn t * inner ℝ h z) ≤
                L (DRLogReg.Reformulation.sgn t * inner ℝ h (u j)) + Lm * (‖h‖ * ‖z - u j‖) := by
              have := hLL (DRLogReg.Reformulation.sgn t * inner ℝ h z)
                (DRLogReg.Reformulation.sgn t * inner ℝ h (u j))
              have h2 : |DRLogReg.Reformulation.sgn t * inner ℝ h z -
                  DRLogReg.Reformulation.sgn t * inner ℝ h (u j)| ≤ ‖h‖ * ‖z - u j‖ := by
                rw [← mul_sub, abs_mul, hsg, one_mul, ← inner_sub_right]
                exact abs_real_inner_le_norm _ _
              have h3 := mul_le_mul_of_nonneg_left h2 hLmnn
              linarith [le_abs_self (L (DRLogReg.Reformulation.sgn t * inner ℝ h z) -
                L (DRLogReg.Reformulation.sgn t * inner ℝ h (u j)))]
            have h4 : L (DRLogReg.Reformulation.sgn t * inner ℝ h (u j)) ≤
                s j + κ * lam * (|DRLogReg.Reformulation.sgn t - DRLogReg.Reformulation.sgn (y j)| / 2) := by
              have e1 := hs1 j
              have e2 := hs2 j
              simp only [ha] at e1 e2
              cases hy : y j <;> cases t <;> simp only [hy] at e1 e2 <;>
                simp [DRLogReg.Reformulation.sgn] at e1 e2 ⊢ <;> norm_num <;> linarith
            have h5 : Lm * (‖h‖ * ‖z - u j‖) ≤ lam * ‖z - u j‖ := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
            have e : lam * DRLogReg.Reformulation.featureLabelDist κ (z, t) (u j, y j) =
                lam * ‖z - u j‖ + κ * lam *
                  (|DRLogReg.Reformulation.sgn t - DRLogReg.Reformulation.sgn (y j)| / 2) := by
              simp only [DRLogReg.Reformulation.featureLabelDist]; ring
            linarith
          simp only [liftedClass, classRisk]
          refine iSup₂_le fun Q hQ => iSup_le fun _ => ?_
          obtain ⟨hQprob, hW⟩ := hQ
          set P := DRLogReg.Reformulation.empirical u y with hP
          set f : H × Bool → ℝ := fun z => ℓ (inner ℝ h z.1) z.2 with hf
          set A : ℝ≥0∞ := ENNReal.ofReal ((N:ℝ)⁻¹ * ∑ i, s i) with hA
          set d : (H × Bool) × (H × Bool) → ℝ≥0∞ :=
            fun p => ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ p.1 p.2) with hd
          have hfm : Measurable fun z : H × Bool => ENNReal.ofReal (f z) := by
            have hLc : Continuous L := hK0.continuous
            have hin : Measurable fun z : H × Bool => inner ℝ h z.1 :=
              (continuous_const.inner continuous_id).measurable.comp measurable_fst
            have hsg : Measurable fun z : H × Bool => DRLogReg.Reformulation.sgn z.2 :=
              (measurable_of_countable DRLogReg.Reformulation.sgn).comp measurable_snd
            exact ENNReal.measurable_ofReal.comp (hLc.measurable.comp (hsg.mul hin))
          let g : H × Bool → ℝ≥0∞ := fun z' => ⨅ j, if z' = (u j, y j) then ENNReal.ofReal (s j) else ⊤
          have hgm : Measurable g := by
            refine Measurable.iInf fun j => ?_
            exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
          have hgP : ∫⁻ z, g z ∂P ≤ A := by
            simp only [hP, DRLogReg.Reformulation.empirical, MeasureTheory.lintegral_smul_measure,
              MeasureTheory.lintegral_finset_sum_measure, MeasureTheory.lintegral_dirac' _ hgm]
            rw [hA, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
              ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun i _ => hs0 i)]
            rw [smul_eq_mul]
            gcongr with i
            exact (iInf_le _ i).trans (by simp)
          have hcoup : ∀ π : MeasureTheory.Measure ((H × Bool) × (H × Bool)), MeasureTheory.IsProbabilityMeasure π →
              π.map Prod.fst = Q → π.map Prod.snd = P →
              ∫⁻ z, ENNReal.ofReal (f z) ∂Q ≤ A + ENNReal.ofReal lam * ∫⁻ p, d p ∂π := by
            intro π _ h1 h2
            rw [← h1, MeasureTheory.lintegral_map hfm measurable_fst]
            calc ∫⁻ p, ENNReal.ofReal (f p.1) ∂π ≤ ∫⁻ p, (g p.2 + ENNReal.ofReal lam * d p) ∂π := by
                  refine MeasureTheory.lintegral_mono fun p => ?_
                  obtain ⟨⟨z, t⟩, z'⟩ := p
                  simp only [g]
                  rw [ENNReal.iInf_add]
                  refine le_iInf fun j => ?_
                  split_ifs with hz
                  · subst hz
                    rw [hd, ← ENNReal.ofReal_mul hlam0, ← ENNReal.ofReal_add (hs0 j)
                      (mul_nonneg hlam0 (by unfold DRLogReg.Reformulation.featureLabelDist; positivity))]
                    exact ENNReal.ofReal_le_ofReal (hpt j z t)
                  · simp
              _ = ∫⁻ p, g p.2 ∂π + ENNReal.ofReal lam * ∫⁻ p, d p ∂π := by
                  have e := MeasureTheory.lintegral_add_left (μ := π)
                    (hgm.comp (measurable_snd (α := H × Bool) (β := H × Bool))) (fun p => ENNReal.ofReal lam * d p)
                  simp only [Function.comp] at e
                  rw [e, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              _ ≤ A + ENNReal.ofReal lam * ∫⁻ p, d p ∂π := by
                  gcongr
                  rw [← MeasureTheory.lintegral_map hgm measurable_snd, h2]; exact hgP
          have hex : ∀ r, DRLogReg.Reformulation.wasserstein κ Q P < r →
              ∃ π : MeasureTheory.Measure ((H × Bool) × (H × Bool)), MeasureTheory.IsProbabilityMeasure π ∧
                π.map Prod.fst = Q ∧ π.map Prod.snd = P ∧ ∫⁻ p, d p ∂π < r := by
            intro r hr
            simp only [DRLogReg.Reformulation.wasserstein, iInf_lt_iff] at hr
            obtain ⟨π, h1, h2, h3, h4⟩ := hr
            exact ⟨π, h1, h2, h3, h4⟩
          have hWfin : DRLogReg.Reformulation.wasserstein κ Q P < ⊤ := lt_of_le_of_lt hW ENNReal.ofReal_lt_top
          have hAfin : A ≠ ⊤ := ENNReal.ofReal_ne_top
          have key : ∫⁻ z, ENNReal.ofReal (f z) ∂Q ≤ A + ENNReal.ofReal lam * ENNReal.ofReal ρ := by
            rcases eq_or_lt_of_le hlam0 with h0 | hpos
            · obtain ⟨π, h1, h2, h3, -⟩ := hex ⊤ hWfin
              have := hcoup π h1 h2 h3
              rw [← h0, ENNReal.ofReal_zero, zero_mul, add_zero] at this
              rw [← h0, ENNReal.ofReal_zero, zero_mul, add_zero]; exact this
            · by_contra hlt
              push_neg at hlt
              have hc0 : ENNReal.ofReal lam ≠ 0 := by simpa using hpos
              have hlt2 : ENNReal.ofReal lam * ENNReal.ofReal ρ < ∫⁻ z, ENNReal.ofReal (f z) ∂Q - A :=
                lt_tsub_iff_left.2 hlt
              have hlt3 : ENNReal.ofReal ρ < (∫⁻ z, ENNReal.ofReal (f z) ∂Q - A) / ENNReal.ofReal lam := by
                rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
                exact hlt2
              obtain ⟨π, h1, h2, h3, h4⟩ := hex _ (lt_of_le_of_lt hW hlt3)
              have h5 := hcoup π h1 h2 h3
              rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm] at h4
              have h6 := lt_tsub_iff_left.1 h4
              exact absurd h5 (not_le.2 h6)
          calc expected Q (fun z => ℓ (inner ℝ h z.1) z.2) = ∫⁻ z, ENNReal.ofReal (f z) ∂Q := rfl
            _ ≤ A + ENNReal.ofReal lam * ENNReal.ofReal ρ := key
            _ = ENNReal.ofReal (lam * ρ + (N : ℝ)⁻¹ * ∑ i, s i) := by
              rw [hA, ← ENNReal.ofReal_mul hlam0, ← ENNReal.ofReal_add (by
                have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hs0 i); positivity)
                (mul_nonneg hlam0 hρ), add_comm]
        -- strong duality lower bound
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        -- LP duality for the finite knapsack
        have lp : ∀ h : H, ∃ lam, Lm * ‖h‖ ≤ lam ∧ ∃ p : Fin N → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
            0 ≤ ρ - κ * (N : ℝ)⁻¹ * ∑ i, p i ∧
            φ h lam ≤ (N : ℝ)⁻¹ * ∑ i, ((1 - p i) * L (a h i) + p i * L (-(a h i))) +
              Lm * ‖h‖ * (ρ - κ * (N : ℝ)⁻¹ * ∑ i, p i) := by
          intro h
          set c := Lm * ‖h‖ with hc
          set gap : ℝ → Fin N → ℝ := fun lam i => L (-(a h i)) - κ * lam - L (a h i) with hgap
          have hId : ∀ lam (p : Fin N → ℝ), (∀ i, 0 < gap lam i → p i = 1) → (∀ i, gap lam i < 0 → p i = 0) →
              φ h lam = (N : ℝ)⁻¹ * ∑ i, ((1 - p i) * L (a h i) + p i * L (-(a h i))) +
                lam * (ρ - κ * (N : ℝ)⁻¹ * ∑ i, p i) := by
            intro lam p h1 h2
            have hterm : ∀ i, max (L (a h i)) (L (-(a h i)) - κ * lam) =
                ((1 - p i) * L (a h i) + p i * L (-(a h i))) - κ * lam * p i := by
              intro i
              rcases lt_trichotomy (gap lam i) 0 with hg | hg | hg
              · rw [h2 i hg]; simp only [hgap] at hg; rw [max_eq_left (by linarith)]; ring
              · simp only [hgap] at hg; rw [max_eq_left (by linarith)]
                have : L (-(a h i)) - κ * lam = L (a h i) := by linarith
                linear_combination (-p i) * this
              · rw [h1 i hg]; simp only [hgap] at hg; rw [max_eq_right (by linarith)]; ring
            simp only [hφ, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
            ring
          set Λ := c + (∑ i, L (-(a h i))) / κ with hΛ
          have hsum0 : 0 ≤ ∑ i, L (-(a h i)) := Finset.sum_nonneg fun i _ => hnonneg _
          have hcΛ : c ≤ Λ := by have := div_nonneg hsum0 hκ.le; linarith
          have hcont : Continuous (φ h) := by
            simp only [hφ]; fun_prop
          obtain ⟨l0, hl0, hmin⟩ := (isCompact_Icc (a := c) (b := Λ)).exists_isMinOn
            (Set.nonempty_Icc.2 hcΛ) hcont.continuousOn
          have hbig : ∀ μ, Λ ≤ μ → ∀ i, max (L (a h i)) (L (-(a h i)) - κ * μ) = L (a h i) := by
            intro μ hμ i
            refine max_eq_left ?_
            have h1 : L (-(a h i)) ≤ ∑ j, L (-(a h j)) :=
              Finset.single_le_sum (f := fun j => L (-(a h j))) (fun j _ => hnonneg _) (Finset.mem_univ i)
            have h2 : ∑ j, L (-(a h j)) ≤ κ * μ := by
              have hc0 : 0 ≤ c := mul_nonneg hLmnn (norm_nonneg _)
              have : κ * Λ = κ * c + ∑ j, L (-(a h j)) := by
                rw [hΛ, mul_add, mul_div_cancel₀ _ hκ.ne']
              linarith only [mul_le_mul_of_nonneg_left hμ hκ.le, this, mul_nonneg hκ.le hc0]
            linarith [hnonneg (a h i)]
          have hglob : ∀ μ, c ≤ μ → φ h l0 ≤ φ h μ := by
            intro μ hμ
            by_cases hμΛ : μ ≤ Λ
            · exact hmin ⟨hμ, hμΛ⟩
            · push_neg at hμΛ
              refine (hmin ⟨hcΛ, le_rfl⟩).trans ?_
              simp only [hφ, hbig μ hμΛ.le, hbig Λ le_rfl]
              linarith only [mul_le_mul_of_nonneg_right hμΛ.le hρ]
          set n1 : ℝ := ∑ i, if 0 < gap l0 i then (1 : ℝ) else 0 with hn1
          set nT : ℝ := ∑ i, if gap l0 i = 0 then (1 : ℝ) else 0 with hnT
          have hn1nn : 0 ≤ n1 := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          have hnTnn : 0 ≤ nT := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          -- right derivative
          have hR : κ * n1 ≤ ρ * N := by
            have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ ∧ ∀ i, 0 < gap l0 i → κ * δ ≤ gap l0 i := by
              refine Filter.Eventually.and eventually_mem_nhdsWithin ?_
              refine Filter.eventually_all.2 fun i => ?_
              by_cases hg : 0 < gap l0 i
              · have : Filter.Tendsto (fun δ : ℝ => κ * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                  have h0 : Filter.Tendsto (fun δ : ℝ => κ * δ) (nhds 0) (nhds (κ * 0)) :=
                    (continuous_mul_left κ).tendsto 0
                  rw [mul_zero] at h0
                  exact h0.mono_left nhdsWithin_le_nhds
                filter_upwards [this.eventually (gt_mem_nhds hg)] with δ hδ
                exact fun _ => hδ.le
              · exact Filter.Eventually.of_forall fun δ hh => absurd hh hg
            obtain ⟨δ, hδ0, hδ⟩ := hev.exists
            have hle := hglob (l0 + δ) (by linarith [hl0.1])
            have hterm : ∀ i, max (L (a h i)) (L (-(a h i)) - κ * (l0 + δ)) =
                max (L (a h i)) (L (-(a h i)) - κ * l0) - κ * δ * (if 0 < gap l0 i then 1 else 0) := by
              intro i
              split_ifs with hg
              · have := hδ i hg; simp only [hgap] at this hg
                rw [max_eq_right (by linarith only [this]), max_eq_right (by linarith only [hg])]; ring
              · push_neg at hg; simp only [hgap] at hg
                rw [max_eq_left (by linarith only [hg, mul_pos hκ hδ0]), max_eq_left (by linarith only [hg])]; ring
            simp only [hφ, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hle
            rw [← hn1] at hle
            have : 0 ≤ δ * (ρ - (N : ℝ)⁻¹ * (κ * n1)) := by linarith only [hle]
            have h2 : 0 ≤ ρ - (N : ℝ)⁻¹ * (κ * n1) := (mul_nonneg_iff_of_pos_left hδ0).1 this
            have h3 : (N : ℝ)⁻¹ * (κ * n1) ≤ ρ := by linarith only [h2]
            rw [inv_mul_le_iff₀ hNpos] at h3; linarith
          have hL : c < l0 → ρ * N ≤ κ * (n1 + nT) := by
            intro hcl
            have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ ∧ (δ ≤ l0 - c ∧
                ∀ i, gap l0 i < 0 → κ * δ ≤ -gap l0 i) := by
              refine Filter.Eventually.and eventually_mem_nhdsWithin ?_
              have h0 : Filter.Tendsto (fun δ : ℝ => κ * δ) (nhds 0) (nhds (κ * 0)) :=
                (continuous_mul_left κ).tendsto 0
              rw [mul_zero] at h0
              have h0' := h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
              have hid : Filter.Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
                Filter.tendsto_id.mono_left nhdsWithin_le_nhds
              refine Filter.Eventually.and ?_ ?_
              · filter_upwards [hid.eventually (gt_mem_nhds (sub_pos.2 hcl))] with δ hδ
                exact hδ.le
              refine Filter.eventually_all.2 fun i => ?_
              by_cases hg : gap l0 i < 0
              · filter_upwards [h0'.eventually (gt_mem_nhds (neg_pos.2 hg))] with δ hδ
                exact fun _ => hδ.le
              · exact Filter.Eventually.of_forall fun δ hh => absurd hh hg
            obtain ⟨δ, hδ0, hδc, hδ⟩ := hev.exists
            have hle := hglob (l0 - δ) (by linarith)
            have hterm : ∀ i, max (L (a h i)) (L (-(a h i)) - κ * (l0 - δ)) =
                max (L (a h i)) (L (-(a h i)) - κ * l0) + κ * δ *
                  ((if 0 < gap l0 i then 1 else 0) + (if gap l0 i = 0 then 1 else 0)) := by
              intro i
              rcases lt_trichotomy (gap l0 i) 0 with hg | hg | hg
              · have := hδ i hg
                rw [if_neg (by linarith only [hg]), if_neg (by linarith only [hg])]
                simp only [hgap] at this hg
                rw [max_eq_left (by linarith only [this]), max_eq_left (by linarith only [hg])]; ring
              · rw [if_neg (by linarith only [hg]), if_pos hg]
                simp only [hgap] at hg
                rw [max_eq_right (by linarith only [hg, mul_pos hκ hδ0]), max_eq_right (by linarith only [hg])]; ring
              · rw [if_pos hg, if_neg (by linarith only [hg])]
                simp only [hgap] at hg
                rw [max_eq_right (by linarith only [hg, mul_pos hκ hδ0]), max_eq_right (by linarith only [hg])]; ring
            simp only [hφ, hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hle
            rw [← hn1, ← hnT] at hle
            have : 0 ≤ δ * ((N : ℝ)⁻¹ * (κ * (n1 + nT)) - ρ) := by linarith only [hle]
            have h2 : 0 ≤ (N : ℝ)⁻¹ * (κ * (n1 + nT)) - ρ := (mul_nonneg_iff_of_pos_left hδ0).1 this
            have h3 : ρ ≤ (N : ℝ)⁻¹ * (κ * (n1 + nT)) := by linarith only [h2]
            rw [le_inv_mul_iff₀ hNpos] at h3; linarith
          -- the primal choice
          set θ : ℝ := if nT = 0 then 0 else (ρ * N / κ - n1) / nT with hθ
          have hθ0 : 0 ≤ θ := by
            rw [hθ]; split_ifs
            · exact le_rfl
            · apply div_nonneg _ hnTnn
              rw [sub_nonneg, le_div_iff₀ hκ]; linarith only [hR]
          set p : Fin N → ℝ := fun i => if 0 < gap l0 i then 1 else if gap l0 i = 0 then θ else 0 with hp
          have hpsum : ∑ i, p i = n1 + θ * nT := by
            rw [hn1, hnT, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hp]; split_ifs with h1 h2 <;> first | ring1 | (exfalso; linarith only [h1, h2])
          have hId0 := hId l0 p (fun i hg => by simp only [hp, if_pos hg]) (fun i hg => by
            simp only [hp, if_neg (not_lt.2 hg.le), if_neg hg.ne])
          rcases eq_or_lt_of_le hl0.1 with hcl | hcl
          · -- l0 = c : take θ = 0 on ties
            set p0 : Fin N → ℝ := fun i => if 0 < gap l0 i then 1 else 0 with hp0
            have hId1 := hId l0 p0 (fun i hg => by simp only [hp0, if_pos hg]) (fun i hg => by
              simp only [hp0, if_neg (not_lt.2 hg.le)])
            have hs : ∑ i, p0 i = n1 := rfl
            refine ⟨l0, hl0.1, p0, fun i => ?_, ?_, ?_⟩
            · simp only [hp0]; split_ifs <;> norm_num
            · rw [hs]
              have : (N : ℝ)⁻¹ * (κ * n1) ≤ ρ := by rw [inv_mul_le_iff₀ hNpos]; linarith only [hR]
              have e : κ * (N:ℝ)⁻¹ * n1 = (N:ℝ)⁻¹ * (κ * n1) := by ring
              linarith only [this, e]
            · rw [hId1, ← hcl]
          · have hθ1 : θ ≤ 1 := by
              rw [hθ]; split_ifs with hT
              · norm_num
              · rw [div_le_one (lt_of_le_of_ne hnTnn (Ne.symm hT)), sub_le_iff_le_add, div_le_iff₀ hκ]
                linarith only [hL hcl]
            have hB : ρ - κ * (N : ℝ)⁻¹ * ∑ i, p i = 0 := by
              rw [hpsum]
              have hk : κ * (n1 + θ * nT) = ρ * N := by
                by_cases hT : nT = 0
                · have := hL hcl; rw [hT] at this ⊢; linarith only [this, hR]
                · have : θ * nT = ρ * N / κ - n1 := by
                    rw [hθ, if_neg hT, div_mul_cancel₀ _ hT]
                  rw [mul_add, this, mul_sub, mul_div_cancel₀ _ hκ.ne']; ring
              field_simp
              linarith
            refine ⟨l0, hl0.1, p, fun i => ?_, hB.ge, ?_⟩
            · simp only [hp]; split_ifs <;> constructor <;> linarith
            · rw [hId0, hB]; simp
        have slope : ∀ κ' : ℝ, 0 ≤ κ' → κ' < Lm → ∃ σ t0 : ℝ, σ * σ = 1 ∧ ∀ z, κ' * (σ * z - t0) ≤ L z := by
          intro κ' hk0 hk
          have hLpos : 0 < Lm := lt_of_le_of_lt hk0 hk
          have h1 : ENNReal.ofReal κ' < WassersteinDRO.Duality.lipschitzModulus L := by
            rw [← ENNReal.ofReal_toReal hmodfin, ENNReal.ofReal_lt_ofReal_iff hLpos]; exact hk
          simp only [WassersteinDRO.Duality.lipschitzModulus, lt_iSup_iff] at h1
          obtain ⟨s, t, hst, h2⟩ := h1
          rw [ENNReal.ofReal_lt_ofReal_iff', Real.norm_eq_abs] at h2
          have hpos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
          have h3 : κ' * |s - t| < |L s - L t| := by
            have := h2.1; rwa [lt_div_iff₀ hpos] at this
          have key : ∃ s t, s < t ∧ κ' * (t - s) < |L t - L s| := by
            rcases lt_or_gt_of_ne hst with h | h
            · refine ⟨s, t, h, ?_⟩
              rw [abs_sub_comm s t, abs_of_pos (sub_pos.2 h)] at h3; rwa [abs_sub_comm]
            · refine ⟨t, s, h, ?_⟩; rwa [abs_of_pos (sub_pos.2 h)] at h3
          clear h2 hpos h3
          obtain ⟨s, t, hst, h3⟩ := key
          rcases le_or_gt 0 (L t - L s) with hsg | hsg
          · rw [abs_of_nonneg hsg] at h3
            refine ⟨1, t, by norm_num, fun z => ?_⟩
            rcases le_or_gt z t with hz | hz
            · linarith only [mul_nonneg hk0 (sub_nonneg.2 hz), hnonneg z]
            · have hm := hconvex.slope_mono_adjacent (Set.mem_univ s) (Set.mem_univ z) hst hz
              rw [div_le_div_iff₀ (sub_pos.2 hst) (sub_pos.2 hz)] at hm
              have := hnonneg t
              have e1 := mul_lt_mul_of_pos_right h3 (sub_pos.2 hz)
              by_contra hc
              push_neg at hc
              linarith only [hm, e1, mul_pos (sub_pos.2 hst) (show 0 < κ' * (z - t) - L z + L t by linarith only [hc, this])]
          · rw [abs_of_neg hsg] at h3
            refine ⟨-1, -s, by norm_num, fun z => ?_⟩
            rcases le_or_gt s z with hz | hz
            · linarith only [mul_nonneg hk0 (sub_nonneg.2 hz), hnonneg z]
            · have hm := hconvex.slope_mono_adjacent (Set.mem_univ z) (Set.mem_univ t) hz hst
              rw [div_le_div_iff₀ (sub_pos.2 hz) (sub_pos.2 hst)] at hm
              have := hnonneg s
              have e1 := mul_lt_mul_of_pos_right h3 (sub_pos.2 hz)
              by_contra hc
              push_neg at hc
              linarith only [hm, e1, mul_pos (sub_pos.2 hst) (show 0 < κ' * (s - z) - L z + L s by linarith only [hc, this])]
        have strong : ∀ h : H, ∃ lam, Lm * ‖h‖ ≤ lam ∧ ENNReal.ofReal (φ h lam) ≤ liftedClass u y ℓ κ ρ h := by
          intro h
          obtain ⟨lam, hlam, p, hp, hB, hφle⟩ := lp h
          refine ⟨lam, hlam, (ENNReal.ofReal_le_ofReal hφle).trans ?_⟩
          clear hφle
          set B := ρ - κ * (N : ℝ)⁻¹ * ∑ i, p i with hBdef
          set base := (N : ℝ)⁻¹ * ∑ i, ((1 - p i) * L (a h i) + p i * L (-(a h i))) with hbase
          have hsgsq : ∀ b : Bool, DRLogReg.Reformulation.sgn b * DRLogReg.Reformulation.sgn b = 1 := by
            intro b; cases b <;> simp [DRLogReg.Reformulation.sgn]
          have hsgnot : ∀ b : Bool, DRLogReg.Reformulation.sgn (!b) = - DRLogReg.Reformulation.sgn b := by
            intro b; cases b <;> simp [DRLogReg.Reformulation.sgn]
          set e : H := ‖h‖⁻¹ • h with he
          have hen : ‖e‖ ≤ 1 := by
            rw [he, norm_smul, norm_inv, norm_norm]
            rcases eq_or_ne ‖h‖ 0 with h0 | h0
            · simp [h0]
            · rw [inv_mul_cancel₀ h0]
          have hei : inner ℝ h e = ‖h‖ := by
            rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
            rcases eq_or_ne ‖h‖ 0 with h0 | h0
            · simp [h0]
            · field_simp
          have hfm : Measurable fun z : H × Bool => ENNReal.ofReal (ℓ (inner ℝ h z.1) z.2) := by
            have hLc : Continuous L := hK0.continuous
            have hin : Measurable fun z : H × Bool => inner ℝ h z.1 :=
              (continuous_const.inner continuous_id).measurable.comp measurable_fst
            have hsg : Measurable fun z : H × Bool => DRLogReg.Reformulation.sgn z.2 :=
              (measurable_of_countable DRLogReg.Reformulation.sgn).comp measurable_snd
            exact ENNReal.measurable_ofReal.comp (hLc.measurable.comp (hsg.mul hin))
          have claimF : ∀ m σ : ℝ, 0 ≤ m → m ≤ 1 → σ * σ = 1 →
              ENNReal.ofReal ((1 - m) * base + m * ((N : ℝ)⁻¹ * ∑ i, L (a h i + σ * (B / m) * ‖h‖)))
                ≤ liftedClass u y ℓ κ ρ h := by
            intro m σ hm0 hm1 hσ
            set Rr := B / m with hRr
            have hR0 : 0 ≤ Rr := div_nonneg hB hm0
            have hmR : m * Rr ≤ B := by
              rcases eq_or_lt_of_le hm0 with h0 | h0
              · rw [← h0, zero_mul]; exact hB
              · rw [hRr, mul_div_cancel₀ _ h0.ne']
            have hσa : |σ| = 1 := by
              have h2 : |σ| * |σ| = 1 := by rw [abs_mul_abs_self, hσ]
              exact (mul_self_eq_one_iff.1 h2).resolve_right (by linarith only [abs_nonneg σ])
            set ξ : Fin N → H × Bool := fun i => (u i, y i) with hξ
            set d : Fin N → H := fun i => (DRLogReg.Reformulation.sgn (y i) * σ) • e with hd
            have hdn : ∀ i, ‖d i‖ ≤ 1 := by
              intro i
              have hs1 : |DRLogReg.Reformulation.sgn (y i)| = 1 := by
                cases y i <;> simp [DRLogReg.Reformulation.sgn]
              simp only [hd, norm_smul, Real.norm_eq_abs, abs_mul, hs1, hσa, one_mul]; exact hen
            set z : Fin N → Fin 3 → H × Bool := fun i => ![ξ i, (u i, !y i), (u i + Rr • d i, y i)] with hz
            set w : Fin N → Fin 3 → ℝ := fun i => ![(1 - m) * (1 - p i) / N, (1 - m) * p i / N, m / N] with hw
            have hw0 : ∀ i k, 0 ≤ w i k := by
              intro i k
              have h1 := (hp i).1
              have h2 := (hp i).2
              fin_cases k
              · exact div_nonneg (mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 h2)) hNpos.le
              · exact div_nonneg (mul_nonneg (sub_nonneg.2 hm1) h1) hNpos.le
              · exact div_nonneg hm0 hNpos.le
            have hwsum : ∀ i, ∑ k, w i k = (N : ℝ)⁻¹ := by
              intro i; simp only [hw, Fin.sum_univ_three]; simp; field_simp; ring
            set π : MeasureTheory.Measure ((H × Bool) × (H × Bool)) :=
              ∑ i, ∑ k, ENNReal.ofReal (w i k) • MeasureTheory.Measure.dirac (z i k, ξ i) with hπ
            have hint : ∀ g : (H × Bool) × (H × Bool) → ℝ≥0∞,
                ∫⁻ q, g q ∂π = ∑ i, ∑ k, ENNReal.ofReal (w i k) * g (z i k, ξ i) := by
              intro g
              simp only [hπ, MeasureTheory.lintegral_finsetSum_measure, MeasureTheory.lintegral_smul_measure,
                MeasureTheory.lintegral_dirac, smul_eq_mul]
            have hEsum : ∀ i, ∑ k, ENNReal.ofReal (w i k) = (N : ℝ≥0∞)⁻¹ := by
              intro i
              rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw0 i k), hwsum i,
                ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
            have hprob : MeasureTheory.IsProbabilityMeasure π := by
              constructor
              rw [← MeasureTheory.lintegral_one, hint]
              simp only [mul_one, hEsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)
            have hsnd : π.map Prod.snd = DRLogReg.Reformulation.empirical u y := by
              rw [hπ, MeasureTheory.Measure.map_finset_sum' measurable_snd.aemeasurable]
              simp only [DRLogReg.Reformulation.empirical, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [MeasureTheory.Measure.map_finset_sum' measurable_snd.aemeasurable]
              simp only [MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_dirac' measurable_snd]
              rw [← Finset.sum_smul, hEsum]
            set Q := π.map Prod.fst with hQ
            have hQprob : MeasureTheory.IsProbabilityMeasure Q :=
              MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
            have hfd : ∀ i k, DRLogReg.Reformulation.featureLabelDist κ (z i k) (ξ i) ≤ ![0, κ, Rr] k := by
              intro i k
              fin_cases k
              · simp [hz, hξ, DRLogReg.Reformulation.featureLabelDist]
              · simp only [hz, hξ, DRLogReg.Reformulation.featureLabelDist]
                cases y i <;> simp [DRLogReg.Reformulation.sgn] <;> norm_num
              · show ‖u i + Rr • d i - u i‖ + κ * |DRLogReg.Reformulation.sgn (y i) -
                    DRLogReg.Reformulation.sgn (y i)| / 2 ≤ Rr
                rw [add_sub_cancel_left, sub_self, abs_zero, mul_zero, zero_div, add_zero, norm_smul,
                  Real.norm_eq_abs, abs_of_nonneg hR0]
                exact mul_le_of_le_one_right hR0 (hdn i)
            have hcost : ∫⁻ q, ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ q.1 q.2) ∂π ≤
                ENNReal.ofReal ρ := by
              rw [hint]
              have hv0 : ∀ k, 0 ≤ (![0, κ, Rr] : Fin 3 → ℝ) k := by
                intro k; fin_cases k <;> simp [hκ.le, hR0]
              calc ∑ i, ∑ k, ENNReal.ofReal (w i k) *
                    ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ (z i k, ξ i).1 (z i k, ξ i).2)
                  ≤ ∑ i, ∑ k, ENNReal.ofReal (w i k * (![0, κ, Rr] : Fin 3 → ℝ) k) := by
                    gcongr with i _ k _
                    rw [ENNReal.ofReal_mul (hw0 i k)]
                    gcongr
                    exact hfd i k
                _ = ENNReal.ofReal (∑ i, ∑ k, w i k * (![0, κ, Rr] : Fin 3 → ℝ) k) := by
                    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun k _ =>
                      mul_nonneg (hw0 i k) (hv0 k))]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw0 i k) (hv0 k))]
                _ ≤ ENNReal.ofReal ρ := by
                    apply ENNReal.ofReal_le_ofReal
                    have hper : ∀ i, ∑ k, w i k * (![0, κ, Rr] : Fin 3 → ℝ) k =
                        (1 - m) * (κ * (N : ℝ)⁻¹ * p i) + (N : ℝ)⁻¹ * (m * Rr) := by
                      intro i; simp only [hw, Fin.sum_univ_three]; simp; ring
                    rw [Finset.sum_congr rfl fun i _ => hper i, Finset.sum_add_distrib, ← Finset.mul_sum,
                      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      mul_inv_cancel_left₀ hNpos.ne']
                    have hps : 0 ≤ κ * (N : ℝ)⁻¹ * ∑ i, p i :=
                      mul_nonneg (mul_nonneg hκ.le (inv_nonneg.2 hNpos.le))
                        (Finset.sum_nonneg fun i _ => (hp i).1)
                    have : m * (κ * (N : ℝ)⁻¹ * ∑ i, p i) ≥ 0 := mul_nonneg hm0 hps
                    rw [hBdef] at hmR
                    linarith
            have hW : DRLogReg.Reformulation.wasserstein κ Q (DRLogReg.Reformulation.empirical u y) ≤
                ENNReal.ofReal ρ :=
              (iInf_le_of_le π (iInf_le_of_le hprob (iInf_le_of_le rfl (iInf_le_of_le hsnd le_rfl)))).trans hcost
            simp only [liftedClass, classRisk]
            refine le_iSup₂_of_le Q ⟨hQprob, hW⟩ (le_iSup_of_le (by rw [Set.univ_prod_univ, Set.compl_univ, MeasureTheory.measure_empty]) ?_)
            have hfz : ∀ i k, ℓ (inner ℝ h (z i k).1) (z i k).2 =
                (![L (a h i), L (-(a h i)), L (a h i + σ * Rr * ‖h‖)] : Fin 3 → ℝ) k := by
              intro i k
              fin_cases k
              · simp [hz, hξ, hℓ, ha]
              · simp [hz, hℓ, ha, hsgnot]
              · show L (DRLogReg.Reformulation.sgn (y i) * inner ℝ h (u i + Rr • d i)) =
                  L (DRLogReg.Reformulation.sgn (y i) * inner ℝ h (u i) + σ * Rr * ‖h‖)
                rw [inner_add_right, real_inner_smul_right, hd, real_inner_smul_right, hei]
                congr 1
                linear_combination (σ * Rr * ‖h‖) * hsgsq (y i)
            refine le_of_eq ?_
            calc ENNReal.ofReal ((1 - m) * base + m * ((N : ℝ)⁻¹ * ∑ i, L (a h i + σ * Rr * ‖h‖)))
                = ENNReal.ofReal (∑ i, ∑ k, w i k *
                    (![L (a h i), L (-(a h i)), L (a h i + σ * Rr * ‖h‖)] : Fin 3 → ℝ) k) := by
                  congr 1
                  have hper : ∀ i, ∑ k, w i k *
                      (![L (a h i), L (-(a h i)), L (a h i + σ * Rr * ‖h‖)] : Fin 3 → ℝ) k =
                      (1 - m) * ((N : ℝ)⁻¹ * ((1 - p i) * L (a h i) + p i * L (-(a h i)))) +
                        m * ((N : ℝ)⁻¹ * L (a h i + σ * Rr * ‖h‖)) := by
                    intro i; simp only [hw, Fin.sum_univ_three]; simp; ring
                  rw [Finset.sum_congr rfl fun i _ => hper i, Finset.sum_add_distrib, ← Finset.mul_sum,
                    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
                _ = ∑ i, ∑ k, ENNReal.ofReal (w i k) * ENNReal.ofReal (ℓ (inner ℝ h (z i k).1) (z i k).2) := by
                  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun k _ =>
                      mul_nonneg (hw0 i k) (by rw [← hfz]; exact hnonneg _))]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hw0 i k) (by rw [← hfz]; exact hnonneg _))]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [hfz, ENNReal.ofReal_mul (hw0 i k)]
                _ = expected Q (fun z => ℓ (inner ℝ h z.1) z.2) := by
                  rw [expected, hQ, MeasureTheory.lintegral_map hfm measurable_fst, hint]
          rcases eq_or_lt_of_le (mul_nonneg (mul_nonneg hLmnn (norm_nonneg h)) hB) with hcB | hcB
          · have := claimF 0 1 le_rfl zero_le_one (by norm_num)
            simp only [sub_zero, one_mul, zero_mul, add_zero] at this
            rw [← hcB, add_zero]; exact this
          · have hLpos : 0 < Lm := by
              rcases eq_or_lt_of_le hLmnn with h0 | h0
              · rw [← h0, zero_mul, zero_mul] at hcB; exact absurd hcB (lt_irrefl 0)
              · exact h0
            refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
            have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'
            rw [← ENNReal.ofReal_toReal hc'top]
            rw [ENNReal.lt_ofReal_iff_toReal_lt hc'top] at hc'
            set r := c'.toReal
            set η := base + Lm * ‖h‖ * B - r with hη
            have hη0 : 0 < η := by linarith
            set θ := min 1 (η / (2 * (Lm * ‖h‖ * B))) with hθ
            have hθ0 : 0 < θ := lt_min one_pos (div_pos hη0 (by linarith))
            have hθ1 : θ ≤ 1 := min_le_left _ _
            have hθη : θ * (Lm * ‖h‖ * B) ≤ η / 2 := by
              have := min_le_right 1 (η / (2 * (Lm * ‖h‖ * B)))
              rw [le_div_iff₀ (by linarith)] at this; linarith
            obtain ⟨σ, t0, hσ, hsl⟩ := slope (Lm * (1 - θ)) (mul_nonneg hLmnn (sub_nonneg.2 hθ1)) (by linarith only [mul_pos hLpos hθ0])
            set κ' := Lm * (1 - θ) with hκ'
            set D := (N:ℝ)⁻¹ * ∑ i, κ' * (σ * a h i - t0) with hD
            set m := min 1 (η / (2 * (|D - base| + 1))) with hm
            have hm0 : 0 < m := lt_min one_pos (div_pos hη0 (by positivity))
            have hm1 : m ≤ 1 := min_le_left _ _
            have hmη : m * |D - base| ≤ η / 2 := by
              have h1 := min_le_right 1 (η / (2 * (|D - base| + 1)))
              rw [le_div_iff₀ (by positivity)] at h1
              linarith only [h1, hm0]
            refine (ENNReal.ofReal_le_ofReal ?_).trans (claimF m σ hm0.le hm1 hσ)
            have hsum : ∑ i, κ' * (σ * a h i - t0) + N * (κ' * (B / m) * ‖h‖) ≤
                ∑ i, L (a h i + σ * (B / m) * ‖h‖) := by
              have : ∀ i, κ' * (σ * a h i - t0) + κ' * (B / m) * ‖h‖ ≤ L (a h i + σ * (B / m) * ‖h‖) := by
                intro i; have h1 := hsl (a h i + σ * (B / m) * ‖h‖)
                have e : κ' * (σ * (a h i + σ * (B / m) * ‖h‖) - t0) =
                    κ' * (σ * a h i - t0) + κ' * (B / m) * ‖h‖ := by
                  linear_combination (κ' * (B / m) * ‖h‖) * hσ
                linarith
              calc _ = ∑ i, (κ' * (σ * a h i - t0) + κ' * (B / m) * ‖h‖) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ ≤ _ := Finset.sum_le_sum fun i _ => this i
            have hmid : m * D + κ' * B * ‖h‖ ≤ m * ((N:ℝ)⁻¹ * ∑ i, L (a h i + σ * (B / m) * ‖h‖)) := by
              have h1 := mul_le_mul_of_nonneg_left hsum (le_of_lt (mul_pos hm0 (inv_pos.2 hNpos)))
              have e : m * (N:ℝ)⁻¹ * (∑ i, κ' * (σ * a h i - t0) + N * (κ' * (B / m) * ‖h‖)) =
                  m * D + κ' * B * ‖h‖ := by
                rw [hD]; field_simp
              have e2 : m * (N:ℝ)⁻¹ * ∑ i, L (a h i + σ * (B / m) * ‖h‖) =
                  m * ((N:ℝ)⁻¹ * ∑ i, L (a h i + σ * (B / m) * ‖h‖)) := by ring
              linarith
            have hD' : -(η / 2) ≤ m * (D - base) := by
              have := neg_abs_le (D - base)
              have := mul_le_mul_of_nonneg_left this hm0.le
              linarith
            have e2 : κ' * B * ‖h‖ = Lm * ‖h‖ * B - θ * (Lm * ‖h‖ * B) := by rw [hκ']; ring
            have e3 : (1 - m) * base = base - m * base := by ring
            have e4 : m * (D - base) = m * D - m * base := by ring
            linarith
        -- representer
        have rep : ∀ h : H, ∃ β : Fin N → ℝ, (∀ i, a (kernelHyp R x β) i = a h i) ∧
            ‖kernelHyp R x β‖ ≤ ‖h‖ := by
          intro h
          set S : Submodule ℝ H := Submodule.span ℝ (Set.range u)
          haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
          have hmem : S.starProjection h ∈ S := S.starProjection_apply_mem h
          obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
          have hk : kernelHyp R x β = S.starProjection h := hβ
          refine ⟨β, fun i => ?_, ?_⟩
          · have h0 := S.starProjection_inner_eq_zero h (u i) (Submodule.subset_span ⟨i, rfl⟩)
            rw [inner_sub_left, sub_eq_zero] at h0
            simp only [ha, hk, ← h0]
          · rw [hk]; exact S.norm_starProjection_apply_le h
        have hfeas : ∀ (β : Fin N → ℝ) lam, Lm * ‖kernelHyp R x β‖ ≤ lam →
            kernelClassFeasible (gram R x) y L κ
              (β, lam, fun i => max (L (a (kernelHyp R x β) i)) (L (-(a (kernelHyp R x β) i)) - κ * lam)) := by
          intro β lam hl
          refine ⟨fun i => ?_, fun i => ?_, ?_⟩
          · simp only [ha, hinner]; exact le_max_left _ _
          · simp only [ha, hinner]; exact le_max_right _ _
          · rw [hnorm]; exact hl
        have hobj : ∀ (β : Fin N → ℝ) lam, kernelClassObjective ρ
              (β, lam, fun i => max (L (a (kernelHyp R x β) i)) (L (-(a (kernelHyp R x β) i)) - κ * lam)) =
              ENNReal.ofReal (φ (kernelHyp R x β) lam) := by
          intro β lam; rfl
        have part1 : (⨅ h : H, liftedClass u y ℓ κ ρ h) = kernelClassValue (gram R x) y L κ ρ := by
          apply le_antisymm
          · refine le_iInf fun q => le_iInf fun hq => ?_
            refine (iInf_le _ (kernelHyp R x q.1)).trans ?_
            apply weak _ q.2.1 q.2.2
            · rw [← hnorm]; exact hq.2.2
            · intro i; have := hq.1 i; simp only [ha, hinner]; exact this
            · intro i; have := hq.2.1 i; simp only [ha, hinner]; exact this
          · refine le_iInf fun h => ?_
            obtain ⟨β, hβ1, hβ2⟩ := rep h
            obtain ⟨lam, hl1, hl2⟩ := strong h
            have hφeq : φ (kernelHyp R x β) lam = φ h lam := by
              simp only [hφ, hβ1]
            refine (iInf_le _ (β, lam, fun i => max (L (a (kernelHyp R x β) i)) (L (-(a (kernelHyp R x β) i)) - κ * lam))).trans ?_
            refine (iInf_le _ (hfeas β lam ((mul_le_mul_of_nonneg_left hβ2 hLmnn).trans hl1))).trans ?_
            rw [hobj, hφeq]; exact hl2
        refine ⟨part1, ?_, ?_⟩
        · intro hρpos
          clear strong lp slope weak part1
          have hφge : ∀ h lam, lam * ρ ≤ φ h lam := by
            intro h lam
            have : 0 ≤ (N:ℝ)⁻¹ * ∑ i, max (L (a h i)) (L (-(a h i)) - κ * lam) :=
              mul_nonneg (inv_nonneg.2 hNpos.le)
                (Finset.sum_nonneg fun i _ => (hnonneg _).trans (le_max_left _ _))
            simp only [hφ]; linarith only [this]
          have hmin : ∃ β₀ lam₀, Lm * ‖kernelHyp R x β₀‖ ≤ lam₀ ∧
              ∀ β lam, Lm * ‖kernelHyp R x β‖ ≤ lam →
                φ (kernelHyp R x β₀) lam₀ ≤ φ (kernelHyp R x β) lam := by
            rcases eq_or_lt_of_le hLmnn with h0 | hLpos
            · have hc : ∀ s, L s = L 0 := by
                intro s; have := hLL s 0; rw [← h0, zero_mul] at this
                exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
              have hval : ∀ h lam, 0 ≤ lam → φ h lam = lam * ρ + (N:ℝ)⁻¹ * ∑ _i : Fin N, L 0 := by
                intro h lam hl
                simp only [hφ]
                congr 2
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hc (a h i), hc (-(a h i))]
                exact max_eq_left (by linarith only [mul_nonneg hκ.le hl])
              refine ⟨0, 0, by rw [← h0, zero_mul], fun β lam hl => ?_⟩
              have hl0 : 0 ≤ lam := by rw [← h0, zero_mul] at hl; exact hl
              rw [hval _ _ le_rfl, hval _ _ hl0]
              linarith only [mul_nonneg hl0 hρ]
            · set S : Submodule ℝ H := Submodule.span ℝ (Set.range u) with hS
              haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
              have hmemS : ∀ β, kernelHyp R x β ∈ S := fun β =>
                (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨β, rfl⟩
              set C : ℝ := φ 0 0 / ρ with hC
              set Ks : Set (S × ℝ) := {p | Lm * ‖(p.1 : H)‖ ≤ p.2 ∧ p.2 ≤ C} with hKs
              have hcomp : IsCompact Ks := by
                refine ((isCompact_closedBall (0:S) (C / Lm)).prod (isCompact_Icc (a := (0:ℝ)) (b := C))).of_isClosed_subset ?_ ?_
                · show IsClosed ({p : S × ℝ | Lm * ‖(p.1 : H)‖ ≤ p.2} ∩ {p | p.2 ≤ C})
                  exact (isClosed_le (f := fun p : S × ℝ => Lm * ‖(p.1 : H)‖) (g := fun p => p.2)
                    (by fun_prop) (by fun_prop)).inter
                    (isClosed_le (f := fun p : S × ℝ => p.2) (g := fun _ => C) (by fun_prop) (by fun_prop))
                · rintro ⟨v, l⟩ ⟨h1, h2⟩
                  have hv : ‖(v : H)‖ = ‖v‖ := rfl
                  rw [hv] at h1
                  refine ⟨?_, ?_, h2⟩
                  · rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hLpos]
                    linarith only [h1, h2]
                  · exact (mul_nonneg hLmnn (norm_nonneg v)).trans h1
              have hne : ((0 : S), (0:ℝ)) ∈ Ks := by
                refine ⟨by simp, ?_⟩
                rw [hC]
                exact div_nonneg ((mul_nonneg le_rfl hρ).trans (hφge 0 0)) hρpos.le
              have hcont : ContinuousOn (fun p : S × ℝ => φ (p.1 : H) p.2) Ks := by
                apply Continuous.continuousOn
                have hLc : Continuous L := hK0.continuous
                simp only [hφ, ha]
                fun_prop
              obtain ⟨p, hp, hpmin⟩ := hcomp.exists_isMinOn ⟨_, hne⟩ hcont
              obtain ⟨β₀, hβ₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 p.1.2
              have hk : kernelHyp R x β₀ = p.1 := hβ₀
              refine ⟨β₀, p.2, by rw [hk]; exact hp.1, fun β lam hl => ?_⟩
              rw [hk]
              by_cases hlC : lam ≤ C
              · exact isMinOn_iff.1 hpmin ((⟨kernelHyp R x β, hmemS β⟩ : S), lam) ⟨hl, hlC⟩
              · have h1 := isMinOn_iff.1 hpmin _ hne
                have h2 : φ 0 0 < lam * ρ := by
                  rw [not_le, hC, div_lt_iff₀ hρpos] at hlC; exact hlC
                have h3 := hφge (kernelHyp R x β) lam
                simp only [ZeroMemClass.coe_zero] at h1
                linarith only [h1, h2, h3]
          obtain ⟨β₀, lam₀, hl₀, hmin'⟩ := hmin
          refine ⟨_, hfeas β₀ lam₀ hl₀, ?_⟩
          rw [hobj]
          apply le_antisymm
          · refine le_iInf fun q => le_iInf fun hq => ?_
            have hl : Lm * ‖kernelHyp R x q.1‖ ≤ q.2.1 := by rw [← hnorm]; exact hq.2.2
            refine (ENNReal.ofReal_le_ofReal (hmin' q.1 q.2.1 hl)).trans (ENNReal.ofReal_le_ofReal ?_)
            simp only [hφ]
            gcongr with i
            apply max_le
            · have := hq.1 i; simp only [ha, hinner]; exact this
            · have := hq.2.1 i; simp only [ha, hinner]; exact this
          · refine (iInf_le _ (β₀, lam₀, fun i => max (L (a (kernelHyp R x β₀) i))
              (L (-(a (kernelHyp R x β₀) i)) - κ * lam₀))).trans ?_
            refine (iInf_le _ (hfeas β₀ lam₀ hl₀)).trans ?_
            rw [hobj]
        · intro q hq hqv
          refine ⟨?_, ?_⟩
          · apply le_antisymm
            · rw [part1, ← hqv]
              apply weak _ q.2.1 q.2.2
              · rw [← hnorm]; exact hq.2.2
              · intro i; have := hq.1 i; simp only [ha, hinner]; exact this
              · intro i; have := hq.2.1 i; simp only [ha, hinner]; exact this
            · exact iInf_le _ _
          · intro t
            rw [R.rkhs.2]
            simp only [kernelHyp, sum_inner, inner_smul_left, R.rkhs.1]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [real_inner_comm]
