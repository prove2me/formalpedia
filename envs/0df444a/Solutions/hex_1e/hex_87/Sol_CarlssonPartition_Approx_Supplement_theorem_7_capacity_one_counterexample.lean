-- Prove2me | solution 1 for CarlssonPartition.Approx.Supplement.theorem_7_capacity_one_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:55:56.968183+00:00
-- url     : https://prove2.me/submissions/3d12caac-af77-43ec-95cf-0d12799aa96e

import Mathlib
import Definitions.hex_7e.hex_92.Def_CarlssonPartition_Approx_Supplement_Model
import Definitions.hex_43.hex_c6.Def_CarlssonPartition_Approx_Supplement_AdmissiblePolicies
set_option maxHeartbeats 0

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

open CarlssonPartition
open CarlssonPartition.Approx
open CarlssonPartition.Approx.Supplement

/-- Counterexample to Theorem 7 on its allowed capacity-one domain. Choose one vehicle,
unit speed, and the bounded, location-dependent deterministic service duration
`1 + ‖x - x0‖` on a region of radius at most one. A stationary Poisson input admits a
causal spatially unbiased one-order-trip policy with delivery time of order `1/(1-W)`.
Consequently its actual expected delivery time times `(1-W)^2` tends to zero, contradicting
EVERY positive coefficient of the printed quadratic lower bound. No performance or
unbiasedness property is assumed; the input and all policy witnesses are conclusions.
The stable-rate domain avoids demanding a stationary policy in overload. -/
theorem solution
    (M : Model) (hStanding : M.Standing)
    (hm : M.spatial.m = 1) (hv : M.spatial.v = 1) (hq : M.spatial.q = 1)
    (hsmall : M.spatial.R ⊆ Metric.closedBall M.spatial.x0 (1 : ℝ))
    (hservice : ∀ x ∈ M.spatial.R,
      M.service.law x = Measure.dirac (1 + ‖x - M.spatial.x0‖)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (A : M.InputFamily Ω)
      (π : ∀ lam : M.StableRate,
        PolicyRealization (A.input ⟨lam.val, lam.property.1⟩).renewal ℝ M.spatial.m),
      NeBot M.stableHeavy ∧
      (∀ lam, (π lam).Admissible M.spatial.x0 M.spatial.v M.spatial.q ∧
        (π lam).SpatiallyUnbiased M.spatial.R ∧ (π lam).cost < ⊤) ∧
      Tendsto (fun lam : M.StableRate =>
        (π lam).cost * ENNReal.ofReal
          ((1 - finiteWorkload M.spatial M.service M.spatial.m lam.val
            M.spatial.R M.spatial.f) ^ 2))
        M.stableHeavy (𝓝 0) := by
          set_option backward.isDefEq.respectTransparency.types false in
          classical
          have hI : M.spatial.Standing := hStanding.1
          have hcompact : IsCompact M.spatial.R := hI.1
          have hmeas : MeasurableSet M.spatial.R := hcompact.measurableSet
          have hnonneg : ∀ x ∈ M.spatial.R, 0 ≤ M.spatial.f x := hI.2.2.2.1
          have hnorm : ∀ x ∈ M.spatial.R, ‖x - M.spatial.x0‖ ≤ 1 := by
            intro x hx
            simpa [Metric.mem_closedBall, dist_eq_norm] using hsmall hx
          have hmean : ∀ x ∈ M.spatial.R,
              M.service.mean x = 1 + ‖x - M.spatial.x0‖ := by
            intro x hx
            simp [ServiceMarks.mean, hservice x hx]
          obtain ⟨K, hK⟩ := hI.2.2.2.2.1
          have hfc : ContinuousOn M.spatial.f M.spatial.R := hK.continuousOn
          have hfint : IntegrableOn M.spatial.f M.spatial.R :=
            hfc.integrableOn_compact hcompact
          have hrint : IntegrableOn
              (fun x => ‖x - M.spatial.x0‖ * M.spatial.f x) M.spatial.R := by
            apply ContinuousOn.integrableOn_compact hcompact
            exact (continuous_id.sub continuous_const).norm.continuousOn.mul hfc
          have hsint : IntegrableOn
              (fun x => M.service.mean x * M.spatial.f x) M.spatial.R := by
            have hi : IntegrableOn
                (fun x => (1 + ‖x - M.spatial.x0‖) * M.spatial.f x) M.spatial.R := by
              apply ContinuousOn.integrableOn_compact hcompact
              exact (continuous_const.add (continuous_id.sub continuous_const).norm).continuousOn.mul hfc
            apply hi.congr
            filter_upwards [ae_restrict_mem hmeas] with x hx
            rw [hmean x hx]
          have hmass : (∫ x in M.spatial.R, M.spatial.f x) = 1 := hI.2.2.2.2.2.1
          have hrpos : 0 ≤ ∫ x in M.spatial.R, ‖x - M.spatial.x0‖ * M.spatial.f x := by
            apply integral_nonneg_of_ae
            filter_upwards [ae_restrict_mem hmeas] with x hx
            exact mul_nonneg (norm_nonneg _) (hnonneg x hx)
          have hsformula : (∫ x in M.spatial.R, M.service.mean x * M.spatial.f x) =
              1 + ∫ x in M.spatial.R, ‖x - M.spatial.x0‖ * M.spatial.f x := by
            calc
              _ = ∫ x in M.spatial.R, M.spatial.f x + ‖x - M.spatial.x0‖ * M.spatial.f x := by
                apply integral_congr_ae
                filter_upwards [ae_restrict_mem hmeas] with x hx
                rw [hmean x hx]
                ring
              _ = _ := by rw [integral_add hfint hrint, hmass]
          let rbar : ℝ := ∫ x in M.spatial.R, ‖x - M.spatial.x0‖ * M.spatial.f x
          let bbar : ℝ := 1 + 3 * rbar
          have hbbar : 0 < bbar := by dsimp [bbar, rbar]; linarith
          have hrle : rbar ≤ 1 := by
            rw [← hmass]
            apply integral_mono_ae hrint hfint
            filter_upwards [ae_restrict_mem hmeas] with x hx
            exact mul_le_of_le_one_left (hnonneg x hx) (hnorm x hx)
          have hbbar_le : bbar ≤ 4 := by dsimp [bbar]; linarith
          have hsnn : 0 ≤ᵐ[volume.restrict M.spatial.R]
              (fun x => M.service.mean x * M.spatial.f x) := by
            filter_upwards [ae_restrict_mem hmeas] with x hx
            rw [hmean x hx]
            exact mul_nonneg (by positivity) (hnonneg x hx)
          have hrnn : 0 ≤ᵐ[volume.restrict M.spatial.R]
              (fun x => ‖x - M.spatial.x0‖ * M.spatial.f x) := by
            filter_upwards [ae_restrict_mem hmeas] with x hx
            exact mul_nonneg (norm_nonneg _) (hnonneg x hx)
          have hfinite (lam : ℝ) :
              finiteWorkload M.spatial M.service M.spatial.m lam M.spatial.R M.spatial.f =
                lam * bbar := by
            simp [finiteWorkload, hm, hv, hq, hsformula, bbar, rbar]
            ring
          have hwork (lam : ℝ) (hlam : 0 ≤ lam) :
              M.workload lam = ENNReal.ofReal (lam * bbar) := by
            unfold Model.workload heterogeneousWorkload
            rw [← ofReal_integral_eq_lintegral_ofReal hsint hsnn,
              ← ofReal_integral_eq_lintegral_ofReal hrint hrnn]
            simp only [hm, hv, hq, Nat.cast_one, ENNReal.ofReal_one, mul_one, div_one]
            conv_lhs => arg 2; arg 1; arg 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
            rw [← ENNReal.ofReal_mul hlam,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hlam),
              ← ENNReal.ofReal_add (mul_nonneg hlam (by rw [hsformula]; positivity))
                (mul_nonneg (mul_nonneg (by norm_num) hlam) hrpos)]
            congr 1
            rw [hsformula]
            dsimp [bbar, rbar]
            ring
          let ls : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) / bbar
          have hlspos (n : ℕ) : 0 < ls n := by
            dsimp [ls]
            apply div_pos _ hbbar
            have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have hh : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
            linarith
          have hlswork (n : ℕ) : M.workload (ls n) < 1 := by
            rw [hwork _ (hlspos n).le]
            apply (ENNReal.ofReal_lt_one).2
            dsimp [ls]
            rw [div_mul_cancel₀ _ hbbar.ne']
            have : 0 < 1 / ((n : ℝ) + 2) := by positivity
            linarith
          let sr : ℕ → M.StableRate := fun n => ⟨ls n, hlspos n, hlswork n⟩
          have hlslim : Tendsto (fun n : ℕ => M.workload (ls n)) atTop (𝓝 1) := by
            have hi : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
              apply tendsto_const_nhds.div_atTop
              exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hi' := ENNReal.tendsto_ofReal ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hi)
            simpa only [sub_zero, ENNReal.ofReal_one] using hi'.congr' (Filter.Eventually.of_forall
              (fun n => by rw [hwork _ (hlspos n).le]; dsimp [ls]; rw [div_mul_cancel₀ _ hbbar.ne']))
          have hheavy : NeBot M.stableHeavy := by
            have ht : Tendsto sr atTop M.stableHeavy := by
              rw [Model.stableHeavy, Model.heavy, Filter.tendsto_comap_iff,
                Filter.tendsto_comap_iff]
              exact tendsto_nhdsWithin_iff.2 ⟨hlslim, Filter.Eventually.of_forall hlswork⟩
            exact ht.neBot
          let ν := locationLaw M.spatial
          have hνprob : IsProbabilityMeasure ν := by
            constructor
            change (volume.restrict M.spatial.R).withDensity
              (fun x => ENNReal.ofReal (M.spatial.f x)) Set.univ = 1
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
              ← ofReal_integral_eq_lintegral_ofReal hfint]
            · rw [hmass]; norm_num
            · filter_upwards [ae_restrict_mem hmeas] with x hx
              exact hnonneg x hx
          letI : IsProbabilityMeasure ν := hνprob
          have hνmem : ∀ᵐ x ∂ν, x ∈ M.spatial.R := by
            exact (ae_restrict_mem hmeas).filter_mono
              (withDensity_absolutelyContinuous (volume.restrict M.spatial.R)
                (fun x => ENNReal.ofReal (M.spatial.f x))).ae_le
          let ρ : Equitable.Plane → ℝ := fun x => ‖x - M.spatial.x0‖
          have hρmeas : Measurable ρ := by dsimp [ρ]; fun_prop
          let g : Equitable.Plane → Equitable.Plane × NNReal := fun x =>
            (x, Real.toNNReal (1 + ρ x))
          have hgmeas : Measurable g := by dsimp [g]; fun_prop
          have horder : M.orderLaw = Measure.map g ν := by
            letI := M.service.probability
            have hk : M.service.law =ᵐ[ν]
                ProbabilityTheory.Kernel.deterministic (fun x => 1 + ρ x) (by fun_prop) := by
              filter_upwards [hνmem] with x hx
              simpa [ProbabilityTheory.Kernel.deterministic_apply, ρ] using hservice x hx
            unfold Model.orderLaw ServiceMarks.jointLaw
            rw [Measure.compProd_congr hk, Measure.compProd_deterministic, Measure.map_map]
            · rfl
            all_goals fun_prop
          let J := ℤ → Equitable.Plane
          let U := ZMod 3 × ℝ
          let B := J × U
          let Ω := UnitAddCircle × B
          let η : Measure ℝ := volume.restrict (Set.Icc 0 1)
          have hηprob : IsProbabilityMeasure η := by
            constructor
            simp [η, Real.volume_Icc]
          letI : IsProbabilityMeasure η := hηprob
          let ξ : Measure (ZMod 3) := (PMF.uniformOfFintype (ZMod 3)).toMeasure
          let ζ : Measure U := ξ.prod η
          let β : Measure B := (Measure.infinitePi (fun _ : ℤ => ν)).prod ζ
          have hcircleprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
            constructor
            simp [AddCircle.measure_univ]
          letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := hcircleprob
          let P : Measure Ω := (volume : Measure UnitAddCircle).prod β
          let P0 : Measure Ω := (Measure.dirac (0 : UnitAddCircle)).prod β
          let shiftJ : ℤ → J → J := fun k x n => x (n + k)
          let shiftU : ℤ → U → U := fun k u =>
            (u.1 + (k : ZMod 3), u.2)
          let shiftB : ℤ → B → B := fun k b => (shiftJ k b.1, shiftU k b.2)
          have hshiftJm : Measurable (Function.uncurry shiftJ) := by
            apply measurable_pi_iff.mpr
            intro n
            have he : Measurable (fun p : ℤ × J => p.2 p.1) :=
              measurable_from_prod_countable_right (fun k => measurable_pi_apply k)
            exact he.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
          have hshiftUm : Measurable (Function.uncurry shiftU) := by
            change Measurable (fun p : ℤ × (ZMod 3 × ℝ) => (p.2.1 + (p.1 : ZMod 3), p.2.2))
            fun_prop
          have hshiftBm : Measurable (Function.uncurry shiftB) := by
            exact (hshiftJm.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
              (hshiftUm.comp (measurable_fst.prodMk measurable_snd.snd))
          have hshiftBzero (b : B) : shiftB 0 b = b := by
            rcases b with ⟨x, p, y⟩
            simp [shiftB, shiftJ, shiftU]
          have hshiftBadd (k l : ℤ) (b : B) : shiftB (k + l) b = shiftB k (shiftB l b) := by
            rcases b with ⟨x, p, y⟩
            simp [shiftB, shiftJ, shiftU, add_assoc, add_left_comm, add_comm]
          have hshiftJP (k : ℤ) : MeasurePreserving (shiftJ k)
              (Measure.infinitePi (fun _ : ℤ => ν)) (Measure.infinitePi (fun _ : ℤ => ν)) := by
            refine ⟨hshiftJm.comp (measurable_const.prodMk measurable_id), ?_⟩
            have he : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => Equitable.Plane)
                (Equiv.addRight (-k)) : J → J) = shiftJ k := by
              funext x n
              simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
              rw [← heq_iff_eq, eqRec_heq_iff]
              simp [shiftJ]
            simpa only [he] using
              Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => ν) (Equiv.addRight (-k))
          have hphaseP (k : ℤ) : MeasurePreserving (fun p : ZMod 3 => p + k) ξ ξ := by
            refine ⟨by fun_prop, ?_⟩
            apply Measure.ext_of_singleton
            intro p
            rw [Measure.map_apply (by fun_prop) (measurableSet_singleton p)]
            have he : (fun a : ZMod 3 => a + k) ⁻¹' {p} = {p - k} := by
              ext a
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              exact eq_sub_iff_add_eq.symm
            rw [he]
            simp [ξ, PMF.toMeasure_apply_singleton]
          have hshiftUP (k : ℤ) : MeasurePreserving (shiftU k) ζ ζ := by
            exact (hphaseP k).prod (MeasurePreserving.id η)
          have hshiftBP (k : ℤ) : MeasurePreserving (shiftB k) β β := by
            exact (hshiftJP k).prod (hshiftUP k)
          let cval : UnitAddCircle → ℝ := fun x => (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)
          have hcvalm : Measurable cval :=
            measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
          have hcval0 : cval 0 = 0 := by
            dsimp [cval]
            simpa using AddCircle.equivIco_coe_of_mem (p := (1 : ℝ))
              (a := (0 : ℝ)) (y := (0 : ℝ)) (by norm_num)
          have hcvalrange (x : UnitAddCircle) : 0 ≤ cval x ∧ cval x < 1 := by
            simpa [cval] using (AddCircle.equivIco (1 : ℝ) 0 x).property
          have hcvalcoe (x : UnitAddCircle) : ((cval x : ℝ) : UnitAddCircle) = x :=
            AddCircle.coe_equivIco
          have hcvaladd (x : UnitAddCircle) (t : ℝ) :
              cval (x + (t : UnitAddCircle)) = Int.fract (cval x + t) := by
            rw [← hcvalcoe x, ← AddCircle.coe_add]
            simpa [cval] using AddCircle.coe_equivIco_mk_apply (1 : ℝ) (cval x + t)
          let cut : ℝ → ℝ → UnitAddCircle → ℤ := fun lam t x => ⌊cval x + lam * t⌋
          have hcut0 (lam : ℝ) (x : UnitAddCircle) : cut lam 0 x = 0 := by
            apply Int.floor_eq_iff.mpr
            simpa [cut] using hcvalrange x
          have hcutadd (lam s t : ℝ) (x : UnitAddCircle) :
              cut lam (s + t) x = cut lam s (x + ((lam * t : ℝ) : UnitAddCircle)) + cut lam t x := by
            dsimp [cut]
            rw [hcvaladd]
            have he : cval x + lam * (s + t) =
                (Int.fract (cval x + lam * t) + lam * s) + (⌊cval x + lam * t⌋ : ℤ) := by
              rw [Int.fract]
              ring
            rw [he, Int.floor_add_intCast]
          let flow (lam : ℝ) : PalmQueueing.Palm.Flow Ω := {
            toFun := fun t ω =>
              (ω.1 + ((lam * t : ℝ) : UnitAddCircle), shiftB (cut lam t ω.1) ω.2)
            measurable_uncurry := by
              change Measurable (fun p : ℝ × (UnitAddCircle × B) =>
                (p.2.1 + ((lam * p.1 : ℝ) : UnitAddCircle), shiftB (cut lam p.1 p.2.1) p.2.2))
              refine Measurable.prodMk (by fun_prop) ?_
              exact hshiftBm.comp (((hcvalm.comp measurable_snd.fst).add
                (measurable_const.mul measurable_fst)).floor.prodMk measurable_snd.snd)
            measurable' := by
              intro t
              change Measurable (fun p : UnitAddCircle × B =>
                (p.1 + ((lam * t : ℝ) : UnitAddCircle), shiftB (cut lam t p.1) p.2))
              refine Measurable.prodMk (by fun_prop) ?_
              exact hshiftBm.comp (((hcvalm.comp measurable_fst).add measurable_const).floor.prodMk
                measurable_snd)
            map_zero := by
              funext ω
              simp [hcut0, hshiftBzero]
            map_add := by
              intro s t
              funext ω
              simp only [Function.comp_apply, hcutadd, hshiftBadd]
              congr 1
              simp [mul_add, AddCircle.coe_add, add_assoc, add_left_comm, add_comm] }
          have hflowP (lam t : ℝ) : Measure.map (flow lam t) P = P := by
            have h : MeasurePreserving
                (fun ω : UnitAddCircle × B =>
                  (ω.1 + ((lam * t : ℝ) : UnitAddCircle), shiftB (cut lam t ω.1) ω.2)) P P := by
              change MeasurePreserving _ ((volume : Measure UnitAddCircle).prod β)
                ((volume : Measure UnitAddCircle).prod β)
              apply (measurePreserving_add_right (volume : Measure UnitAddCircle)
                ((lam * t : ℝ) : UnitAddCircle)).skew_product
                (g := fun x b => shiftB (cut lam t x) b)
              · exact hshiftBm.comp
                  ((((hcvalm.comp measurable_fst).add measurable_const).floor).prodMk measurable_snd)
              · exact Filter.Eventually.of_forall (fun x => (hshiftBP (cut lam t x)).map_eq)
            exact h.map_eq
          let N (lam : ℝ) (hlam : 0 < lam) : PalmQueueing.Palm.PointProcess Ω := {
            T := fun n ω => ((n : ℝ) - cval ω.1) / lam
            measurable_T := fun n => ((measurable_const.sub
              (hcvalm.comp measurable_fst)).div_const _)
            strictMono := by
              intro ω a b hab
              apply div_lt_div_of_pos_right _ hlam
              apply sub_lt_sub_right
              exact_mod_cast hab
            zero_le := by
              intro ω
              simp only [Int.cast_zero]
              exact div_nonpos_of_nonpos_of_nonneg (by linarith [hcvalrange ω.1]) hlam.le
            lt_one := by
              intro ω
              simp only [Int.cast_one]
              exact div_pos (by linarith [hcvalrange ω.1]) hlam
            tendsto_atTop := by
              intro ω
              simpa only [sub_eq_add_neg] using
                ((tendsto_intCast_atTop_atTop (R := ℝ)).atTop_add
                  (tendsto_const_nhds : Tendsto (fun _ : ℤ => -cval ω.1) atTop (𝓝 (-cval ω.1)))).atTop_div_const hlam
            tendsto_atBot := by
              intro ω
              simpa only [sub_eq_add_neg] using
                ((tendsto_intCast_atBot_iff.mpr tendsto_id : Tendsto (fun n : ℤ => (n : ℝ)) atBot atBot).atBot_add
                  (tendsto_const_nhds : Tendsto (fun _ : ℤ => -cval ω.1) atBot (𝓝 (-cval ω.1)))).atBot_div_const hlam }
          have hNshift (lam : ℝ) (hlam : 0 < lam) (t : ℝ) (ω : Ω) (n : ℤ) :
              (N lam hlam).T n (flow lam t ω) =
                (N lam hlam).T (n + cut lam t ω.1) ω - t := by
            dsimp [N, flow]
            rw [hcvaladd, Int.fract]
            dsimp [cut]
            push_cast
            field_simp
            rw [Int.fract]
            ring
          have hNcomp (lam : ℝ) (hlam : 0 < lam) :
              (N lam hlam).Compatible (flow lam) := by
            intro t ω C hC
            unfold PalmQueueing.Palm.PointProcess.count
            have hp : MeasurableSet ((fun s : ℝ => s - t) ⁻¹' C) :=
              (measurable_id.sub_const t) hC
            rw [Measure.sum_apply _ hC, Measure.sum_apply _ hp]
            simp_rw [Measure.dirac_apply' _ hC, Measure.dirac_apply' _ hp, hNshift]
            exact (Equiv.addRight (cut lam t ω.1)).tsum_eq
              (fun n => C.indicator (fun _ => (1 : ℝ≥0∞)) ((N lam hlam).T n ω - t))
          have hNarrival (lam : ℝ) (hlam : 0 < lam) (ω : Ω) (k : ℤ) :
              flow lam ((N lam hlam).T k ω) ω = (0, shiftB k ω.2) := by
            have hk : lam * ((N lam hlam).T k ω) = (k : ℝ) - cval ω.1 := by
              dsimp [N]
              field_simp
            change (ω.1 + ((lam * ((N lam hlam).T k ω) : ℝ) : UnitAddCircle),
              shiftB (cut lam ((N lam hlam).T k ω) ω.1) ω.2) = _
            rw [hk]
            have hc : cut lam ((N lam hlam).T k ω) ω.1 = k := by
              dsimp [cut]
              rw [hk]
              simp
            rw [hc]
            congr 1
            rw [AddCircle.coe_sub, hcvalcoe]
            simp
          let ze : ℤ ≃ AddSubgroup.zmultiples (1 : ℝ) := Equiv.ofBijective
            (fun n => ⟨(n : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩⟩)
            ⟨by intro i j h; exact Int.cast_injective (congrArg Subtype.val h),
              by
                intro x
                obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
                refine ⟨n, Subtype.ext ?_⟩
                simpa using hn⟩
          have hperiod (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
              (∫⁻ c : UnitAddCircle, ∑' n : ℤ, f ((n : ℝ) - cval c)) = ∫⁻ x : ℝ, f x := by
            rw [← UnitAddCircle.lintegral_preimage 0]
            have he (u : ℝ) : (∑' n : ℤ, f ((n : ℝ) - cval (u : UnitAddCircle))) =
                ∑' n : ℤ, f ((n : ℝ) - u) := by
              have hc : cval (u : UnitAddCircle) = Int.fract u := by
                simpa [cval] using AddCircle.coe_equivIco_mk_apply (1 : ℝ) u
              rw [hc]
              calc
                _ = ∑' n : ℤ, f (((n + ⌊u⌋ : ℤ) : ℝ) - u) := by
                  apply tsum_congr
                  intro n
                  congr 1
                  rw [Int.fract]
                  push_cast
                  ring
                _ = _ := (Equiv.addRight ⌊u⌋).tsum_eq (fun n : ℤ => f ((n : ℝ) - u))
            simp_rw [he]
            simp only [zero_add]
            rw [lintegral_tsum (f := fun n : ℤ => fun u : ℝ => f ((n : ℝ) - u))
              (fun n => (hf.comp (measurable_const.sub measurable_id)).aemeasurable)]
            have hd := (isAddFundamentalDomain_Ioc (T := (1 : ℝ)) (by norm_num) 0).lintegral_eq_tsum''
              (fun x : ℝ => f (-x))
            have hd' : (∫⁻ x : ℝ, f (-x)) =
                ∑' n : ℤ, ∫⁻ u in Set.Ioc (0 : ℝ) 1, f (-((n : ℝ) + u)) := by
              have hh := hd.trans ((ze.tsum_eq _).symm)
              change (∫⁻ x : ℝ, f (-x)) =
                ∑' n : ℤ, ∫⁻ u in Set.Ioc (0 : ℝ) (0 + 1), f (-((n : ℝ) + u)) at hh
              simpa only [zero_add] using hh
            calc
              _ = ∑' n : ℤ, ∫⁻ u in Set.Ioc (0 : ℝ) 1, f (-((n : ℝ) + u)) := by
                symm
                convert (Equiv.neg ℤ).tsum_eq
                  (fun n : ℤ => ∫⁻ u in Set.Ioc (0 : ℝ) 1, f ((n : ℝ) - u)) using 1
                simp only [Equiv.neg_apply, Int.cast_neg, neg_add_rev, sub_eq_add_neg, add_comm]
              _ = ∫⁻ x : ℝ, f (-x) := hd'.symm
              _ = _ := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hf
          have hcountint (lam t : ℝ) (hlam : 0 < lam) :
              (∫⁻ c : UnitAddCircle, ∑' n : ℤ,
                (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞))
                  (((n : ℝ) - cval c) / lam)) = ENNReal.ofReal (lam * t) := by
            have he (y : ℝ) : (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) (y / lam) =
                (Set.Ioc (0 : ℝ) (lam * t)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
              have hi : y / lam ∈ Set.Ioc (0 : ℝ) t ↔ y ∈ Set.Ioc (0 : ℝ) (lam * t) := by
                simp only [Set.mem_Ioc, div_pos_iff_of_pos_right hlam, div_le_iff₀ hlam, mul_comm t lam]
              simp only [Set.indicator_apply, hi]
            simp_rw [he]
            rw [hperiod _ (measurable_const.indicator measurableSet_Ioc)]
            simp [lintegral_indicator, Real.volume_Ioc]
          have hP0A (A : Set Ω) (hA : MeasurableSet A) :
              P0 A = ∫⁻ b : B, A.indicator (fun _ => (1 : ℝ≥0∞)) (0, b) ∂β := by
            change ((Measure.dirac (0 : UnitAddCircle)).prod β) A = _
            rw [Measure.dirac_prod, Measure.map_apply (f := Prod.mk (0 : UnitAddCircle)) (by fun_prop) hA]
            have hpre : MeasurableSet (Prod.mk (0 : UnitAddCircle) ⁻¹' A) :=
              (show Measurable (Prod.mk (0 : UnitAddCircle)) from by fun_prop) hA
            simpa only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply] using
              (lintegral_indicator_one (μ := β) hpre).symm
          have hpalm (lam : ℝ) (hlam : 0 < lam) :
              PalmQueueing.Palm.IsPalmProbability (flow lam) (N lam hlam) P P0 lam := by
            refine ⟨inferInstance, ?_⟩
            intro A hA t ht
            simp_rw [hNarrival]
            have hAm : Measurable (fun b : B => A.indicator (fun _ => (1 : ℝ≥0∞)) (0, b)) :=
              (measurable_const.indicator hA).comp (measurable_const.prodMk measurable_id)
            have hterm (n : ℤ) : Measurable (fun ω : Ω =>
                (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) ((N lam hlam).T n ω) *
                A.indicator (fun _ => (1 : ℝ≥0∞)) (0, shiftB n ω.2)) := by
              apply Measurable.mul
              · exact (measurable_const.indicator measurableSet_Ioc).comp ((N lam hlam).measurable_T n)
              · exact hAm.comp ((hshiftBP n).measurable.comp measurable_snd)
            rw [lintegral_tsum (fun n => (hterm n).aemeasurable)]
            have hi (n : ℤ) : (∫⁻ ω : Ω,
                (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) ((N lam hlam).T n ω) *
                A.indicator (fun _ => (1 : ℝ≥0∞)) (0, shiftB n ω.2) ∂P) =
                (∫⁻ c : UnitAddCircle,
                  (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) (((n : ℝ) - cval c) / lam)) * P0 A := by
              rw [lintegral_prod _ (hterm n).aemeasurable]
              change (∫⁻ c : UnitAddCircle, ∫⁻ b : B,
                (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) (((n : ℝ) - cval c) / lam) *
                A.indicator (fun _ => (1 : ℝ≥0∞)) (0, shiftB n b) ∂β) = _
              have hi' (c : UnitAddCircle) : (∫⁻ b : B,
                  (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) (((n : ℝ) - cval c) / lam) *
                  A.indicator (fun _ => (1 : ℝ≥0∞)) (0, shiftB n b) ∂β) =
                  (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) (((n : ℝ) - cval c) / lam) * P0 A :=
                (lintegral_const_mul _ (hAm.comp (hshiftBP n).measurable)).trans
                  (congrArg (fun v => (Set.Ioc (0 : ℝ) t).indicator
                    (fun _ => (1 : ℝ≥0∞)) (((n : ℝ) - cval c) / lam) * v)
                    (((hshiftBP n).lintegral_comp hAm).trans (hP0A A hA).symm))
              exact (lintegral_congr hi').trans (lintegral_mul_const _
                ((measurable_const.indicator measurableSet_Ioc).comp
                  ((measurable_const.sub hcvalm).div_const lam)))
            simp_rw [hi]
            rw [ENNReal.tsum_mul_right]
            rw [← lintegral_tsum (f := fun n : ℤ => fun c : UnitAddCircle =>
              (Set.Ioc (0 : ℝ) t).indicator (fun _ => (1 : ℝ≥0∞)) (((n : ℝ) - cval c) / lam)) (fun n =>
              ((measurable_const.indicator measurableSet_Ioc).comp
                ((measurable_const.sub hcvalm).div_const lam)).aemeasurable)]
            rw [hcountint lam t hlam]
          have hintensity (lam : ℝ) (hlam : 0 < lam) :
              PalmQueueing.Palm.IsIntensity (N lam hlam) P lam := by
            refine ⟨hlam, ?_⟩
            have hh := (hpalm lam hlam).2 Set.univ MeasurableSet.univ 1 zero_lt_one
            simpa [PalmQueueing.Palm.PointProcess.count, Measure.sum_apply,
              Measure.dirac_apply', Pi.one_def] using hh
          let projJ : Ω → J := fun ω => ω.2.1
          have hprojJ : Measure.map projJ P0 =
              Measure.infinitePi (fun _ : ℤ => ν) := by
            calc
              _ = Measure.map Prod.fst (Measure.map Prod.snd P0) :=
                (Measure.map_map measurable_fst measurable_snd).symm
              _ = _ := by
                dsimp only [P0, β]
                simp [Measure.map_snd_prod, Measure.map_fst_prod]
          have hprojection : Measurable projJ := measurable_snd.fst
          let A : M.InputFamily Ω := {
            input := fun l => {
              renewal := {
                palm := {
                  θ := flow l.val
                  N := N l.val l.property
                  P := P
                  P0 := P0
                  lam := l.val
                  isProb := inferInstance
                  invariant := hflowP l.val
                  compatible := hNcomp l.val l.property
                  intensity := hintensity l.val l.property
                  palm := hpalm l.val l.property }
                mark := fun n ω => g (ω.2.1 n)
                marks_shift := by
                  constructor
                  · intro n
                    exact hgmeas.comp ((measurable_pi_apply n).comp measurable_snd.fst)
                  · intro n k ω
                    change g ((flow l.val ((N l.val l.property).T k ω) ω).2.1 n) =
                      g (ω.2.1 (n + k))
                    rw [hNarrival l.val l.property]
                gapLaw := Measure.dirac l.val⁻¹
                markLaw := M.orderLaw
                gap_probability := inferInstance
                mark_probability := by
                  rw [horder]
                  exact Measure.isProbabilityMeasure_map hgmeas.aemeasurable
                gap_positive := by
                  simp [l.property]
                gap_integrable := integrable_dirac (by simp)
                gap_mean := by simp
                at_arrival := by
                  change ∀ᵐ ω ∂(Measure.dirac (0 : UnitAddCircle)).prod β,
                    ((0 : ℤ) - cval ω.1) / l.val = 0
                  have hpred : MeasurableSet {ω : Ω | ((0 : ℤ) - cval ω.1) / l.val = 0} :=
                    measurableSet_eq_fun
                      ((measurable_const.sub (hcvalm.comp measurable_fst)).div_const _) measurable_const
                  rw [Measure.dirac_prod, ae_map_iff (f := Prod.mk (0 : UnitAddCircle)) (by fun_prop) hpred]
                  exact Filter.Eventually.of_forall (fun b => by
                    simp only [Prod.fst, Int.cast_zero, hcval0, sub_self, zero_div])
                measurable_sequence := by
                  apply measurable_pi_iff.mpr
                  intro n
                  exact (((N l.val l.property).measurable_T (n + 1)).sub
                    ((N l.val l.property).measurable_T n)).prodMk
                    (hgmeas.comp ((measurable_pi_apply n).comp measurable_snd.fst))
                renewal_law := by
                  have ht (n : ℤ) (ω : Ω) :
                      (N l.val l.property).T (n + 1) ω - (N l.val l.property).T n ω = l.val⁻¹ := by
                    dsimp [N]
                    push_cast
                    field_simp
                    ring
                  simp_rw [ht]
                  have hmarg : Measure.map (fun x : Equitable.Plane => (l.val⁻¹, g x)) ν =
                      (Measure.dirac l.val⁻¹).prod M.orderLaw := by
                    rw [horder, Measure.dirac_prod, Measure.map_map (by fun_prop) hgmeas]
                    rfl
                  calc
                    _ = Measure.map (fun x : J => fun n : ℤ => (l.val⁻¹, g (x n)))
                          (Measure.map projJ P0) := by
                      have hseq : Measurable (fun x : J => fun n : ℤ => (l.val⁻¹, g (x n))) :=
                        measurable_pi_iff.mpr (fun n => measurable_const.prodMk
                          (hgmeas.comp (measurable_pi_apply n)))
                      exact (Measure.map_map hseq hprojection).symm
                    _ = _ := by
                      rw [hprojJ]
                      have hh := Measure.infinitePi_map_pi (μ := fun _ : ℤ => ν)
                        (f := fun _ : ℤ => fun x : Equitable.Plane => (l.val⁻¹, g x)) (fun _ => by fun_prop)
                      simpa only [hmarg] using hh }
              mark_law := rfl }
            intensity := fun _ => rfl }
          let busy : Equitable.Plane → ℝ := fun x => 1 + 3 * ρ x
          have hbusypos (x : Equitable.Plane) : 0 < busy x := by
            dsimp [busy, ρ]
            positivity
          let coeff : ℝ → Equitable.Plane → ℝ → ℝ := fun d x s =>
            max 0 (min 1 (min ((s - d) / ρ x) ((d + busy x - s) / ρ x)))
          let pos : ℝ → Equitable.Plane → ℝ → Equitable.Plane := fun d x s =>
            M.spatial.x0 + coeff d x s • (x - M.spatial.x0)
          let trip : ℤ → ℝ → Equitable.Plane → DepotTour Equitable.Plane := fun j d x => {
            orders := [j]
            departure := d
            returned := d + busy x
            start := fun _ => d + ρ x
            position := pos d x }
          have hposLip (d : ℝ) (x : Equitable.Plane) : LipschitzWith 1 (pos d x) := by
            by_cases hx : x = M.spatial.x0
            · subst x
              simpa [pos] using (LipschitzWith.const' M.spatial.x0 :
                LipschitzWith 1 (fun _ : ℝ => M.spatial.x0))
            have hr : 0 < ρ x := by
              dsimp [ρ]
              exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)
            let C : NNReal := Real.toNNReal (1 / ρ x)
            have hleft : LipschitzWith C (fun s : ℝ => (s - d) / ρ x) := by
              apply LipschitzWith.of_dist_le'
              intro s t
              simp only [Real.dist_eq]
              rw [← sub_div, show s - d - (t - d) = s - t by ring,
                abs_div, abs_of_pos hr]
              exact le_of_eq (by ring)
            have hright : LipschitzWith C (fun s : ℝ => (d + busy x - s) / ρ x) := by
              apply LipschitzWith.of_dist_le'
              intro s t
              simp only [Real.dist_eq]
              rw [← sub_div, show d + busy x - s - (d + busy x - t) = t - s by ring,
                abs_div, abs_of_pos hr, abs_sub_comm t s]
              exact le_of_eq (by ring)
            have hc : LipschitzWith C (coeff d x) := by
              simpa only [coeff, max_self] using
                (LipschitzWith.const' (0 : ℝ) : LipschitzWith C (fun _ : ℝ => (0 : ℝ))).max
                  ((LipschitzWith.const' (1 : ℝ) : LipschitzWith C (fun _ : ℝ => (1 : ℝ))).min
                    (hleft.min hright))
            apply LipschitzWith.mk_one
            intro s t
            have hb := hc.dist_le_mul s t
            have hC : (C : ℝ) = 1 / ρ x := Real.coe_toNNReal _ (by positivity)
            rw [hC, Real.dist_eq, Real.dist_eq] at hb
            calc
              dist (pos d x s) (pos d x t) = |coeff d x s - coeff d x t| * ρ x := by
                dsimp [pos, ρ]
                rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
              _ ≤ ((1 / ρ x) * |s - t|) * ρ x := mul_le_mul_of_nonneg_right hb hr.le
              _ = dist s t := by rw [Real.dist_eq]; field_simp
          have hposdep (d : ℝ) (x : Equitable.Plane) : pos d x d = M.spatial.x0 := by
            have hr : 0 ≤ ρ x := norm_nonneg _
            have hb := (hbusypos x).le
            simp only [pos, coeff, sub_self, zero_div]
            have hh : 0 ≤ (d + busy x - d) / ρ x := div_nonneg (by linarith) hr
            rw [min_eq_left hh, min_eq_right zero_le_one, max_self, zero_smul, add_zero]
          have hposret (d : ℝ) (x : Equitable.Plane) : pos d x (d + busy x) = M.spatial.x0 := by
            have hr : 0 ≤ ρ x := norm_nonneg _
            have hb := (hbusypos x).le
            simp only [pos, coeff, sub_self, zero_div]
            have hh : 0 ≤ (d + busy x - d) / ρ x := div_nonneg (by linarith) hr
            rw [min_eq_right hh, min_eq_right zero_le_one, max_self, zero_smul, add_zero]
          have hposservice (d : ℝ) (x : Equitable.Plane) (s : ℝ)
              (hs : s ∈ Set.Icc (d + ρ x) (d + ρ x + (1 + ρ x))) : pos d x s = x := by
            by_cases hx : x = M.spatial.x0
            · subst x; simp [pos]
            have hr : 0 < ρ x := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
            have hleft : 1 ≤ (s - d) / ρ x := (le_div_iff₀ hr).mpr (by linarith [hs.1])
            have hright : 1 ≤ (d + busy x - s) / ρ x := by
              apply (le_div_iff₀ hr).mpr
              dsimp [busy]
              linarith [hs.2]
            have hc : coeff d x s = 1 := by
              dsimp [coeff]
              rw [min_eq_left (le_min hleft hright)]
              norm_num
            simp [pos, hc]
          have htrip (r : ℤ → Request Equitable.Plane) (j : ℤ) (d : ℝ)
              (ha : (r j).arrival ≤ d)
              (hs : ((r j).duration : ℝ) = 1 + ρ (r j).location) :
              (trip j d (r j).location).Feasible M.spatial.x0 1 1 r := by
            refine ⟨by simp [trip], by simp [trip], by simp [trip],
              by dsimp [trip]; linarith [hbusypos (r j).location], ?_,
              hposdep _ _, hposret _ _, ?_, ?_, ?_⟩
            · intro k hk
              simp only [trip, List.mem_singleton] at hk
              subst k
              exact ha
            · simpa only [Real.toNNReal_one] using (hposLip d (r j).location).lipschitzOnWith
            · intro i
              have hget : (trip j d (r j).location).orders.get i = j := by simp [trip]
              simp only [hget]
              refine ⟨by dsimp [trip]; exact le_add_of_nonneg_right (norm_nonneg _), ?_, ?_⟩
              · change d + ρ (r j).location + ((r j).duration : ℝ) ≤ d + busy (r j).location
                rw [hs]
                dsimp [busy]
                have : 0 ≤ ρ (r j).location := norm_nonneg _
                linarith
              · intro s hsi
                apply hposservice
                simpa [trip, hs] using hsi
            · intro i k hik
              have hi := i.isLt
              have hk := k.isLt
              simp only [trip, List.length_singleton] at hi hk
              omega
          let block : ZMod 3 → ℤ → ℤ := fun p j => 3 * ((j + (p.val : ℤ)) / 3) - p.val
          have hblockrange (p : ZMod 3) (j : ℤ) : block p j ≤ j ∧ j ≤ block p j + 2 := by
            dsimp [block]
            omega
          have hblockof (p : ZMod 3) (j k : ℤ)
              (hk : block p j ≤ k ∧ k ≤ block p j + 2) : block p k = block p j := by
            dsimp [block] at *
            omega
          have hblockshift (p : ZMod 3) (j k : ℤ) :
              block (p + k) j + k = block p (j + k) := by
            have hh := congrArg (fun a : ZMod 3 => (a.val : ℤ))
              (show (((p.val : ℤ) + k : ℤ) : ZMod 3) = p + (k : ZMod 3) by simp)
            rw [ZMod.val_intCast] at hh
            dsimp [block]
            rw [← hh]
            omega
          let priority : (ℤ → Request Equitable.Plane) → ℝ → ℤ → ℕ := fun r z j =>
            if z < ρ (r j).location / bbar then 0 else 1
          let before : (ℤ → Request Equitable.Plane) → ℝ → ℤ → ℤ → Prop := fun r z i j =>
            priority r z i < priority r z j ∨ (priority r z i = priority r z j ∧ i < j)
          have hbefore_irrefl (r : ℤ → Request Equitable.Plane) (z : ℝ) (j : ℤ) :
              ¬ before r z j j := by dsimp [before]; omega
          have hbefore_trans (r : ℤ → Request Equitable.Plane) (z : ℝ) (i j k : ℤ) :
              before r z i j → before r z j k → before r z i k := by dsimp [before]; omega
          have hbefore_total (r : ℤ → Request Equitable.Plane) (z : ℝ) (i j : ℤ) (hij : i ≠ j) :
              before r z i j ∨ before r z j i := by dsimp [before]; omega
          let prework : (ℤ → Request Equitable.Plane) → U → ℤ → ℝ := fun r u j =>
            ∑ k ∈ Finset.Icc (block u.1 j) (block u.1 j + 2),
              if before r u.2 k j then busy (r k).location else 0
          have hprework_nonneg (r : ℤ → Request Equitable.Plane) (u : U) (j : ℤ) : 0 ≤ prework r u j := by
            apply Finset.sum_nonneg
            intro k hk
            split_ifs
            · exact (hbusypos _).le
            · exact le_rfl
          let W : (ℤ → Request Equitable.Plane) → ℤ → ℝ≥0∞ := fun r b =>
            ⨆ h : ℕ, ENNReal.ofReal
              ((∑ k ∈ Finset.range (3 * h), busy (r (b - 1 - k)).location) -
                ((r (b + 2)).arrival - (r (b + 2 - (3 * h : ℕ))).arrival))
          let depart : (ℤ → Request Equitable.Plane) → U → ℤ → ℝ := fun r u j =>
            (r (block u.1 j + 2)).arrival + (W r (block u.1 j)).toReal + prework r u j
          let sched : (ℤ → Request Equitable.Plane) → U → RoutingSchedule Equitable.Plane M.spatial.m := fun r u => {
            tour := fun _ j => if W r (block u.1 j) < ⊤ then
              some (trip j (depart r u j) (r j).location) else none }
          have hdepart_after (r : ℤ → Request Equitable.Plane) (u : U) (j : ℤ)
              (hr : IsRequestStream r) : (r j).arrival ≤ depart r u j := by
            have hj := (hblockrange u.1 j).2
            have ha := hr.1.monotone hj
            have hW := ENNReal.toReal_nonneg (a := W r (block u.1 j))
            have hp := hprework_nonneg r u j
            dsimp [depart]
            linarith
          have hseq_bound (a b : ℕ → ℝ) (D C : ℝ) (hD : 0 < D)
              (ha : Monotone a) (hb : ∀ n, 0 ≤ b n)
              (hd : ∀ n, b (n + 1) ≤ b n + C - D * a n) : ∀ n, a n ≤ C / D := by
            intro n
            by_contra hn
            have he : 0 < D * a n - C := by
              have ht' : C < a n * D := by
                exact (div_lt_iff₀ hD).mp (lt_of_not_ge hn)
              nlinarith
            have hi (k : ℕ) : b (n + k) ≤ b n - (k : ℝ) * (D * a n - C) := by
              induction k with
              | zero => simp
              | succ k ih =>
                have ht := hd (n + k)
                have hm' := ha (Nat.le_add_right n k)
                have hmul := mul_le_mul_of_nonneg_left hm' hD.le
                simp only [Nat.add_succ, Nat.cast_succ]
                nlinarith
            obtain ⟨k, hk⟩ := exists_nat_gt (b n / (D * a n - C))
            have ht := hi k
            have hh := hb (n + k)
            have hk' : b n < (k : ℝ) * (D * a n - C) := (div_lt_iff₀ he).mp hk
            linarith
          have hWcongr (r r' : ℤ → Request Equitable.Plane) (b : ℤ)
              (ha : ∀ j ≤ b + 2, (r j).arrival = (r' j).arrival ∧ (r j).location = (r' j).location) :
              W r b = W r' b := by
            dsimp [W]
            apply iSup_congr
            intro h
            have hsum : (∑ k ∈ Finset.range (3 * h), busy (r (b - 1 - k)).location) =
                ∑ k ∈ Finset.range (3 * h), busy (r' (b - 1 - k)).location := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [(ha (b - 1 - k) (by omega)).2]
            push_cast
            rw [hsum, (ha (b + 2) le_rfl).1, (ha (b + 2 - 3 * (h : ℤ)) (by omega)).1]
          have hdepart_congr (r r' : ℤ → Request Equitable.Plane) (u : U) (j : ℤ)
              (ha : ∀ k ≤ block u.1 j + 2,
                (r k).arrival = (r' k).arrival ∧ (r k).location = (r' k).location) :
              depart r u j = depart r' u j := by
            have hp : prework r u j = prework r' u j := by
              dsimp [prework]
              apply Finset.sum_congr rfl
              intro k hk
              have hkl := (ha k (Finset.mem_Icc.mp hk).2).2
              have hjl := (ha j (hblockrange u.1 j).2).2
              simp only [before, priority, hkl, hjl]
            dsimp [depart]
            rw [hp, hWcongr r r' (block u.1 j) ha, (ha (block u.1 j + 2) le_rfl).1]
          have hrelease (r : ℤ → Request Equitable.Plane) (u : U) (j : ℤ) :
              (r (block u.1 j + 2)).arrival ≤ depart r u j := by
            have hw := ENNReal.toReal_nonneg (a := W r (block u.1 j))
            have hp := hprework_nonneg r u j
            dsimp [depart]
            linarith
          have hhistory (r r' : ℤ → Request Equitable.Plane) (t : ℝ)
              (hh : arrivalHistory r t = arrivalHistory r' t) (j : ℤ) (ha : (r j).arrival ≤ t) :
              (r j).arrival = (r' j).arrival ∧ (r j).location = (r' j).location := by
            have hm' : (j, (r j).arrival, (r j).location) ∈ arrivalHistory r t := ⟨ha, rfl, rfl⟩
            rw [hh] at hm'
            exact hm'.2
          have hcopy (r r' : ℤ → Request Equitable.Plane) (u : U) (t : ℝ)
              (hr : IsRequestStream r) (hh : arrivalHistory r t = arrivalHistory r' t)
              (i : Fin M.spatial.m) (j : ℤ) (tr : DepotTour Equitable.Plane)
              (hs : (sched r u).tour i j = some tr) (hd : tr.departure ≤ t) :
              (sched r' u).tour i j = some tr := by
            dsimp only [sched] at hs ⊢
            split_ifs at hs with hq
            · have he := Option.some.inj hs
              subst tr
              have hend : (r (block u.1 j + 2)).arrival ≤ t := (hrelease r u j).trans hd
              have ha : ∀ k ≤ block u.1 j + 2,
                  (r k).arrival = (r' k).arrival ∧ (r k).location = (r' k).location := by
                intro k hk
                exact hhistory r r' t hh k ((hr.1.monotone hk).trans hend)
              have hw := hWcongr r r' (block u.1 j) ha
              rw [hw] at hq
              rw [if_pos hq, hdepart_congr r r' u j ha, (ha j (hblockrange u.1 j).2).2]
          have hgeometry (r : ℤ → Request Equitable.Plane) (u : U)
              (i : Fin M.spatial.m) (j : ℤ) (tr : DepotTour Equitable.Plane)
              (hs : (sched r u).tour i j = some tr) :
              tr.departure ≤ tr.returned ∧ ∀ a : Fin tr.orders.length, tr.departure ≤ tr.start a := by
            dsimp only [sched] at hs
            split_ifs at hs with hq
            · have he := Option.some.inj hs
              subst tr
              exact ⟨le_add_of_nonneg_right (hbusypos _).le,
                fun _ => le_add_of_nonneg_right (norm_nonneg _)⟩
          have hsame (r r' : ℤ → Request Equitable.Plane) (u : U) (t : ℝ)
              (hr : IsRequestStream r) (hr' : IsRequestStream r')
              (hh : arrivalHistory r t = arrivalHistory r' t) :
              (sched r u).SamePast (sched r' u) t := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro i d orders hd
              constructor
              · rintro ⟨j, tr, htr, he, ho⟩
                exact ⟨j, tr, hcopy r r' u t hr hh i j tr htr (by simpa [he] using hd), he, ho⟩
              · rintro ⟨j, tr, htr, he, ho⟩
                exact ⟨j, tr, hcopy r' r u t hr' hh.symm i j tr htr (by simpa [he] using hd), he, ho⟩
            · intro i j s hs
              constructor
              · rintro ⟨n, tr, htr, a, hj, ha⟩
                have hd := ((hgeometry r u i n tr htr).2 a).trans (by simpa [ha] using hs)
                exact ⟨n, tr, hcopy r r' u t hr hh i n tr htr hd, a, hj, ha⟩
              · rintro ⟨n, tr, htr, a, hj, ha⟩
                have hd := ((hgeometry r' u i n tr htr).2 a).trans (by simpa [ha] using hs)
                exact ⟨n, tr, hcopy r' r u t hr' hh.symm i n tr htr hd, a, hj, ha⟩
            · intro i s hs
              constructor
              · rintro ⟨n, tr, htr, ha⟩
                have hd := (hgeometry r u i n tr htr).1.trans (by simpa [ha] using hs)
                exact ⟨n, tr, hcopy r r' u t hr hh i n tr htr hd, ha⟩
              · rintro ⟨n, tr, htr, ha⟩
                have hd := (hgeometry r' u i n tr htr).1.trans (by simpa [ha] using hs)
                exact ⟨n, tr, hcopy r' r u t hr' hh.symm i n tr htr hd, ha⟩
            · intro i s x hs
              constructor
              · rintro ⟨n, tr, htr, ha, hx⟩
                exact ⟨n, tr, hcopy r r' u t hr hh i n tr htr (ha.1.trans hs), ha, hx⟩
              · rintro ⟨n, tr, htr, ha, hx⟩
                exact ⟨n, tr, hcopy r' r u t hr' hh.symm i n tr htr (ha.1.trans hs), ha, hx⟩
          let raw : RoutingRule Equitable.Plane U M.spatial.m := {
            run := sched
            stage := fun _ _ _ _ => 0 }
          have hraw : raw.Nonanticipative := by
            intro r r' u t n hr hr' hh hserv
            have hp := hsame r r' u t hr hr' hh
            change (sched r u).SameStagedPast (sched r' u) (fun _ _ => 0) (fun _ _ => 0) t n
            refine ⟨?_, ?_, hp.2.2.2⟩
            · intro e s hs
              cases e with
              | load i orders => exact hp.1 i s orders hs.le
              | start i j => exact hp.2.1 i j s hs.le
              | returned i => exact hp.2.2.1 i s hs.le
            · intro e k hk
              have he : (sched r u).Occurs e t ↔ (sched r' u).Occurs e t := by
                cases e with
                | load i orders => exact hp.1 i t orders le_rfl
                | start i j => exact hp.2.1 i j t le_rfl
                | returned i => exact hp.2.2.1 i t le_rfl
              exact and_congr he Iff.rfl
          have hbusymeas : Measurable busy := by dsimp [busy]; fun_prop
          have hρint : Integrable ρ ν := by
            apply (integrable_const (1 : ℝ)).mono' hρmeas.aestronglyMeasurable
            filter_upwards [hνmem] with x hx
            simpa only [ρ, Real.norm_eq_abs, abs_norm] using hnorm x hx
          have hρmean : (∫ x, ρ x ∂ν) = rbar := by
            change (∫ x, ρ x ∂(volume.restrict M.spatial.R).withDensity
              (fun x => ENNReal.ofReal (M.spatial.f x))) = rbar
            rw [integral_withDensity_eq_integral_toReal_smul₀
              hfint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
              (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem hmeas] with x hx
            rw [ENNReal.toReal_ofReal (hnonneg x hx), smul_eq_mul]
            dsimp [rbar, ρ]
            ring
          have hbusyint : Integrable busy ν :=
            (integrable_const 1).add (hρint.const_mul 3)
          have hbusymean : (∫ x, busy x ∂ν) = bbar := by
            rw [integral_add (integrable_const 1) (hρint.const_mul 3), integral_const_mul, hρmean]
            simp [bbar]
          have hbusybound : ∀ᵐ x ∂ν, 1 ≤ busy x ∧ busy x ≤ 4 := by
            filter_upwards [hνmem] with x hx
            have hn := norm_nonneg (x - M.spatial.x0)
            have hr := hnorm x hx
            dsimp [busy, ρ]
            constructor <;> linarith
          have hbbar_one : 1 ≤ bbar := by dsimp [bbar, rbar]; linarith
          let μJ : Measure J := Measure.infinitePi (fun _ : ℤ => ν)
          have hμJgood : ∀ᵐ x ∂μJ, ∀ j : ℤ, x j ∈ M.spatial.R := by
            rw [ae_all_iff]
            intro j
            exact (measurePreserving_eval_infinitePi (fun _ : ℤ => ν) j).quasiMeasurePreserving.ae hνmem
          have hcoordmean (j : ℤ) : (∫ x : J, busy (x j) ∂μJ) = bbar := by
            calc
              _ = ∫ y, busy y ∂Measure.map (fun x : J => x j) μJ :=
                (integral_map (measurable_pi_apply j).aemeasurable hbusymeas.aestronglyMeasurable).symm
              _ = _ := by rw [Measure.infinitePi_map_eval]; exact hbusymean
          have hcoordint (j : ℤ) : Integrable (fun x : J => busy (x j)) μJ :=
            by
              have hi : Integrable busy (Measure.map (fun x : J => x j) μJ) := by
                rw [Measure.infinitePi_map_eval]
                exact hbusyint
              exact hi.comp_measurable (measurable_pi_apply j)
          have hsubG (j : ℤ) : ProbabilityTheory.HasSubgaussianMGF
              (fun x : J => busy (x j) - bbar) 16 μJ := by
            have hb : ∀ᵐ x : J ∂μJ, busy (x j) - bbar ∈ Set.Icc (-4 : ℝ) 4 := by
              filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℤ => ν) j).quasiMeasurePreserving.ae hbusybound]
                with x hx
              exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hc : (∫ x : J, busy (x j) - bbar ∂μJ) = 0 := by
              rw [integral_sub (hcoordint j) (integrable_const _), hcoordmean]
              simp
            have hh := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
              ((hbusymeas.comp (measurable_pi_apply j)).sub_const bbar).aemeasurable hb hc
            norm_num at hh
            exact hh
          let Q : ℝ → J → ℤ → ℝ≥0∞ := fun lam x b =>
            ⨆ h : ℕ, ENNReal.ofReal
              ((∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam)
          have hQmeas (lam : ℝ) (b : ℤ) : Measurable (fun x : J => Q lam x b) := by
            apply Measurable.iSup
            intro h
            apply Measurable.ennreal_ofReal
            apply Measurable.sub _ measurable_const
            exact Finset.measurable_fun_sum _ (fun k hk => hbusymeas.comp (measurable_pi_apply _))
          let sampleReq : ℝ → Ω → ℤ → Request Equitable.Plane := fun lam ω j => {
            arrival := ((j : ℝ) - cval ω.1) / lam
            location := ω.2.1 j
            duration := Real.toNNReal (1 + ρ (ω.2.1 j)) }
          have hWQ (lam : ℝ) (ω : Ω) (b : ℤ) : W (sampleReq lam ω) b = Q lam ω.2.1 b := by
            dsimp [W, Q, sampleReq]
            apply iSup_congr
            intro h
            congr 1
            push_cast
            field_simp
            ring
          have hQmgf (lam : ℝ) (hlam : 0 < lam) (ha : 0 < 1 / lam - bbar) (b : ℤ) :
              let a := 1 / lam - bbar
              let θ := a / 16
              let q := Real.exp (-3 * a ^ 2 / 32)
              ∫⁻ x : J, ∑' h : ℕ, ENNReal.ofReal (Real.exp (θ *
                ((∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam))) ∂μJ
                ≤ (1 - ENNReal.ofReal q)⁻¹ := by
            dsimp only
            let a := 1 / lam - bbar
            let θ := a / 16
            let q := Real.exp (-3 * a ^ 2 / 32)
            have hInd : ProbabilityTheory.iIndepFun (fun j : ℤ => fun x : J => busy (x j) - bbar) μJ :=
              ProbabilityTheory.iIndepFun_infinitePi (fun j => hbusymeas.sub_const bbar)
            have hInd' : ProbabilityTheory.iIndepFun
                (fun k : ℕ => fun x : J => busy (x (b - 1 - k)) - bbar) μJ := by
              exact ProbabilityTheory.iIndepFun.precomp (g := fun k : ℕ => b - 1 - (k : ℤ))
                (by intro i j hij; dsimp at hij; omega) hInd
            have hterm (h : ℕ) :
                (∫⁻ x : J, ENNReal.ofReal (Real.exp (θ *
                  ((∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam))) ∂μJ) ≤
                  ENNReal.ofReal q ^ h := by
              have hs := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hInd'
                (c := fun _ => (16 : NNReal)) (s := Finset.range (3 * h))
                (fun k hk => hsubG (b - 1 - k))
              let f : J → ℝ := fun x => ∑ k ∈ Finset.range (3 * h), (busy (x (b - 1 - k)) - bbar)
              have hsplit (x : J) :
                  θ * ((∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam) =
                  -(3 * (h : ℝ)) * a * θ + θ * f x := by
                dsimp [f, a]
                rw [Finset.sum_sub_distrib]
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                push_cast
                ring
              calc
                _ = ENNReal.ofReal (Real.exp (-(3 * (h : ℝ)) * a * θ)) *
                    ENNReal.ofReal (ProbabilityTheory.mgf f μJ θ) := by
                  simp_rw [hsplit, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
                  rw [lintegral_const_mul _ (by fun_prop),
                    ← ofReal_integral_eq_lintegral_ofReal (hs.integrable_exp_mul θ)
                      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))]
                  rfl
                _ ≤ ENNReal.ofReal (Real.exp (-(3 * (h : ℝ)) * a * θ)) *
                    ENNReal.ofReal (Real.exp ((3 * (h : ℝ) * 16) * θ ^ 2 / 2)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  apply ENNReal.ofReal_le_ofReal
                  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_mul,
                    NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul, Nat.cast_ofNat] using hs.mgf_le θ
                _ = _ := by
                  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
                    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
                  congr 1
                  congr 1
                  dsimp [q, θ]
                  ring
            rw [lintegral_tsum (fun h => (by fun_prop : Measurable
              (fun x : J => ENNReal.ofReal (Real.exp ((1 / lam - bbar) / 16 *
                ((∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam))))).aemeasurable)]
            calc
              _ ≤ ∑' h : ℕ, ENNReal.ofReal q ^ h := ENNReal.tsum_le_tsum hterm
              _ = _ := ENNReal.tsum_geometric (ENNReal.ofReal q)
          let queueBound : ℝ → ℝ≥0∞ := fun lam =>
            ENNReal.ofReal (64 / (1 / lam - bbar)) *
              ((1 - ENNReal.ofReal (Real.exp (-3 * (1 / lam - bbar) ^ 2 / 32)))⁻¹) ^ (1 / 4 : ℝ)
          have hQbound (lam : ℝ) (hlam : 0 < lam) (ha : 0 < 1 / lam - bbar) (b : ℤ) :
              (∫⁻ x : J, Q lam x b ∂μJ) ≤ queueBound lam := by
            let a := 1 / lam - bbar
            let θ := a / 16
            let Y : J → ℝ≥0∞ := fun x => ∑' h : ℕ, ENNReal.ofReal (Real.exp (θ *
              ((∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam)))
            have hθ : 0 < θ := div_pos ha (by norm_num)
            have hYm : Measurable Y := by dsimp [Y]; fun_prop
            have hp (x : J) : Q lam x b ≤ ENNReal.ofReal (4 / θ) * Y x ^ (1 / 4 : ℝ) := by
              apply iSup_le
              intro h
              let s := (∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam
              have he : s ≤ (4 / θ) * Real.exp (θ * s / 4) := by
                have hh := Real.add_one_le_exp (θ * s / 4)
                have ht : 0 < θ / 4 := by positivity
                have hh' : s * (θ / 4) ≤ Real.exp (θ * s / 4) := by linarith
                have hh'' := (le_div_iff₀ ht).mpr hh'
                calc
                  s ≤ Real.exp (θ * s / 4) / (θ / 4) := hh''
                  _ = _ := by field_simp [hθ.ne']
              have hexp : ENNReal.ofReal (Real.exp (θ * s / 4)) =
                  ENNReal.ofReal (Real.exp (θ * s)) ^ (1 / 4 : ℝ) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul]
                congr 1
                ring
              calc
                ENNReal.ofReal s ≤ ENNReal.ofReal ((4 / θ) * Real.exp (θ * s / 4)) := ENNReal.ofReal_le_ofReal he
                _ = ENNReal.ofReal (4 / θ) * ENNReal.ofReal (Real.exp (θ * s)) ^ (1 / 4 : ℝ) := by
                  rw [ENNReal.ofReal_mul (by positivity), hexp]
                _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (ENNReal.le_tsum h) (by norm_num)) (by positivity)
            have hpint : (∫⁻ x : J, Y x ^ (1 / 4 : ℝ) ∂μJ) ≤
                (∫⁻ x : J, Y x ∂μJ) ^ (1 / 4 : ℝ) := by
              have hh := ENNReal.lintegral_mul_norm_pow_le (μ := μJ) (f := Y) (g := fun _ : J => (1 : ℝ≥0∞))
                hYm.aemeasurable aemeasurable_const (p := (1 / 4 : ℝ)) (q := (3 / 4 : ℝ))
                (by norm_num) (by norm_num) (by norm_num)
              simpa only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ, one_mul] using hh
            calc
              _ ≤ ∫⁻ x : J, ENNReal.ofReal (4 / θ) * Y x ^ (1 / 4 : ℝ) ∂μJ := lintegral_mono hp
              _ = ENNReal.ofReal (4 / θ) * ∫⁻ x : J, Y x ^ (1 / 4 : ℝ) ∂μJ :=
                lintegral_const_mul _ (hYm.pow_const _)
              _ ≤ ENNReal.ofReal (4 / θ) * (∫⁻ x : J, Y x ∂μJ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left hpint (by positivity)
              _ ≤ ENNReal.ofReal (4 / θ) *
                  ((1 - ENNReal.ofReal (Real.exp (-3 * a ^ 2 / 32)))⁻¹) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hQmgf lam hlam ha b) (by norm_num)) (by positivity)
              _ = _ := by
                have hc : 4 / θ = 64 / a := by dsimp [θ]; rw [div_div_eq_mul_div]; norm_num
                rw [hc]
          have hqueueBound_fin (lam : ℝ) (ha : 0 < 1 / lam - bbar) : queueBound lam < ⊤ := by
            dsimp only [queueBound]
            generalize he : 1 / lam - bbar = a at ha ⊢
            have hq : ENNReal.ofReal (Real.exp (-3 * a ^ 2 / 32)) < 1 := by
              have he : -3 * a ^ 2 / 32 < 0 := by have h := sq_pos_of_pos ha; linarith only [h]
              exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr he)
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
                (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq)).ne)
          have hQfin (lam : ℝ) (hlam : 0 < lam) (ha : 0 < 1 / lam - bbar) :
              ∀ᵐ x : J ∂μJ, ∀ b : ℤ, Q lam x b < ⊤ := by
            rw [ae_all_iff]
            intro b
            apply ae_lt_top (hQmeas lam b)
            exact (lt_of_le_of_lt (hQbound lam hlam ha b) (hqueueBound_fin lam ha)).ne
          let total : (ℤ → Request Equitable.Plane) → ℤ → ℝ := fun r b =>
            ∑ k ∈ Finset.Icc b (b + 2), busy (r k).location
          have htotal_nonneg (r : ℤ → Request Equitable.Plane) (b : ℤ) : 0 ≤ total r b := by
            exact Finset.sum_nonneg (fun k hk => (hbusypos _).le)
          have hprework_upper (r : ℤ → Request Equitable.Plane) (u : U) (j : ℤ) :
              prework r u j + busy (r j).location ≤ total r (block u.1 j) := by
            let F := Finset.Icc (block u.1 j) (block u.1 j + 2)
            let S := F.filter (fun k => before r u.2 k j)
            have hjF : j ∈ F := Finset.mem_Icc.mpr (hblockrange u.1 j)
            have hjS : j ∉ S := by simp [S, hbefore_irrefl]
            have hsub : insert j S ⊆ F := Finset.insert_subset hjF (Finset.filter_subset _ _)
            calc
              _ = ∑ k ∈ insert j S, busy (r k).location := by
                rw [Finset.sum_insert hjS]
                simp only [S, F, Finset.sum_filter, prework]
                exact add_comm _ _
              _ ≤ ∑ k ∈ F, busy (r k).location := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun k hk hks => (hbusypos _).le)
              _ = _ := rfl
          have hprework_order (r : ℤ → Request Equitable.Plane) (u : U) (i j : ℤ)
              (hb : block u.1 i = block u.1 j) (hij : before r u.2 i j) :
              prework r u i + busy (r i).location ≤ prework r u j := by
            let F := Finset.Icc (block u.1 i) (block u.1 i + 2)
            let S := F.filter (fun k => before r u.2 k i)
            let T := F.filter (fun k => before r u.2 k j)
            have hiF : i ∈ F := Finset.mem_Icc.mpr (hblockrange u.1 i)
            have hiS : i ∉ S := by simp [S, hbefore_irrefl]
            have hsub : insert i S ⊆ T := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact Finset.mem_filter.mpr ⟨hiF, hij⟩
              · rcases Finset.mem_filter.mp hk with ⟨hkF, hki⟩
                exact Finset.mem_filter.mpr ⟨hkF, hbefore_trans r u.2 k i j hki hij⟩
            calc
              _ = ∑ k ∈ insert i S, busy (r k).location := by
                rw [Finset.sum_insert hiS]
                simp only [S, F, Finset.sum_filter, prework]
                exact add_comm _ _
              _ ≤ ∑ k ∈ T, busy (r k).location := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun k hk hks => (hbusypos _).le)
              _ = _ := by simp only [T, F, Finset.sum_filter, prework, hb]
          have hIcc3 (b : ℤ) : Finset.Icc b (b + 2) = {b, b + 1, b + 2} := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
            omega
          have htotal3 (r : ℤ → Request Equitable.Plane) (b : ℤ) :
              total r b = busy (r b).location + busy (r (b + 1)).location + busy (r (b + 2)).location := by
            dsimp [total]
            rw [hIcc3]
            have h1 : b ≠ b + 1 := by omega
            have h2 : b ≠ b + 2 := by omega
            have h3 : b + 1 ≠ b + 2 := by omega
            simp [h1, h2, h3, add_assoc]
          let Bsum : J → ℤ → ℝ := fun x b => busy (x b) + busy (x (b + 1)) + busy (x (b + 2))
          have hQadj (lam : ℝ) (x : J) (b : ℤ) (hq : Q lam x (b + 3) < ⊤) :
              (Q lam x b).toReal + Bsum x b ≤ (Q lam x (b + 3)).toReal + 3 / lam := by
            let R := (Q lam x (b + 3)).toReal + 3 / lam - Bsum x b
            have hsum (h : ℕ) :
                (∑ k ∈ Finset.range (3 * (h + 1)), busy (x (b + 3 - 1 - k))) =
                Bsum x b + ∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k)) := by
              rw [show 3 * (h + 1) = 3 + 3 * h by omega, Finset.sum_range_add]
              have he (k : ℕ) : b + 3 - 1 - ((3 + k : ℕ) : ℤ) = b - 1 - k := by push_cast; ring
              simp_rw [he]
              congr 1
              have h0 : b + 3 - 1 - (0 : ℤ) = b + 2 := by ring
              have h1 : b + 3 - 1 - (1 : ℤ) = b + 1 := by ring
              have h2 : b + 3 - 1 - (2 : ℤ) = b := by ring
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
                Nat.cast_ofNat, h0, h1, h2, zero_add, Bsum]
              ring
            have hb (h : ℕ) :
                (∑ k ∈ Finset.range (3 * h), busy (x (b - 1 - k))) - (3 * (h : ℝ)) / lam ≤ R := by
              have hi : ENNReal.ofReal
                  ((∑ k ∈ Finset.range (3 * (h + 1)), busy (x (b + 3 - 1 - k))) -
                    (3 * ((h + 1 : ℕ) : ℝ)) / lam) ≤ Q lam x (b + 3) := by
                exact le_iSup (fun n : ℕ => ENNReal.ofReal
                  ((∑ k ∈ Finset.range (3 * n), busy (x (b + 3 - 1 - k))) - 3 * (n : ℝ) / lam)) (h + 1)
              have hi' := (ENNReal.ofReal_le_iff_le_toReal hq.ne).mp hi
              rw [hsum] at hi'
              dsimp [R]
              push_cast at hi'
              ring_nf at hi' ⊢
              linarith [hi']
            have hR : 0 ≤ R := by simpa only [Finset.sum_range_zero, Nat.cast_zero, mul_zero,
              zero_div, sub_zero] using hb 0
            have hi : Q lam x b ≤ ENNReal.ofReal R := iSup_le (fun h => ENNReal.ofReal_le_ofReal (hb h))
            have hi' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
            rw [ENNReal.toReal_ofReal hR] at hi'
            dsimp [R] at hi'
            linarith
          let driver : Fin M.spatial.m := ⟨0, by rw [hm]; decide⟩
          have hdriver (i : Fin M.spatial.m) : i = driver := by
            apply Fin.ext
            have hi := i.isLt
            have hi' : (i : ℕ) < 1 := by simpa only [hm] using hi
            change (i : ℕ) = 0
            omega
          have hwaiting (r : ℤ → Request Equitable.Plane) (u : U) (j : ℤ)
              (hq : W r (block u.1 j) < ⊤) :
              (sched r u).waiting r j = ENNReal.ofReal (depart r u j + ρ (r j).location - (r j).arrival) := by
            have ht : (sched r u).tour driver j = some (trip j (depart r u j) (r j).location) := by
              simp only [sched, if_pos hq]
            apply le_antisymm
            · unfold RoutingSchedule.waiting
              refine iInf_le_of_le driver (iInf_le_of_le j (iInf_le_of_le
                (trip j (depart r u j) (r j).location) (iInf_le_of_le ht ?_)))
              refine iInf_le_of_le ⟨0, by simp [trip]⟩ (iInf_le_of_le (by simp [trip]) ?_)
              exact le_rfl
            · refine le_iInf (fun i => le_iInf (fun n => le_iInf (fun tr => le_iInf (fun ht =>
                le_iInf (fun a => le_iInf (fun hj => ?_))))))
              dsimp only [sched] at ht
              split_ifs at ht with hn
              have he := Option.some.inj ht
              subst tr
              have hnj : n = j := by simpa [trip] using hj
              subst n
              exact le_rfl
          have hstream (lam : ℝ) (hlam : 0 < lam) (ω : Ω) : IsRequestStream (sampleReq lam ω) :=
            ⟨(N lam hlam).strictMono ω, (N lam hlam).tendsto_atTop ω, (N lam hlam).tendsto_atBot ω⟩
          have hrequests (lam : {lam : ℝ // 0 < lam}) :
              (A.input lam).renewal.request = sampleReq lam.val := by
            funext ω j
            rfl
          have hduration (lam : ℝ) (ω : Ω) (j : ℤ) :
              (((sampleReq lam ω) j).duration : ℝ) = 1 + ρ ((sampleReq lam ω) j).location := by
            dsimp only [sampleReq]
            exact Real.coe_toNNReal _ (by dsimp [ρ]; positivity)
          let startBlock : ℝ → J → ℤ → ℝ := fun lam x b => ((b : ℝ) + 2) / lam + (Q lam x b).toReal
          have hstartadj (lam : ℝ) (x : J) (b : ℤ) (hq : Q lam x (b + 3) < ⊤) :
              startBlock lam x b + Bsum x b ≤ startBlock lam x (b + 3) := by
            have hh := hQadj lam x b hq
            dsimp [startBlock]
            push_cast
            ring_nf at hh ⊢
            linarith
          have hstartmono (lam : ℝ) (x : J) (hq : ∀ b : ℤ, Q lam x b < ⊤) (b : ℤ) (n : ℕ) :
              startBlock lam x b ≤ startBlock lam x (b + 3 * (n : ℤ)) := by
            induction n with
            | zero => simp
            | succ n ih =>
              have hh := hstartadj lam x (b + 3 * (n : ℤ)) (hq _)
              have hn : 0 ≤ Bsum x (b + 3 * (n : ℤ)) := by dsimp [Bsum]; positivity
              have he : b + 3 * ((n + 1 : ℕ) : ℤ) = b + 3 * (n : ℤ) + 3 := by push_cast; ring
              rw [he]
              linarith
          have hstartsep (lam : ℝ) (x : J) (hq : ∀ b : ℤ, Q lam x b < ⊤)
              (p : ZMod 3) (i j : ℤ) (hij : block p i < block p j) :
              startBlock lam x (block p i) + Bsum x (block p i) ≤ startBlock lam x (block p j) := by
            obtain ⟨n, hn⟩ : ∃ n : ℕ, block p j = block p i + 3 * ((n : ℤ) + 1) := by
              refine ⟨Int.toNat (((j + (p.val : ℤ)) / 3) - ((i + (p.val : ℤ)) / 3) - 1), ?_⟩
              dsimp [block] at *
              omega
            have ha := hstartadj lam x (block p i) (hq _)
            have hb := hstartmono lam x hq (block p i + 3) n
            have he : block p i + 3 + 3 * (n : ℤ) = block p j := by rw [hn]; ring
            rw [he] at hb
            exact ha.trans hb
          have hdepSample (lam : ℝ) (ω : Ω) (u : U) (j : ℤ) :
              depart (sampleReq lam ω) u j = startBlock lam ω.2.1 (block u.1 j) -
                cval ω.1 / lam + prework (sampleReq lam ω) u j := by
            dsimp only [depart]
            rw [hWQ]
            dsimp [sampleReq, startBlock]
            push_cast
            rw [sub_div]
            ring
          have htotalSample (lam : ℝ) (ω : Ω) (b : ℤ) : total (sampleReq lam ω) b = Bsum ω.2.1 b := by
            rw [htotal3]
          have hsampletour (lam : ℝ) (ω : Ω) (u : U)
              (hq : ∀ b : ℤ, Q lam ω.2.1 b < ⊤) (i : Fin M.spatial.m) (j : ℤ) :
              (sched (sampleReq lam ω) u).tour i j =
                some (trip j (depart (sampleReq lam ω) u j) ((sampleReq lam ω) j).location) := by
            dsimp only [sched]
            simp only [hWQ, if_pos (hq _)]
          have hnolap (lam : ℝ) (ω : Ω) (u : U) (hq : ∀ b : ℤ, Q lam ω.2.1 b < ⊤)
              (i j : ℤ) (hij : i ≠ j) :
              depart (sampleReq lam ω) u i + busy ((sampleReq lam ω) i).location ≤ depart (sampleReq lam ω) u j ∨
              depart (sampleReq lam ω) u j + busy ((sampleReq lam ω) j).location ≤ depart (sampleReq lam ω) u i := by
            let r := sampleReq lam ω
            by_cases hb : block u.1 i = block u.1 j
            · rcases hbefore_total r u.2 i j hij with hi | hj
              · left
                have hh := hprework_order r u i j hb hi
                rw [hdepSample, hdepSample, hb]
                linarith
              · right
                have hh := hprework_order r u j i hb.symm hj
                rw [hdepSample, hdepSample, hb]
                linarith
            · rcases lt_or_gt_of_ne hb with hi | hj
              · left
                have hs := hstartsep lam ω.2.1 hq u.1 i j hi
                have hp := hprework_upper r u i
                have hp' := hprework_nonneg r u j
                rw [htotalSample] at hp
                rw [hdepSample, hdepSample]
                linarith
              · right
                have hs := hstartsep lam ω.2.1 hq u.1 j i hj
                have hp := hprework_upper r u j
                have hp' := hprework_nonneg r u i
                rw [htotalSample] at hp
                rw [hdepSample, hdepSample]
                linarith
          have hsampleFeasible (lam : ℝ) (hlam : 0 < lam) (ω : Ω) (u : U)
              (hq : ∀ b : ℤ, Q lam ω.2.1 b < ⊤) :
              (sched (sampleReq lam ω) u).Feasible M.spatial.x0 1 1 (sampleReq lam ω) := by
            let r := sampleReq lam ω
            have hs := hsampletour lam ω u hq
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro i n tr ht
              rw [hs] at ht
              have he := Option.some.inj ht
              subst tr
              exact htrip r n _ (hdepart_after r u n (hstream lam hlam ω)) (hduration lam ω n)
            · intro i n k tr tr' hnk ht ht'
              rw [hs] at ht ht'
              have he := Option.some.inj ht
              have he' := Option.some.inj ht'
              subst tr
              subst tr'
              exact hnolap lam ω u hq n k hnk
            · intro j
              have hServes (slot : Fin M.spatial.m × ℤ) : (sched r u).Serves slot j ↔ slot.2 = j := by
                unfold RoutingSchedule.Serves
                rw [hs]
                simp [trip, eq_comm]
              refine ⟨(driver, j), (hServes _).mpr rfl, ?_⟩
              intro slot hslot
              exact Prod.ext (hdriver slot.1) ((hServes slot).mp hslot)
            · intro a b
              let D : Set (Fin M.spatial.m × ℤ) := {slot | depart r u slot.2 ∈ Set.Icc a b}
              have hd : D.Finite := by
                apply Set.Finite.of_injOn (f := fun slot => ⌊depart r u slot.2⌋)
                  (t := Set.Icc ⌊a⌋ ⌊b⌋)
                · intro slot hslot
                  exact ⟨Int.floor_mono hslot.1, Int.floor_mono hslot.2⟩
                · intro s hsD s' hs'D he
                  have hj : s.2 = s'.2 := by
                    by_contra hj
                    have hl1 := Int.floor_le (depart r u s.2)
                    have hl2 := Int.floor_le (depart r u s'.2)
                    have hu1 := Int.lt_floor_add_one (depart r u s.2)
                    have hu2 := Int.lt_floor_add_one (depart r u s'.2)
                    change ⌊depart r u s.2⌋ = ⌊depart r u s'.2⌋ at he
                    rw [he] at hl1 hu1
                    have hb1 : 1 ≤ busy (r s.2).location := by dsimp [busy, ρ]; linarith [norm_nonneg ((r s.2).location - M.spatial.x0)]
                    have hb2 : 1 ≤ busy (r s'.2).location := by dsimp [busy, ρ]; linarith [norm_nonneg ((r s'.2).location - M.spatial.x0)]
                    rcases hnolap lam ω u hq s.2 s'.2 hj with hh | hh <;> linarith
                  exact Prod.ext ((hdriver s.1).trans (hdriver s'.1).symm) hj
                · exact Set.finite_Icc _ _
              apply hd.subset
              intro slot hslot
              obtain ⟨tr, htr, hdep⟩ := hslot
              rw [hs] at htr
              have he := Option.some.inj htr
              subst tr
              exact hdep
          have hprework3 (r : ℤ → Request Equitable.Plane) (u : U) (j : ℤ) :
              prework r u j =
              (if before r u.2 (block u.1 j) j then busy (r (block u.1 j)).location else 0) +
              (if before r u.2 (block u.1 j + 1) j then busy (r (block u.1 j + 1)).location else 0) +
              (if before r u.2 (block u.1 j + 2) j then busy (r (block u.1 j + 2)).location else 0) := by
            dsimp [prework]
            rw [hIcc3]
            have h1 : block u.1 j ≠ block u.1 j + 1 := by omega
            have h2 : block u.1 j ≠ block u.1 j + 2 := by omega
            have h3 : block u.1 j + 1 ≠ block u.1 j + 2 := by omega
            simp [h1, h2, h3, add_assoc]
          have hblockmeas (j : ℤ) : Measurable (fun ω : Ω => block ω.2.2.1 j) :=
            (measurable_of_countable (fun p : ZMod 3 => block p j)).comp measurable_snd.snd.fst
          have hevalmeas : Measurable (fun p : ℤ × J => p.2 p.1) :=
            measurable_from_prod_countable_right (fun j => measurable_pi_apply j)
          have hlocmeas (i : Ω → ℤ) (hi : Measurable i) : Measurable (fun ω : Ω => ω.2.1 (i ω)) :=
            hevalmeas.comp (hi.prodMk hprojection)
          have hprioritymeas (lam : ℝ) (i : Ω → ℤ) (hi : Measurable i) :
              Measurable (fun ω : Ω => priority (sampleReq lam ω) ω.2.2.2 (i ω)) := by
            exact Measurable.ite
              (measurableSet_lt measurable_snd.snd.snd ((hρmeas.comp (hlocmeas i hi)).div_const bbar))
              measurable_const measurable_const
          have hbeforemeas (lam : ℝ) (i j : Ω → ℤ) (hi : Measurable i) (hj : Measurable j) :
              MeasurableSet {ω : Ω | before (sampleReq lam ω) ω.2.2.2 (i ω) (j ω)} := by
            exact (measurableSet_lt (hprioritymeas lam i hi) (hprioritymeas lam j hj)).union
              ((measurableSet_eq_fun (hprioritymeas lam i hi) (hprioritymeas lam j hj)).inter
                (measurableSet_lt hi hj))
          have hpremeas (lam : ℝ) (j : ℤ) : Measurable
              (fun ω : Ω => prework (sampleReq lam ω) ω.2.2 j) := by
            have ht (k : ℤ) : Measurable (fun ω : Ω =>
                if before (sampleReq lam ω) ω.2.2.2 (block ω.2.2.1 j + k) j
                  then busy (ω.2.1 (block ω.2.2.1 j + k)) else 0) := by
              exact Measurable.ite (hbeforemeas lam _ _ ((hblockmeas j).add_const k) measurable_const)
                (hbusymeas.comp (hlocmeas _ ((hblockmeas j).add_const k))) measurable_const
            simp_rw [hprework3]
            apply Measurable.add
            · apply Measurable.add
              · simpa only [sampleReq, add_zero] using ht 0
              · exact ht 1
            · exact ht 2
          have hQvarmeas (lam : ℝ) (j : ℤ) : Measurable
              (fun ω : Ω => Q lam ω.2.1 (block ω.2.2.1 j)) := by
            have hall : Measurable (fun x : J => fun b : ℤ => Q lam x b) :=
              measurable_pi_iff.mpr (fun b => hQmeas lam b)
            have he : Measurable (fun p : ℤ × (ℤ → ℝ≥0∞) => p.2 p.1) :=
              measurable_from_prod_countable_right (fun b => measurable_pi_apply b)
            exact he.comp ((hblockmeas j).prodMk (hall.comp hprojection))
          have hdepmeas (lam : ℝ) (j : ℤ) : Measurable
              (fun ω : Ω => depart (sampleReq lam ω) ω.2.2 j) := by
            simp_rw [hdepSample]
            dsimp [startBlock]
            exact ((((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hblockmeas j)).add_const 2).div_const lam).add
              (hQvarmeas lam j).ennreal_toReal).sub ((hcvalm.comp measurable_fst).div_const lam)).add
              (hpremeas lam j)
          have hsampleGood (lam : ℝ) (hlam : 0 < lam) (ha : 0 < 1 / lam - bbar)
              (C : Measure UnitAddCircle) [IsProbabilityMeasure C] :
              ∀ᵐ ω : Ω ∂C.prod β, ∀ b : ℤ, Q lam ω.2.1 b < ⊤ := by
            have hb : ∀ᵐ b : B ∂β, ∀ n : ℤ, Q lam b.1 n < ⊤ :=
              measurePreserving_fst.quasiMeasurePreserving.ae (hQfin lam hlam ha)
            exact measurePreserving_snd.quasiMeasurePreserving.ae hb
          let E (lam : {lam : ℝ // 0 < lam}) : Execution (A.input lam).renewal M.spatial.m := {
            schedule := fun ω => sched (sampleReq lam.val ω) ω.2.2 }
          have hEmeas (lam : {lam : ℝ // 0 < lam}) : (E lam).MeasurableEvents := by
            intro i j
            let F : Ω → DepotTour Equitable.Plane := fun ω =>
              trip j (depart (sampleReq lam.val ω) ω.2.2 j) (ω.2.1 j)
            have hq : MeasurableSet {ω : Ω | Q lam.val ω.2.1 (block ω.2.2.1 j) < ⊤} :=
              measurableSet_lt (hQvarmeas lam.val j) measurable_const
            have hopt (P : Ω → DepotTour Equitable.Plane → Prop) :
                {ω : Ω | ∃ tr, ((E lam).schedule ω).tour i j = some tr ∧ P ω tr} =
                {ω : Ω | Q lam.val ω.2.1 (block ω.2.2.1 j) < ⊤ ∧ P ω (F ω)} := by
              ext ω
              dsimp only [E, sched]
              simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
              rw [hWQ]
              by_cases hh : Q lam.val ω.2.1 (block ω.2.2.1 j) < ⊤ <;> simp [hh, F, sampleReq]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · have he : {ω : Ω | ((E lam).schedule ω).tour i j ≠ none} =
                  {ω : Ω | Q lam.val ω.2.1 (block ω.2.2.1 j) < ⊤} := by
                ext ω
                dsimp only [E, sched]
                simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
                rw [hWQ]
                by_cases hh : Q lam.val ω.2.1 (block ω.2.2.1 j) < ⊤ <;> simp [hh]
              rw [he]
              exact hq
            · intro B hB
              rw [hopt]
              exact hq.inter ((hdepmeas lam.val j) hB)
            · intro B hB
              rw [hopt]
              exact hq.inter (((hdepmeas lam.val j).add
                (hbusymeas.comp (hlocmeas _ measurable_const))) hB)
            · intro orders
              rw [hopt]
              by_cases hh : [j] = orders
              · simpa [F, trip, hh] using hq
              · simp [F, trip, hh]
            · intro n B hB
              rw [hopt]
              have hm : MeasurableSet ({ω : Ω | Q lam.val ω.2.1 (block ω.2.2.1 j) < ⊤} ∩
                  ((fun ω : Ω => depart (sampleReq lam.val ω) ω.2.2 j + ρ (ω.2.1 j)) ⁻¹' B)) :=
                hq.inter (((hdepmeas lam.val j).add
                  (hρmeas.comp (hlocmeas (fun _ => j) measurable_const))) hB)
              have hm' : MeasurableSet {ω : Ω | Q lam.val ω.2.1 (block ω.2.2.1 j) < ⊤ ∧
                  depart (sampleReq lam.val ω) ω.2.2 j + ρ (ω.2.1 j) ∈ B} := hm
              by_cases hh : j = n
              · simpa [F, trip, hh] using hm'
              · simp [F, trip, hh]
            · intro B hB
              have hposm : Measurable (fun z : ℝ × Ω =>
                  pos (depart (sampleReq lam.val z.2) z.2.2.2 j) (z.2.2.1 j) z.1) := by
                have hd : Measurable (fun z : ℝ × Ω => depart (sampleReq lam.val z.2) z.2.2.2 j) :=
                  (hdepmeas lam.val j).comp measurable_snd
                have hx : Measurable (fun z : ℝ × Ω => z.2.2.1 j) :=
                  (hlocmeas (fun _ : Ω => j) measurable_const).comp measurable_snd
                have hr : Measurable (fun z : ℝ × Ω => ρ (z.2.2.1 j)) := hρmeas.comp hx
                have hb : Measurable (fun z : ℝ × Ω => busy (z.2.2.1 j)) := hbusymeas.comp hx
                have hc : Measurable (fun z : ℝ × Ω => coeff
                    (depart (sampleReq lam.val z.2) z.2.2.2 j) (z.2.2.1 j) z.1) := by
                  exact measurable_const.max (measurable_const.min
                    (((measurable_fst.sub hd).div hr).min (((hd.add hb).sub measurable_fst).div hr)))
                exact measurable_const.add (hc.smul (hx.sub_const _))
              have he : {z : ℝ × Ω | ∃ tr,
                  ((E lam).schedule z.2).tour i j = some tr ∧ tr.position z.1 ∈ B} =
                  {z : ℝ × Ω | Q lam.val z.2.2.1 (block z.2.2.2.1 j) < ⊤} ∩
                  {z : ℝ × Ω | pos (depart (sampleReq lam.val z.2) z.2.2.2 j) (z.2.2.1 j) z.1 ∈ B} := by
                ext z
                dsimp only [E, sched]
                simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
                rw [hWQ]
                by_cases hh : Q lam.val z.2.2.1 (block z.2.2.2.1 j) < ⊤ <;> simp [hh, trip, sampleReq]
              rw [he]
              exact (measurable_snd hq).inter (hposm hB)
          have hEcostmeas (lam : {lam : ℝ // 0 < lam}) (ha : 0 < 1 / lam.val - bbar) (j : ℤ) :
              AEMeasurable ((E lam).waiting j) P0 ∧ AEMeasurable ((E lam).delivery j) P0 := by
            have hgood := hsampleGood lam.val lam.property ha (Measure.dirac 0)
            have hm : Measurable (fun ω : Ω => ENNReal.ofReal
                (depart (sampleReq lam.val ω) ω.2.2 j + ρ (ω.2.1 j) -
                  ((j : ℝ) - cval ω.1) / lam.val)) := by
              apply Measurable.ennreal_ofReal
              exact ((hdepmeas lam.val j).add (hρmeas.comp (hlocmeas _ measurable_const))).sub
                ((measurable_const.sub (hcvalm.comp measurable_fst)).div_const _)
            have he : (E lam).waiting j =ᵐ[P0] (fun ω => ENNReal.ofReal
                (depart (sampleReq lam.val ω) ω.2.2 j + ρ (ω.2.1 j) -
                  ((j : ℝ) - cval ω.1) / lam.val)) := by
              filter_upwards [hgood] with ω hω
              change (sched (sampleReq lam.val ω) ω.2.2).waiting ((A.input lam).renewal.request ω) j = _
              rw [hrequests, hwaiting _ _ _ (by rw [hWQ]; exact hω _)]
            have hw : AEMeasurable ((E lam).waiting j) P0 := hm.aemeasurable.congr he.symm
            refine ⟨hw, ?_⟩
            exact hw.add (by
              change AEMeasurable (fun ω : Ω => (Real.toNNReal (1 + ρ (ω.2.1 j)) : ℝ≥0∞)) P0
              have hh : Measurable (fun ω : Ω => ENNReal.ofReal (1 + ρ (ω.2.1 j))) :=
                ENNReal.measurable_ofReal.comp (measurable_const.add (hρmeas.comp ((measurable_pi_apply j).comp hprojection)))
              exact hh.aemeasurable)
          have hpull {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
              (μ : Measure Ω) (e : Ω → X) (he : Measurable e)
              (f : X → Y) (g : X → Z) (hf : Measurable f) (hg : Measurable g)
              (hi : ProbabilityTheory.IndepFun f g (Measure.map e μ)) :
              ProbabilityTheory.IndepFun (fun ω => f (e ω)) (fun ω => g (e ω)) μ := by
            rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
            intro S T hS hT
            have hh := hi S T hS hT
            rw [Measure.map_apply he ((hf hS).inter (hg hT)),
              Measure.map_apply he (hf hS), Measure.map_apply he (hg hT)] at hh
            exact hh
          let enc : U → ℝ := MeasureTheory.embeddingReal U
          have henc : MeasurableEmbedding enc := MeasureTheory.measurableEmbedding_embeddingReal U
          let dec : ℝ → U := henc.invFun
          have hdecenc (u : U) : dec (enc u) = u := henc.leftInverse_invFun u
          let realrule : RoutingRule Equitable.Plane ℝ M.spatial.m := {
            run := fun r z => sched r (dec z)
            stage := fun _ _ _ _ => 0 }
          have hrealcausal : realrule.Nonanticipative := by
            intro r r' u t n hr hr' hh hs
            exact hraw r r' (dec u) t n hr hr' hh hs
          have hseedIndependent (lam : ℝ) (C : Measure UnitAddCircle) [IsProbabilityMeasure C] :
              ProbabilityTheory.IndepFun (fun ω : Ω => enc ω.2.2)
                (fun ω : Ω => fun j : ℤ => (((j : ℝ) - cval ω.1) / lam, g (ω.2.1 j))) (C.prod β) := by
            let prim : UnitAddCircle × J → (ℤ → ℝ × (Equitable.Plane × NNReal)) := fun p j =>
              (((j : ℝ) - cval p.1) / lam, g (p.2 j))
            have hprim : Measurable prim := by
              apply measurable_pi_iff.mpr
              intro j
              exact ((measurable_const.sub (hcvalm.comp measurable_fst)).div_const lam).prodMk
                (hgmeas.comp ((measurable_pi_apply j).comp measurable_snd))
            let e : Ω ≃ᵐ ((UnitAddCircle × J) × U) := MeasurableEquiv.prodAssoc.symm
            have he : Measure.map e (C.prod β) = (C.prod μJ).prod ζ :=
              (measurePreserving_prodAssoc C μJ ζ).symm.map_eq
            have hi : ProbabilityTheory.IndepFun
                (fun p : (UnitAddCircle × J) × U => enc p.2)
                (fun p : (UnitAddCircle × J) × U => prim p.1) (Measure.map e (C.prod β)) := by
              rw [he]
              exact (ProbabilityTheory.indepFun_prod hprim henc.measurable).symm
            exact hpull (C.prod β) e e.measurable _ _
              (henc.measurable.comp measurable_snd) (hprim.comp measurable_fst) hi
          let π : ∀ lam : M.StableRate,
              PolicyRealization (A.input ⟨lam.val, lam.property.1⟩).renewal ℝ M.spatial.m := fun lam => {
            rule := realrule
            seed := fun ω => enc ω.2.2
            seed_measurable := henc.measurable.comp measurable_snd.snd
            independent_time := hseedIndependent lam.val volume
            independent_palm := hseedIndependent lam.val (Measure.dirac 0) }
          have hexecution (lam : M.StableRate) : (π lam).execution = E ⟨lam.val, lam.property.1⟩ := by
            dsimp [π, PolicyRealization.execution, realrule, E]
            congr 1
            funext ω
            rw [hrequests, hdecenc]
          have hstablea (lam : M.StableRate) : 0 < 1 / lam.val - bbar := by
            have hh := lam.property.2
            rw [hwork _ lam.property.1.le] at hh
            have hl : lam.val * bbar < 1 := ENNReal.ofReal_lt_one.mp hh
            have hdiv : bbar < 1 / lam.val := (lt_div_iff₀ lam.property.1).mpr (by simpa only [mul_comm] using hl)
            linarith
          have hQshift (lam : ℝ) (x : J) (b k : ℤ) : Q lam (shiftJ k x) b = Q lam x (b + k) := by
            dsimp [Q]
            apply iSup_congr
            intro h
            congr 1
            congr 1
            apply Finset.sum_congr rfl
            intro n hn
            dsimp [shiftJ]
            congr 2
            omega
          have hbeforeShift (lam : ℝ) (ω : Ω) (k i j : ℤ) :
              before (sampleReq lam (0, shiftB k ω.2)) (shiftU k ω.2.2).2 i j ↔
              before (sampleReq lam ω) ω.2.2.2 (i + k) (j + k) := by
            dsimp [before, priority, sampleReq, shiftB, shiftJ, shiftU]
            omega
          have hpreShift (lam : ℝ) (ω : Ω) (k j : ℤ) :
              prework (sampleReq lam (0, shiftB k ω.2)) (shiftU k ω.2.2) j =
              prework (sampleReq lam ω) ω.2.2 (j + k) := by
            rw [hprework3, hprework3]
            simp_rw [hbeforeShift]
            have hb := hblockshift ω.2.2.1 j k
            dsimp only [shiftU]
            have he (l : ℤ) : block (ω.2.2.1 + k) j + l + k = block ω.2.2.1 (j + k) + l := by omega
            dsimp only [sampleReq, shiftB, shiftJ]
            simp only [he 0, he 1, he 2, add_zero]
            rw [show block (ω.2.2.1 + k) j + k = block ω.2.2.1 (j + k) by omega]
          have hwaitShift (lam : ℝ) (ω : Ω) (hq : ∀ b : ℤ, Q lam ω.2.1 b < ⊤) (k : ℤ) :
              (sched (sampleReq lam (0, shiftB k ω.2)) (shiftU k ω.2.2)).waiting
                  (sampleReq lam (0, shiftB k ω.2)) 0 =
              (sched (sampleReq lam ω) ω.2.2).waiting (sampleReq lam ω) k := by
            have hq' : ∀ b : ℤ, Q lam (shiftJ k ω.2.1) b < ⊤ := by intro b; rw [hQshift]; exact hq _
            rw [hwaiting _ _ _ (by rw [hWQ]; exact hq' _), hwaiting _ _ _ (by rw [hWQ]; exact hq _)]
            congr 1
            rw [hdepSample, hdepSample, hpreShift]
            dsimp only [startBlock]
            rw [hQshift]
            have hb := hblockshift ω.2.2.1 0 k
            dsimp only [shiftU] at *
            simp only [zero_add] at hb ⊢
            rw [hb]
            have hc : (((block (ω.2.2.1 + k) 0 : ℤ) : ℝ) + 2) / lam =
                (((block ω.2.2.1 k : ℤ) : ℝ) + 2) / lam - (k : ℝ) / lam := by
              have hh := congrArg (fun z : ℤ => (z : ℝ)) hb
              push_cast at hh
              rw [← sub_div]
              congr 1
              linarith
            rw [hc]
            simp only [sampleReq, shiftB, shiftJ, hcval0, zero_add, Int.cast_zero, zero_sub, neg_zero, zero_div]
            ring
          have hEStationary (lam : {lam : ℝ // 0 < lam}) (ha : 0 < 1 / lam.val - bbar) :
              (E lam).StationaryCosts := by
            intro k
            have hg := hsampleGood lam.val lam.property ha (Measure.dirac 0)
            filter_upwards [hg] with ω hω
            change
              (sched (sampleReq lam.val (flow lam.val ((N lam.val lam.property).T k ω) ω))
                  (flow lam.val ((N lam.val lam.property).T k ω) ω).2.2).waiting
                ((A.input lam).renewal.request (flow lam.val ((N lam.val lam.property).T k ω) ω)) 0 =
              (sched (sampleReq lam.val ω) ω.2.2).waiting ((A.input lam).renewal.request ω) k ∧ _
            rw [hrequests, hNarrival lam.val lam.property]
            refine ⟨hwaitShift lam.val ω hω k, ?_⟩
            change
              ((sched (sampleReq lam.val (0, shiftB k ω.2)) (shiftU k ω.2.2)).waiting
                (sampleReq lam.val (0, shiftB k ω.2)) 0 +
                ((sampleReq lam.val (0, shiftB k ω.2)) 0).duration) =
              ((sched (sampleReq lam.val ω) ω.2.2).waiting (sampleReq lam.val ω) k +
                ((sampleReq lam.val ω) k).duration)
            rw [hwaitShift lam.val ω hω k]
            simp only [sampleReq, shiftB, shiftJ, zero_add]
          have hEValid (lam : {lam : ℝ // 0 < lam}) (ha : 0 < 1 / lam.val - bbar) :
              (E lam).Valid M.spatial.x0 M.spatial.v M.spatial.q := by
            refine ⟨hEmeas lam, ?_, ?_, hEcostmeas lam ha⟩
            · have hg := hsampleGood lam.val lam.property ha volume
              filter_upwards [hg] with ω hω
              rw [hv, hq]
              change (sched (sampleReq lam.val ω) ω.2.2).Feasible M.spatial.x0 1 1 ((A.input lam).renewal.request ω)
              rw [hrequests]
              exact hsampleFeasible lam.val lam.property ω ω.2.2 hω
            · have hg := hsampleGood lam.val lam.property ha (Measure.dirac 0)
              filter_upwards [hg] with ω hω
              rw [hv, hq]
              change (sched (sampleReq lam.val ω) ω.2.2).Feasible M.spatial.x0 1 1 ((A.input lam).renewal.request ω)
              rw [hrequests]
              exact hsampleFeasible lam.val lam.property ω ω.2.2 hω
          have hπadmissible (lam : M.StableRate) : (π lam).Admissible M.spatial.x0 M.spatial.v M.spatial.q := by
            refine ⟨hrealcausal, ?_, ?_⟩
            · rw [hexecution]
              exact hEValid _ (hstablea lam)
            · rw [hexecution]
              exact hEStationary _ (hstablea lam)
          have hQindep (lam : ℝ) (b : ℤ) (hb : b ≤ 0) :
              ProbabilityTheory.IndepFun (fun x : J => Q lam x b) (fun x : J => x 0) μJ := by
            let m : ℤ → MeasurableSpace J := fun j => MeasurableSpace.comap (fun x : J => x j) inferInstance
            have hmle (j : ℤ) : m j ≤ (inferInstance : MeasurableSpace J) := by
              intro s hs
              obtain ⟨t, ht, rfl⟩ := hs
              exact (measurable_pi_apply (X := fun _ : ℤ => Equitable.Plane) j) ht
            have hind : ProbabilityTheory.iIndep m μJ :=
              ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id)
            have hpast : @Measurable J ℝ≥0∞ (⨆ j ∈ Set.Iio (0 : ℤ), m j) inferInstance (fun x => Q lam x b) := by
              have he (j : ℤ) (hj : j < 0) : @Measurable J Equitable.Plane (⨆ j ∈ Set.Iio (0 : ℤ), m j) inferInstance (fun x => x j) :=
                Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
              apply Measurable.iSup
              intro h
              apply Measurable.ennreal_ofReal
              apply Measurable.sub _ measurable_const
              exact Finset.measurable_fun_sum _ (fun k hk => hbusymeas.comp (he _ (by omega)))
            have hi := ProbabilityTheory.indep_iSup_of_disjoint hmle hind
              (S := Set.Iio (0 : ℤ)) (T := {(0 : ℤ)})
              (Set.disjoint_singleton_right.mpr (lt_irrefl (0 : ℤ)))
            have h0 : (⨆ i ∈ ({0} : Set ℤ), m i) = m 0 := by
              simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
            have hi' : ProbabilityTheory.Indep (⨆ j ∈ Set.Iio (0 : ℤ), m j) (m 0) μJ := by rw [← h0]; exact hi
            exact ProbabilityTheory.indep_of_indep_of_le_left hi' hpast.comap_le
          have hEtaCDF (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
              (∫ z : ℝ, if z < t then (1 : ℝ) else 0 ∂η) = t := by
            have hs : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 t := by
              ext z
              constructor
              · rintro ⟨hzt, hz0, hz1⟩
                exact ⟨hz0, hzt⟩
              · rintro ⟨hz0, hzt⟩
                exact ⟨hzt, hz0, hzt.le.trans ht'⟩
            have hm : η (Set.Iio t) = ENNReal.ofReal t := by
              rw [show η = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
                Measure.restrict_apply measurableSet_Iio, hs, Real.volume_Ico, sub_zero]
            have he : (fun z : ℝ => if z < t then (1 : ℝ) else 0) =
                (Set.Iio t).indicator (fun _ => (1 : ℝ)) := by funext z; simp [Set.indicator_apply]
            rw [he, integral_indicator measurableSet_Iio]
            simp [measureReal_def, hm, ENNReal.toReal_ofReal ht]
          let high : Equitable.Plane → ℝ → ℝ := fun x z => if z < ρ x / bbar then 1 else 0
          let early : Equitable.Plane → Equitable.Plane → ℝ → ℝ := fun x y z =>
            if z < ρ y / bbar ∨ ¬ z < ρ x / bbar then busy y else 0
          let late : Equitable.Plane → Equitable.Plane → ℝ → ℝ := fun x y z =>
            if z < ρ y / bbar ∧ ¬ z < ρ x / bbar then busy y else 0
          have hhighint (x : Equitable.Plane) : Integrable (high x) η := by
            have hh := (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) η).indicator (s := Set.Iio (ρ x / bbar)) measurableSet_Iio
            have he : high x = (Set.Iio (ρ x / bbar)).indicator (fun _ => (1 : ℝ)) := by
              funext z; simp [high, Set.indicator_apply]
            rw [he]; exact hh
          have hhighmean (x : Equitable.Plane) (hx : x ∈ M.spatial.R) :
              (∫ z, high x z ∂η) = ρ x / bbar := by
            apply hEtaCDF
            · exact div_nonneg (norm_nonneg _) hbbar.le
            · exact (div_le_one hbbar).mpr ((hnorm x hx).trans hbbar_one)
          have hpairid (x y : Equitable.Plane) (z : ℝ) :
              early x y z + late x y z + ρ x = busy y * (1 + high y z - high x z) + ρ x := by
            by_cases hx : z < ρ x / bbar <;> by_cases hy : z < ρ y / bbar <;>
              simp only [early, late, high, hx, hy, true_or, false_or, true_and, false_and, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
          have hkernelInt (x y : Equitable.Plane) :
              Integrable (fun z => early x y z + late x y z + ρ x) η := by
            have hh : Integrable (fun z => busy y * (1 + high y z - high x z) + ρ x) η :=
              (((integrable_const (1 : ℝ)).add (hhighint y)).sub (hhighint x)).const_mul _ |>.add (integrable_const _)
            exact hh.congr (Filter.Eventually.of_forall (fun z => (hpairid x y z).symm))
          have hkernelZ (x y : Equitable.Plane) (hx : x ∈ M.spatial.R) (hy : y ∈ M.spatial.R) :
              (∫ z, early x y z + late x y z + ρ x ∂η) = busy y * (1 + ρ y / bbar - ρ x / bbar) + ρ x := by
            simp_rw [hpairid]
            have ha : Integrable (fun z => 1 + high y z) η := (integrable_const _).add (hhighint y)
            have hb : Integrable (fun z => 1 + high y z - high x z) η := ha.sub (hhighint x)
            rw [integral_add (f := fun z => busy y * (1 + high y z - high x z)) (g := fun _ => ρ x)
              (hb.const_mul _) (integrable_const _), integral_const_mul,
              integral_sub (f := fun z => 1 + high y z) (g := high x) ha (hhighint x),
              integral_add (f := fun _ => (1 : ℝ)) (g := high y) (integrable_const _) (hhighint y),
              hhighmean x hx, hhighmean y hy]
            simp
          have hbrint : Integrable (fun x => busy x * ρ x) ν := by
            apply (integrable_const (4 : ℝ)).mono' (hbusymeas.mul hρmeas).aestronglyMeasurable
            filter_upwards [hνmem] with x hx
            have hr := hnorm x hx
            have hr0 : 0 ≤ ρ x := norm_nonneg _
            have hb0 := (hbusypos x).le
            have hr' : ρ x ≤ 1 := hr
            have hbx : busy x = 1 + 3 * ρ x := rfl
            have hb4 : busy x ≤ 4 := by linarith only [hbx, hr']
            change |busy x * ρ x| ≤ 4
            rw [abs_of_nonneg (mul_nonneg hb0 hr0)]
            have hm4 := mul_le_mul hb4 hr' hr0 (by norm_num : (0:ℝ) ≤ 4)
            linarith only [hm4]
          let transportMean : ℝ := bbar + (∫ x, busy x * ρ x ∂ν) / bbar
          have hkernelMean (x : Equitable.Plane) (hx : x ∈ M.spatial.R) :
              Integrable (fun y => ∫ z, early x y z + late x y z + ρ x ∂η) ν ∧
              (∫ y, ∫ z, early x y z + late x y z + ρ x ∂η ∂ν) = transportMean := by
            let f : Equitable.Plane → ℝ := fun y =>
              busy y + busy y * ρ y / bbar - (ρ x / bbar) * busy y + ρ x
            have hf : Integrable f ν := ((hbusyint.add (hbrint.div_const _)).sub (hbusyint.const_mul _)).add
              (integrable_const _)
            have he : (fun y => ∫ z, early x y z + late x y z + ρ x ∂η) =ᵐ[ν] f := by
              filter_upwards [hνmem] with y hy
              rw [hkernelZ x y hx hy]
              dsimp [f]
              ring
            refine ⟨hf.congr he.symm, ?_⟩
            rw [integral_congr_ae he]
            dsimp [f]
            have ha : Integrable (fun y => busy y + busy y * ρ y / bbar) ν := hbusyint.add (hbrint.div_const _)
            have hb : Integrable (fun y => busy y + busy y * ρ y / bbar - (ρ x / bbar) * busy y) ν := ha.sub (hbusyint.const_mul _)
            rw [integral_add (f := fun y => busy y + busy y * ρ y / bbar - (ρ x / bbar) * busy y)
              (g := fun _ => ρ x) hb (integrable_const _),
              integral_sub (f := fun y => busy y + busy y * ρ y / bbar) (g := fun y => (ρ x / bbar) * busy y)
                ha (hbusyint.const_mul _),
              integral_add (f := busy) (g := fun y => busy y * ρ y / bbar) hbusyint (hbrint.div_const _),
              integral_div, integral_const_mul, hbusymean]
            simp only [integral_const, probReal_univ, one_smul]
            rw [div_mul_cancel₀ _ hbbar.ne']
            dsimp only [transportMean]
            ring
          have hkernelEN (x : Equitable.Plane) (hx : x ∈ M.spatial.R) :
              (∫⁻ y, ∫⁻ z, ENNReal.ofReal (early x y z + late x y z + ρ x) ∂η ∂ν) =
                ENNReal.ofReal transportMean := by
            have hn (y : Equitable.Plane) (z : ℝ) : 0 ≤ early x y z + late x y z + ρ x := by
              have he : 0 ≤ early x y z := by dsimp [early]; split_ifs <;> positivity
              have hl : 0 ≤ late x y z := by dsimp [late]; split_ifs <;> positivity
              positivity
            simp_rw [← ofReal_integral_eq_lintegral_ofReal (hkernelInt x _)
              (Filter.Eventually.of_forall (hn _))]
            rw [← ofReal_integral_eq_lintegral_ofReal (hkernelMean x hx).1
              (Filter.Eventually.of_forall (fun y => integral_nonneg (hn y))), (hkernelMean x hx).2]
          have hphaseIntegral (f : ZMod 3 → ℝ) :
              (∫ p, f p ∂ξ) = (f 0 + f 1 + f 2) / 3 := by
            rw [show ξ = (PMF.uniformOfFintype (ZMod 3)).toMeasure from rfl,
              PMF.integral_eq_sum]
            have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
            rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
            norm_num [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ZMod.card,
              Finset.sum_insert, Finset.sum_singleton, smul_eq_mul]
            ring
          have hblockzero (p : ZMod 3) : block p 0 = -(p.val : ℤ) := by
            have hp := p.val_lt
            dsimp [block]
            omega
          have hbeforeE (r : ℤ → Request Equitable.Plane) (z : ℝ) (i j : ℤ) (hij : i < j) :
              (if before r z i j then busy (r i).location else 0) =
                early (r j).location (r i).location z := by
            by_cases hi : z < ρ (r i).location / bbar <;>
              by_cases hj : z < ρ (r j).location / bbar <;>
              simp [before, priority, early, hi, hj, hij, ne_of_lt hij]
          have hbeforeL (r : ℤ → Request Equitable.Plane) (z : ℝ) (i j : ℤ) (hij : j < i) :
              (if before r z i j then busy (r i).location else 0) =
                late (r j).location (r i).location z := by
            by_cases hi : z < ρ (r i).location / bbar <;>
              by_cases hj : z < ρ (r j).location / bbar <;>
              simp [before, priority, late, hi, hj, not_lt_of_ge hij.le]
          have hprephase (lam : ℝ) (x : J) (z : ℝ) :
              prework (sampleReq lam (0, (x, (0, z)))) (0, z) 0 = late (x 0) (x 1) z + late (x 0) (x 2) z ∧
              prework (sampleReq lam (0, (x, (1, z)))) (1, z) 0 = early (x 0) (x (-1)) z + late (x 0) (x 1) z ∧
              prework (sampleReq lam (0, (x, (2, z)))) (2, z) 0 = early (x 0) (x (-2)) z + early (x 0) (x (-1)) z := by
            have hb0 : block 0 0 = 0 := by norm_num [block]
            have hb1 : block 1 0 = -1 := by rw [hblockzero]; rfl
            have hb2 : block 2 0 = -2 := by rw [hblockzero]; rfl
            constructor
            · rw [hprework3, hb0]
              simp only [zero_add, hbefore_irrefl, ↓reduceIte]
              rw [hbeforeL _ _ 1 0 (by omega), hbeforeL _ _ 2 0 (by omega)]
            constructor
            · rw [hprework3, hb1]
              norm_num only [Int.reduceAdd]
              simp only [hbefore_irrefl, ↓reduceIte, add_zero]
              rw [hbeforeE _ _ (-1) 0 (by omega), hbeforeL _ _ 1 0 (by omega)]
            · rw [hprework3, hb2]
              norm_num only [Int.reduceAdd]
              simp only [hbefore_irrefl, ↓reduceIte, add_zero]
              rw [hbeforeE _ _ (-2) 0 (by omega), hbeforeE _ _ (-1) 0 (by omega)]
          have hQint (lam : ℝ) (hl : 0 < lam) (ha : 0 < 1 / lam - bbar) (b : ℤ) :
              Integrable (fun x : J => (Q lam x b).toReal) μJ :=
            integrable_toReal_of_lintegral_ne_top (hQmeas lam b).aemeasurable
              (lt_of_le_of_lt (hQbound lam hl ha b) (hqueueBound_fin lam ha)).ne
          have hQmeanShift (lam : ℝ) (b : ℤ) :
              (∫ x : J, (Q lam x b).toReal ∂μJ) = ∫ x : J, (Q lam x 0).toReal ∂μJ := by
            have hh := integral_map (hshiftJP b).measurable.aemeasurable
              ((hQmeas lam 0).ennreal_toReal.aestronglyMeasurable (μ := Measure.map (shiftJ b) μJ))
            rw [(hshiftJP b).map_eq] at hh
            simp only [hQshift, zero_add] at hh
            exact hh.symm
          have hpairLaw (j : ℤ) (hj : j ≠ 0) :
              Measure.map (fun p : J × ℝ => ((p.1 0, p.1 j), p.2)) (μJ.prod η) =
                (ν.prod ν).prod η := by
            rw [show (fun p : J × ℝ => ((p.1 0, p.1 j), p.2)) =
              Prod.map (fun x : J => (x 0, x j)) id from rfl,
              ← Measure.map_prod_map μJ η ((measurable_pi_apply 0).prodMk (measurable_pi_apply j)) measurable_id,
              Measure.infinitePi_map_eval_prod hj.symm, Measure.map_id]
          have hpairMeasE : Measurable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ => early p.1.1 p.1.2 p.2) := by
            apply Measurable.ite
            · exact (measurableSet_lt measurable_snd ((hρmeas.comp measurable_fst.snd).div_const _)).union
                (measurableSet_lt measurable_snd ((hρmeas.comp measurable_fst.fst).div_const _)).compl
            · exact hbusymeas.comp measurable_fst.snd
            · exact measurable_const
          have hpairMeasL : Measurable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ => late p.1.1 p.1.2 p.2) := by
            apply Measurable.ite
            · exact (measurableSet_lt measurable_snd ((hρmeas.comp measurable_fst.snd).div_const _)).inter
                (measurableSet_lt measurable_snd ((hρmeas.comp measurable_fst.fst).div_const _)).compl
            · exact hbusymeas.comp measurable_fst.snd
            · exact measurable_const
          have hpairInt (S : Set Equitable.Plane) (hS : MeasurableSet S)
              (F : Equitable.Plane → Equitable.Plane → ℝ → ℝ)
              (hF : Measurable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ => F p.1.1 p.1.2 p.2))
              (hFb : ∀ x y z, 0 ≤ F x y z ∧ F x y z ≤ busy y) :
              Integrable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ =>
                S.indicator (fun _ => (1 : ℝ)) p.1.1 * F p.1.1 p.1.2 p.2) ((ν.prod ν).prod η) := by
            apply Integrable.of_bound ((measurable_const.indicator hS).comp measurable_fst.fst |>.mul hF).aestronglyMeasurable 4
            have hy : ∀ᵐ p : (Equitable.Plane × Equitable.Plane) × ℝ ∂(ν.prod ν).prod η,
                p.1.2 ∈ M.spatial.R :=
              measurePreserving_fst.quasiMeasurePreserving.ae
                (measurePreserving_snd.quasiMeasurePreserving.ae hνmem)
            filter_upwards [hy] with p hp
            have hh := hFb p.1.1 p.1.2 p.2
            have hb4 : busy p.1.2 ≤ 4 := by dsimp [busy, ρ]; linarith [hnorm _ hp]
            change ‖S.indicator (fun _ => (1 : ℝ)) p.1.1 * F p.1.1 p.1.2 p.2‖ ≤ 4
            by_cases hs : p.1.1 ∈ S
            · rw [Set.indicator_of_mem hs, one_mul, Real.norm_eq_abs, abs_of_nonneg hh.1]; linarith
            · rw [Set.indicator_of_notMem hs, zero_mul, norm_zero]; norm_num
          have hFbE (x y : Equitable.Plane) (z : ℝ) : 0 ≤ early x y z ∧ early x y z ≤ busy y := by
            dsimp [early]; split_ifs
            · exact ⟨(hbusypos y).le, le_rfl⟩
            · exact ⟨le_rfl, (hbusypos y).le⟩
          have hFbL (x y : Equitable.Plane) (z : ℝ) : 0 ≤ late x y z ∧ late x y z ≤ busy y := by
            dsimp [late]; split_ifs
            · exact ⟨(hbusypos y).le, le_rfl⟩
            · exact ⟨le_rfl, (hbusypos y).le⟩
          have hpairPull (S : Set Equitable.Plane) (hS : MeasurableSet S)
              (F : Equitable.Plane → Equitable.Plane → ℝ → ℝ)
              (hF : Measurable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ => F p.1.1 p.1.2 p.2))
              (hFb : ∀ x y z, 0 ≤ F x y z ∧ F x y z ≤ busy y)
              (j : ℤ) (hj : j ≠ 0) :
              Integrable (fun p : J × ℝ => S.indicator (fun _ => (1 : ℝ)) (p.1 0) * F (p.1 0) (p.1 j) p.2) (μJ.prod η) ∧
              (∫ p : J × ℝ, S.indicator (fun _ => (1 : ℝ)) (p.1 0) * F (p.1 0) (p.1 j) p.2 ∂μJ.prod η) =
                ∫ x, ∫ y, ∫ z, S.indicator (fun _ => (1 : ℝ)) x * F x y z ∂η ∂ν ∂ν := by
            have hi := hpairInt S hS F hF hFb
            have hm : Measurable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ =>
                S.indicator (fun _ => (1 : ℝ)) p.1.1 * F p.1.1 p.1.2 p.2) :=
              ((measurable_const.indicator hS).comp measurable_fst.fst).mul hF
            have he : Measurable (fun p : J × ℝ => ((p.1 0, p.1 j), p.2)) :=
              (((measurable_pi_apply 0).comp measurable_fst).prodMk
                ((measurable_pi_apply j).comp measurable_fst)).prodMk measurable_snd
            have hi' : Integrable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ =>
                S.indicator (fun _ => (1 : ℝ)) p.1.1 * F p.1.1 p.1.2 p.2)
                (Measure.map (fun p : J × ℝ => ((p.1 0, p.1 j), p.2)) (μJ.prod η)) := by
              rw [hpairLaw j hj]; exact hi
            refine ⟨hi'.comp_measurable he, ?_⟩
            rw [← integral_map he.aemeasurable hm.aestronglyMeasurable, hpairLaw j hj,
              integral_prod _ hi]
            exact integral_prod _ hi.integral_prod_left
          let RF : ℝ → B → ℝ := fun lam b =>
            (((block b.2.1 0 : ℤ) : ℝ) + 2) / lam + (Q lam b.1 (block b.2.1 0)).toReal +
              prework (sampleReq lam (0, b)) b.2 0 + ρ (b.1 0)
          have hRFmeas (lam : ℝ) : Measurable (RF lam) := by
            have he : Measurable (fun b : B => ((0 : UnitAddCircle), b) : B → Ω) :=
              measurable_const.prodMk measurable_id
            have hb := (hblockmeas 0).comp he
            have hq := (hQvarmeas lam 0).comp he
            have hp := (hpremeas lam 0).comp he
            exact (((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hb).add_const 2).div_const lam).add hq.ennreal_toReal).add hp |>.add
              (hρmeas.comp ((measurable_pi_apply 0).comp measurable_fst))
          have hRFnonneg (lam : ℝ) (hl : 0 < lam) (b : B) : 0 ≤ RF lam b := by
            have hb := (hblockrange b.2.1 0).2
            dsimp [RF]
            have hh : (0 : ℝ) ≤ ((block b.2.1 0 : ℤ) : ℝ) + 2 := by exact_mod_cast (show 0 ≤ block b.2.1 0 + 2 by omega)
            exact add_nonneg (add_nonneg (add_nonneg (div_nonneg hh hl.le) ENNReal.toReal_nonneg)
              (hprework_nonneg _ _ _)) (norm_nonneg _)
          have hRFint (lam : ℝ) (hl : 0 < lam) (ha : 0 < 1 / lam - bbar) : Integrable (RF lam) β := by
            have hq (k : ℤ) : Integrable (fun b : B => (Q lam b.1 k).toReal) β :=
              (hQint lam hl ha k).comp_fst ζ
            let D : B → ℝ := fun b => 2 / lam + (Q lam b.1 0).toReal +
              (Q lam b.1 (-1)).toReal + (Q lam b.1 (-2)).toReal + 13
            have hd : Integrable D β := ((((integrable_const _).add (hq 0)).add (hq (-1))).add (hq (-2))).add
              (integrable_const _)
            apply hd.mono' (hRFmeas lam).aestronglyMeasurable
            have hg : ∀ᵐ b : B ∂β, ∀ j : ℤ, b.1 j ∈ M.spatial.R :=
              measurePreserving_fst.quasiMeasurePreserving.ae hμJgood
            filter_upwards [hg] with b hb
            have hp : prework (sampleReq lam (0, b)) b.2 0 ≤ 12 := by
              have hh := hprework_upper (sampleReq lam (0, b)) b.2 0
              rw [htotalSample] at hh
              have ht (j : ℤ) : busy (b.1 j) ≤ 4 := by dsimp [busy, ρ]; linarith [hnorm _ (hb j)]
              dsimp [Bsum] at hh
              have hpos := hbusypos ((sampleReq lam (0, b)) 0).location
              linarith [ht (block b.2.1 0), ht (block b.2.1 0 + 1), ht (block b.2.1 0 + 2)]
            have hcoll : (((block b.2.1 0 : ℤ) : ℝ) + 2) / lam ≤ 2 / lam := by
              apply (div_le_div_iff_of_pos_right hl).mpr
              have hh := (hblockrange b.2.1 0).1
              have hh' : ((block b.2.1 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hh
              linarith
            have hqle : (Q lam b.1 (block b.2.1 0)).toReal ≤
                (Q lam b.1 0).toReal + (Q lam b.1 (-1)).toReal + (Q lam b.1 (-2)).toReal := by
              have hpv := b.2.1.val_lt
              have hh := hblockzero b.2.1
              have hcases : b.2.1.val = 0 ∨ b.2.1.val = 1 ∨ b.2.1.val = 2 := by omega
              have hn0 := ENNReal.toReal_nonneg (a := Q lam b.1 0)
              have hn1 := ENNReal.toReal_nonneg (a := Q lam b.1 (-1))
              have hn2 := ENNReal.toReal_nonneg (a := Q lam b.1 (-2))
              rcases hcases with hh0 | hh1 | hh2
              · rw [hh, hh0]; norm_num only [Nat.cast_zero, neg_zero]; linarith
              · rw [hh, hh1]; norm_num only [Nat.cast_one]; linarith
              · rw [hh, hh2]; norm_num only [Nat.cast_ofNat]; linarith
            rw [Real.norm_eq_abs, abs_of_nonneg (hRFnonneg lam hl b)]
            dsimp only [RF, D]
            linarith [hnorm _ (hb 0)]
          have hQconditional (lam : ℝ) (b : ℤ) (hb : b ≤ 0) (S : Set Equitable.Plane) (hS : MeasurableSet S) :
              (∫ x : J, S.indicator (fun _ => (1 : ℝ)) (x 0) * (Q lam x b).toReal ∂μJ) =
                (ν S).toReal * ∫ x : J, (Q lam x 0).toReal ∂μJ := by
            have hi := ((hQindep lam b hb).comp measurable_id.ennreal_toReal
              (measurable_const.indicator hS : Measurable (S.indicator (fun _ : Equitable.Plane => (1 : ℝ))))).symm
            have hh := hi.integral_mul_eq_mul_integral
              (((measurable_const.indicator hS).comp (measurable_pi_apply 0)).aestronglyMeasurable)
              ((hQmeas lam b).ennreal_toReal.aestronglyMeasurable)
            have hm : (∫ x : J, S.indicator (fun _ => (1 : ℝ)) (x 0) ∂μJ) = (ν S).toReal := by
              rw [← integral_map (measurable_pi_apply 0).aemeasurable
                (measurable_const.indicator hS).aestronglyMeasurable,
                Measure.infinitePi_map_eval, integral_indicator_const 1 hS]
              simp [measureReal_def]
            rw [← hm, ← hQmeanShift lam b]
            exact hh
          have hKfacts (F : Equitable.Plane → Equitable.Plane → ℝ → ℝ)
              (hF : Measurable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ => F p.1.1 p.1.2 p.2))
              (hFb : ∀ x y z, 0 ≤ F x y z ∧ F x y z ≤ busy y) :
              (∀ x y, Integrable (F x y) η) ∧
              (∀ x, Integrable (fun y => ∫ z, F x y z ∂η) ν) ∧
              Integrable (fun x => ∫ y, ∫ z, F x y z ∂η ∂ν) ν := by
            have hG : StronglyMeasurable (fun q : Equitable.Plane × Equitable.Plane => ∫ z, F q.1 q.2 z ∂η) :=
              hF.stronglyMeasurable.integral_prod_right'
            have hG2 : StronglyMeasurable (fun x : Equitable.Plane => ∫ y, ∫ z, F x y z ∂η ∂ν) :=
              hG.integral_prod_right'
            have hin (x y : Equitable.Plane) : Integrable (F x y) η :=
              Integrable.of_bound (f := F x y) (hF.comp ((measurable_const (a := ((x, y) : Equitable.Plane × Equitable.Plane))).prodMk measurable_id)).aestronglyMeasurable
                (busy y) (Filter.Eventually.of_forall (fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hFb _ _ _).1]; exact (hFb _ _ _).2))
            have hmid (x y : Equitable.Plane) (hy : y ∈ M.spatial.R) : ‖∫ z, F x y z ∂η‖ ≤ 4 := by
              have hb4 : busy y ≤ 4 := by dsimp [busy, ρ]; linarith [hnorm _ hy]
              have hh := norm_integral_le_of_norm_le_const (μ := η) (f := F x y) (C := busy y)
                (Filter.Eventually.of_forall (fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hFb _ _ _).1]; exact (hFb _ _ _).2))
              simp only [probReal_univ, mul_one] at hh
              linarith
            refine ⟨hin, fun x => ?_, ?_⟩
            · apply Integrable.of_bound (hG.comp_measurable measurable_prodMk_left).aestronglyMeasurable 4
              filter_upwards [hνmem] with y hy
              exact hmid x y hy
            · apply Integrable.of_bound hG2.aestronglyMeasurable 4
              apply Filter.Eventually.of_forall
              intro x
              have hh := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => ∫ z, F x y z ∂η) (C := 4)
                (by filter_upwards [hνmem] with y hy; exact hmid x y hy)
              simp only [probReal_univ, mul_one] at hh
              exact hh
          have ⟨hEin, hEmid, hEout⟩ := hKfacts early hpairMeasE hFbE
          have ⟨hLin, hLmid, hLout⟩ := hKfacts late hpairMeasL hFbL
          have hRFphase (lam : ℝ) (x : J) :
              (∫ u : U, RF lam (x, u) ∂ζ) =
              ((Q lam x 0).toReal + (Q lam x (-1)).toReal + (Q lam x (-2)).toReal) / 3 + 1 / lam +
              ((∫ z, late (x 0) (x 1) z ∂η) + (∫ z, late (x 0) (x 2) z ∂η) +
               (∫ z, early (x 0) (x (-1)) z ∂η) + (∫ z, late (x 0) (x 1) z ∂η) +
               (∫ z, early (x 0) (x (-2)) z ∂η) + (∫ z, early (x 0) (x (-1)) z ∂η)) / 3 + ρ (x 0) := by
            have hiE (y : Equitable.Plane) : Integrable (early (x 0) y) η := hEin (x 0) y
            have hiL (y : Equitable.Plane) : Integrable (late (x 0) y) η := hLin (x 0) y
            have hu : Integrable (fun u : U => RF lam (x, u)) ζ := by
              have hpm : Measurable (fun u : U => ((x, u) : B)) := measurable_prodMk_left
              have hm : Measurable (fun u : U => RF lam (x, u)) := (hRFmeas lam).comp hpm
              apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
              constructor
              · apply Filter.Eventually.of_forall
                intro p
                have hp : Integrable (fun z => prework (sampleReq lam (0, (x, (p, z)))) (p, z) 0) η := by
                  have he : Measurable (fun z : ℝ => ((0 : UnitAddCircle), (x, (p, z))) : ℝ → Ω) :=
                    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
                  apply Integrable.of_bound ((hpremeas lam 0).comp he).aestronglyMeasurable
                    (total (sampleReq lam (0, (x, (p, 0)))) (block p 0))
                  apply Filter.Eventually.of_forall
                  intro z
                  have hh := hprework_upper (sampleReq lam (0, (x, (p, z)))) (p, z) 0
                  have hpos := hbusypos (x 0)
                  show ‖prework (sampleReq lam (0, (x, (p, z)))) (p, z) 0‖ ≤
                    total (sampleReq lam (0, (x, (p, 0)))) (block p 0)
                  rw [Real.norm_eq_abs, abs_of_nonneg (hprework_nonneg _ _ _)]
                  have heq : total (sampleReq lam (0, (x, (p, z)))) (block p 0) =
                      total (sampleReq lam (0, (x, (p, 0)))) (block p 0) := by rfl
                  rw [heq] at hh
                  linarith
                exact (((integrable_const ((((block p 0 : ℤ) : ℝ) + 2) / lam)).add
                  (integrable_const (Q lam x (block p 0)).toReal)).add hp).add (integrable_const (ρ (x 0)))
              · exact Integrable.of_finite
            rw [integral_prod _ hu, hphaseIntegral]
            have hb0 : block 0 0 = 0 := by norm_num [block]
            have hb1 : block 1 0 = -1 := by rw [hblockzero]; rfl
            have hb2 : block 2 0 = -2 := by rw [hblockzero]; rfl
            simp only [RF, hb0, hb1, hb2]
            simp_rw [(hprephase lam x _).1, (hprephase lam x _).2.1, (hprephase lam x _).2.2]
            have key : ∀ (a b : ℝ) (f g : ℝ → ℝ), Integrable f η → Integrable g η →
                (∫ y, a + (f y + g y) + b ∂η) = a + ((∫ y, f y ∂η) + ∫ y, g y ∂η) + b := by
              intro a b f g hf hg
              have h1 : (∫ y, a + (f y + g y) + b ∂η) = (∫ y, a + (f y + g y) ∂η) + ∫ _y, b ∂η :=
                integral_add ((integrable_const a).add (hf.add hg)) (integrable_const b)
              have h2 : (∫ y, a + (f y + g y) ∂η) = (∫ _y, a ∂η) + ∫ y, f y + g y ∂η :=
                integral_add (integrable_const a) (hf.add hg)
              have h3 : (∫ y, f y + g y ∂η) = (∫ y, f y ∂η) + ∫ y, g y ∂η := integral_add hf hg
              rw [h1, h2, h3, integral_const, integral_const]
              simp
            rw [key _ _ _ _ (hiL (x 1)) (hiL (x 2)), key _ _ _ _ (hiE (x (-1))) (hiL (x 1)),
              key _ _ _ _ (hiE (x (-2))) (hiE (x (-1)))]
            push_cast
            ring
          haveI hP0prob : IsProbabilityMeasure P0 := by
            dsimp only [P0]; infer_instance
          have hindInt {α : Type} [MeasurableSpace α] (μ : Measure α) (h : α → Equitable.Plane)
              (hh : Measurable h) (S : Set Equitable.Plane) (hS : MeasurableSet S) (f : α → ℝ)
              (hf : Integrable f μ) :
              Integrable (fun a => S.indicator (fun _ => (1 : ℝ)) (h a) * f a) μ :=
            hf.bdd_mul (c := 1) ((measurable_const.indicator hS).comp hh).aestronglyMeasurable
              (Filter.Eventually.of_forall (fun a => by
                by_cases hs : h a ∈ S <;> simp [hs]))
          have hevalInt (f : Equitable.Plane → ℝ) (hf : Measurable f) :
              (∫ x : J, f (x 0) ∂μJ) = ∫ y, f y ∂ν := by
            rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
              Measure.infinitePi_map_eval]
          have hevalIntegrable (f : Equitable.Plane → ℝ) (hf : Integrable f ν) :
              Integrable (fun x : J => f (x 0)) μJ := by
            have hf' : Integrable f (Measure.map (fun x : J => x 0) μJ) := by
              rw [Measure.infinitePi_map_eval]; exact hf
            exact hf'.comp_measurable (measurable_pi_apply 0)
          have hindMass (S : Set Equitable.Plane) (hS : MeasurableSet S) :
              (∫ y, S.indicator (fun _ => (1 : ℝ)) y ∂ν) = (ν S).toReal := by
            rw [integral_indicator_const 1 hS]
            simp [measureReal_def]
          have hKsum (x : Equitable.Plane) (hx : x ∈ M.spatial.R) :
              (∫ y, ∫ z, early x y z ∂η ∂ν) + (∫ y, ∫ z, late x y z ∂η ∂ν) + ρ x = transportMean := by
            rw [← (hkernelMean x hx).2]
            have h1 (y : Equitable.Plane) : (∫ z, early x y z + late x y z + ρ x ∂η) =
                (∫ z, early x y z ∂η) + (∫ z, late x y z ∂η) + ρ x := by
              have e1 : (∫ z, early x y z + late x y z + ρ x ∂η) =
                  (∫ z, early x y z + late x y z ∂η) + ∫ _z, ρ x ∂η :=
                integral_add ((hEin x y).add (hLin x y)) (integrable_const _)
              have e2 : (∫ z, early x y z + late x y z ∂η) = (∫ z, early x y z ∂η) + ∫ z, late x y z ∂η :=
                integral_add (hEin x y) (hLin x y)
              rw [e1, e2, integral_const]
              simp
            rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
            have e3 : (∫ y, (∫ z, early x y z ∂η) + (∫ z, late x y z ∂η) + ρ x ∂ν) =
                (∫ y, (∫ z, early x y z ∂η) + (∫ z, late x y z ∂η) ∂ν) + ∫ _y, ρ x ∂ν :=
              integral_add ((hEmid x).add (hLmid x)) (integrable_const _)
            have e4 : (∫ y, (∫ z, early x y z ∂η) + (∫ z, late x y z ∂η) ∂ν) =
                (∫ y, ∫ z, early x y z ∂η ∂ν) + ∫ y, ∫ z, late x y z ∂η ∂ν :=
              integral_add (hEmid x) (hLmid x)
            rw [e3, e4, integral_const]
            simp
          have hpairJ (S : Set Equitable.Plane) (hS : MeasurableSet S)
              (F : Equitable.Plane → Equitable.Plane → ℝ → ℝ)
              (hF : Measurable (fun p : (Equitable.Plane × Equitable.Plane) × ℝ => F p.1.1 p.1.2 p.2))
              (hFb : ∀ x y z, 0 ≤ F x y z ∧ F x y z ≤ busy y) (j : ℤ) (hj : j ≠ 0) :
              Integrable (fun x : J => S.indicator (fun _ => (1 : ℝ)) (x 0) * ∫ z, F (x 0) (x j) z ∂η) μJ ∧
              (∫ x : J, S.indicator (fun _ => (1 : ℝ)) (x 0) * ∫ z, F (x 0) (x j) z ∂η ∂μJ) =
                ∫ x, S.indicator (fun _ => (1 : ℝ)) x * ∫ y, ∫ z, F x y z ∂η ∂ν ∂ν := by
            obtain ⟨hi, he⟩ := hpairPull S hS F hF hFb j hj
            have h1 := hi.integral_prod_left
            refine ⟨h1.congr (Filter.Eventually.of_forall (fun x => by dsimp only; exact integral_const_mul _ _)), ?_⟩
            rw [integral_prod _ hi] at he
            simp only [integral_const_mul] at he
            exact he
          let mQ : ℝ → ℝ := fun lam => ∫ x : J, (Q lam x 0).toReal ∂μJ
          let Cw : ℝ → ℝ := fun lam => mQ lam + 1 / lam + transportMean
          have hRFS (lam : ℝ) (hl : 0 < lam) (ha : 0 < 1 / lam - bbar)
              (S : Set Equitable.Plane) (hS : MeasurableSet S) :
              Integrable (fun b : B => S.indicator (fun _ => (1 : ℝ)) (b.1 0) * RF lam b) β ∧
              (∫ b : B, S.indicator (fun _ => (1 : ℝ)) (b.1 0) * RF lam b ∂β) = (ν S).toReal * Cw lam := by
            have hint := hindInt β (fun b : B => b.1 0) ((measurable_pi_apply 0).comp measurable_fst)
              S hS _ (hRFint lam hl ha)
            refine ⟨hint, ?_⟩
            rw [show β = μJ.prod ζ from rfl, integral_prod _ hint]
            simp only [integral_const_mul, hRFphase lam]
            have hm0 : Measurable (fun x : J => x 0) := measurable_pi_apply 0
            have ht1 (k : ℤ) := hindInt μJ (fun x : J => x 0) hm0 S hS _ (hQint lam hl ha k)
            have ht4 : Integrable (fun x : J => S.indicator (fun _ => (1 : ℝ)) (x 0)) μJ :=
              hevalIntegrable (S.indicator (fun _ => (1 : ℝ))) ((integrable_const (1 : ℝ)).indicator hS)
            have ht5 (j : ℤ) (hj : j ≠ 0) := (hpairJ S hS late hpairMeasL hFbL j hj).1
            have ht7 (j : ℤ) (hj : j ≠ 0) := (hpairJ S hS early hpairMeasE hFbE j hj).1
            have ht9 := hindInt μJ (fun x : J => x 0) hm0 S hS _ (hevalIntegrable ρ hρint)
            have hpt : ∀ x : J, S.indicator (fun _ => (1 : ℝ)) (x 0) *
                (((Q lam x 0).toReal + (Q lam x (-1)).toReal + (Q lam x (-2)).toReal) / 3 + 1 / lam +
                ((∫ z, late (x 0) (x 1) z ∂η) + (∫ z, late (x 0) (x 2) z ∂η) +
                 (∫ z, early (x 0) (x (-1)) z ∂η) + (∫ z, late (x 0) (x 1) z ∂η) +
                 (∫ z, early (x 0) (x (-2)) z ∂η) + (∫ z, early (x 0) (x (-1)) z ∂η)) / 3 + ρ (x 0)) =
                  ((((S.indicator (fun _ => (1 : ℝ)) (x 0) * (Q lam x 0).toReal + S.indicator (fun _ => (1 : ℝ)) (x 0) * (Q lam x (-1)).toReal) +
                      S.indicator (fun _ => (1 : ℝ)) (x 0) * (Q lam x (-2)).toReal) / 3 + S.indicator (fun _ => (1 : ℝ)) (x 0) / lam) +
                    ((((2 * (S.indicator (fun _ => (1 : ℝ)) (x 0) * ∫ z, late (x 0) (x 1) z ∂η) +
                      S.indicator (fun _ => (1 : ℝ)) (x 0) * ∫ z, late (x 0) (x 2) z ∂η) +
                      2 * (S.indicator (fun _ => (1 : ℝ)) (x 0) * ∫ z, early (x 0) (x (-1)) z ∂η)) +
                      S.indicator (fun _ => (1 : ℝ)) (x 0) * ∫ z, early (x 0) (x (-2)) z ∂η) / 3)) +
                    S.indicator (fun _ => (1 : ℝ)) (x 0) * ρ (x 0) := by
              intro x; ring
            rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
            have hL : ∀ {f g : J → ℝ}, Integrable f μJ → Integrable g μJ →
                Integrable (fun x => f x + g x) μJ := fun hf hg => hf.add hg
            have hD : ∀ {f : J → ℝ}, Integrable f μJ → ∀ c : ℝ,
                Integrable (fun x => f x / c) μJ := fun hf c => hf.div_const c
            have hM : ∀ {f : J → ℝ} (c : ℝ), Integrable f μJ →
                Integrable (fun x => c * f x) μJ := fun c hf => hf.const_mul c
            have hA := hD (hL (hL (ht1 0) (ht1 (-1))) (ht1 (-2))) 3
            have hB := hD ht4 lam
            have hC := hD (hL (hL (hL (hM 2 (ht5 1 (by norm_num))) (ht5 2 (by norm_num)))
              (hM 2 (ht7 (-1) (by norm_num)))) (ht7 (-2) (by norm_num))) 3
            rw [integral_add (hL (hL hA hB) hC) ht9, integral_add (hL hA hB) hC,
              integral_add hA hB, integral_div, integral_div, integral_div,
              integral_add (hL (ht1 0) (ht1 (-1))) (ht1 (-2)), integral_add (ht1 0) (ht1 (-1)),
              integral_add (hL (hL (hM 2 (ht5 1 (by norm_num))) (ht5 2 (by norm_num)))
                (hM 2 (ht7 (-1) (by norm_num)))) (ht7 (-2) (by norm_num)),
              integral_add (hL (hM 2 (ht5 1 (by norm_num))) (ht5 2 (by norm_num)))
                (hM 2 (ht7 (-1) (by norm_num))),
              integral_add (hM 2 (ht5 1 (by norm_num))) (ht5 2 (by norm_num)),
              integral_const_mul, integral_const_mul,
              (hpairJ S hS late hpairMeasL hFbL 1 (by norm_num)).2,
              (hpairJ S hS late hpairMeasL hFbL 2 (by norm_num)).2,
              (hpairJ S hS early hpairMeasE hFbE (-1) (by norm_num)).2,
              (hpairJ S hS early hpairMeasE hFbE (-2) (by norm_num)).2,
              hQconditional lam 0 le_rfl S hS, hQconditional lam (-1) (by norm_num) S hS,
              hQconditional lam (-2) (by norm_num) S hS,
              hevalInt (S.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hS),
              hevalInt (fun y => S.indicator (fun _ => (1 : ℝ)) y * ρ y) ((measurable_const.indicator hS).mul hρmeas),
              hindMass S hS]
            -- remaining: combine the kernel terms
            have hIKL := hindInt ν (fun x => x) measurable_id S hS _ hLout
            have hIKE := hindInt ν (fun x => x) measurable_id S hS _ hEout
            have hIρ := hindInt ν (fun x => x) measurable_id S hS _ hρint
            have hcomb : (∫ x, S.indicator (fun _ => (1 : ℝ)) x * ∫ y, ∫ z, late x y z ∂η ∂ν ∂ν) + (∫ x, S.indicator (fun _ => (1 : ℝ)) x * ∫ y, ∫ z, early x y z ∂η ∂ν ∂ν) + (∫ x, S.indicator (fun _ => (1 : ℝ)) x * ρ x ∂ν) =
                (ν S).toReal * transportMean := by
              have e5 : (∫ x, S.indicator (fun _ => (1 : ℝ)) x * (∫ y, ∫ z, late x y z ∂η ∂ν) +
                  S.indicator (fun _ => (1 : ℝ)) x * (∫ y, ∫ z, early x y z ∂η ∂ν) ∂ν) +
                  (∫ x, S.indicator (fun _ => (1 : ℝ)) x * ρ x ∂ν) =
                  ∫ x, S.indicator (fun _ => (1 : ℝ)) x * (∫ y, ∫ z, late x y z ∂η ∂ν) +
                  S.indicator (fun _ => (1 : ℝ)) x * (∫ y, ∫ z, early x y z ∂η ∂ν) +
                  S.indicator (fun _ => (1 : ℝ)) x * ρ x ∂ν :=
                (integral_add (hIKL.add hIKE) hIρ).symm
              rw [← integral_add hIKL hIKE, e5]
              have he : (fun x => S.indicator (fun _ => (1 : ℝ)) x * (∫ y, ∫ z, late x y z ∂η ∂ν) + S.indicator (fun _ => (1 : ℝ)) x * (∫ y, ∫ z, early x y z ∂η ∂ν) + S.indicator (fun _ => (1 : ℝ)) x * ρ x) =ᵐ[ν]
                  fun x => S.indicator (fun _ => (1 : ℝ)) x * transportMean := by
                filter_upwards [hνmem] with x hx
                rw [← hKsum x hx]; ring
              rw [integral_congr_ae he, integral_mul_const, hindMass S hS]
            dsimp only [Cw, mQ]
            linear_combination hcomb
          have hev : MeasurePreserving (fun ω : Ω => ω.2.1 0) P0 ν :=
            (MeasurePreserving.mk (measurable_pi_apply 0) (by rw [Measure.infinitePi_map_eval])).comp
              ((measurePreserving_fst (μ := μJ) (ν := ζ)).comp
                (measurePreserving_snd (μ := Measure.dirac (0 : UnitAddCircle)) (ν := β)))
          have hP0fst : ∀ᵐ ω ∂P0, ω.1 = 0 := by
            have h : ∀ᵐ c ∂(Measure.dirac (0 : UnitAddCircle)), c = 0 := by
              rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl
            exact (measurePreserving_fst (μ := Measure.dirac (0 : UnitAddCircle)) (ν := β)).quasiMeasurePreserving.ae h
          have hW0 (lam : M.StableRate) : ∀ᵐ ω ∂P0,
              (π lam).execution.waiting 0 ω = ENNReal.ofReal (RF lam.val ω.2) := by
            rw [hexecution]
            have hg := hsampleGood lam.val lam.property.1 (hstablea lam) (Measure.dirac 0)
            filter_upwards [hg, hP0fst] with ω hω h1
            obtain ⟨c, b⟩ := ω
            simp only at h1 hω
            subst h1
            change (sched (sampleReq lam.val ((0 : UnitAddCircle), b)) b.2).waiting
              (sampleReq lam.val ((0 : UnitAddCircle), b)) 0 = _
            rw [hwaiting (sampleReq lam.val ((0 : UnitAddCircle), b)) b.2 0 (by rw [hWQ]; exact hω _)]
            congr 1
            rw [hdepSample]
            simp only [startBlock, RF, sampleReq, hcval0]
            push_cast
            ring
          have hcond (lam : M.StableRate) (S : Set Equitable.Plane) (hS : MeasurableSet S) :
              (∫⁻ ω in (A.input ⟨lam.val, lam.property.1⟩).renewal.mark 0 ⁻¹' (S ×ˢ Set.univ),
                (π lam).execution.waiting 0 ω ∂P0) = ν S * ENNReal.ofReal (Cw lam.val) := by
            have hT : (A.input ⟨lam.val, lam.property.1⟩).renewal.mark 0 ⁻¹' (S ×ˢ Set.univ) =
                {ω : Ω | ω.2.1 0 ∈ S} := by
              ext ω; exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
            have hTm : MeasurableSet {ω : Ω | ω.2.1 0 ∈ S} :=
              ((measurable_pi_apply 0).comp measurable_snd.fst) hS
            rw [hT, ← lintegral_indicator hTm]
            have he : {ω : Ω | ω.2.1 0 ∈ S}.indicator ((π lam).execution.waiting 0) =ᵐ[P0]
                fun ω => ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) (ω.2.1 0) * RF lam.val ω.2) := by
              filter_upwards [hW0 lam] with ω hω
              by_cases hs : ω.2.1 0 ∈ S
              · rw [Set.indicator_of_mem (show ω ∈ {ω : Ω | ω.2.1 0 ∈ S} from hs), hω,
                  Set.indicator_of_mem hs, one_mul]
              · rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω | ω.2.1 0 ∈ S} from hs),
                  Set.indicator_of_notMem hs, zero_mul, ENNReal.ofReal_zero]
            rw [lintegral_congr_ae he]
            have hmeas : Measurable (fun b : B => ENNReal.ofReal
                (S.indicator (fun _ => (1 : ℝ)) (b.1 0) * RF lam.val b)) :=
              (((measurable_const.indicator hS).comp ((measurable_pi_apply 0).comp measurable_fst)).mul
                (hRFmeas lam.val)).ennreal_ofReal
            rw [show (∫⁻ ω, ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) (ω.2.1 0) * RF lam.val ω.2) ∂P0) =
                ∫⁻ b, ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) (b.1 0) * RF lam.val b) ∂β from
                (measurePreserving_snd (μ := Measure.dirac (0 : UnitAddCircle)) (ν := β)).lintegral_comp hmeas]
            obtain ⟨hint, hval⟩ := hRFS lam.val lam.property.1 (hstablea lam) S hS
            rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun b =>
                mul_nonneg (by by_cases hs : b.1 0 ∈ S <;> simp [hs]) (hRFnonneg lam.val lam.property.1 b))),
              hval, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top ν S)]
          have hmeanW (lam : M.StableRate) :
              (π lam).execution.meanWaiting = ENNReal.ofReal (Cw lam.val) := by
            have h := hcond lam Set.univ MeasurableSet.univ
            rw [Set.univ_prod_univ, Set.preimage_univ, Measure.restrict_univ, measure_univ, one_mul] at h
            exact h
          have hunb (lam : M.StableRate) : (π lam).SpatiallyUnbiased M.spatial.R := by
            intro S hS hSR hpos
            have hT : (A.input ⟨lam.val, lam.property.1⟩).renewal.mark 0 ⁻¹' (S ×ˢ Set.univ) =
                (fun ω : Ω => ω.2.1 0) ⁻¹' S := by
              ext ω; exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
            have hPS : (A.input ⟨lam.val, lam.property.1⟩).renewal.palm.P0
                ((A.input ⟨lam.val, lam.property.1⟩).renewal.mark 0 ⁻¹' (S ×ˢ Set.univ)) = ν S := by
              change P0 _ = _
              rw [hT]; exact hev.measure_preimage hS.nullMeasurableSet
            rw [hPS] at hpos
            unfold Execution.meanWaitingOn MarkedRenewal.expectedOn
            rw [hPS, hmeanW lam]
            change (∫⁻ ω in _, (π lam).execution.waiting 0 ω ∂P0) / ν S = _
            rw [hcond lam S hS, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top ν S)]
          have htM : 0 ≤ transportMean := by
            have h : 0 ≤ ∫ x, busy x * ρ x ∂ν :=
              integral_nonneg (fun x => mul_nonneg (hbusypos x).le (norm_nonneg _))
            dsimp only [transportMean]
            have := div_nonneg h hbbar.le
            linarith
          have hCw_nonneg (lam : M.StableRate) : 0 ≤ Cw lam.val := by
            have h1 : 0 ≤ mQ lam.val := integral_nonneg (fun _ => ENNReal.toReal_nonneg)
            have h2 : 0 ≤ 1 / lam.val := (one_div_pos.mpr lam.property.1).le
            dsimp only [Cw]
            linarith
          have hcost (lam : M.StableRate) : (π lam).cost ≤ ENNReal.ofReal (Cw lam.val + 2) := by
            have hwm := (hEcostmeas ⟨lam.val, lam.property.1⟩ (hstablea lam) 0).1
            rw [← hexecution] at hwm
            change (∫⁻ ω, (π lam).execution.waiting 0 ω +
              (((A.input ⟨lam.val, lam.property.1⟩).renewal.request ω 0).duration : ℝ≥0∞) ∂P0) ≤ _
            rw [lintegral_add_left' hwm]
            have hd : (∫⁻ ω, (((A.input ⟨lam.val, lam.property.1⟩).renewal.request ω 0).duration : ℝ≥0∞) ∂P0) ≤ 2 := by
              calc _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) ∂P0 := by
                    apply lintegral_mono_ae
                    filter_upwards [hev.quasiMeasurePreserving.ae hνmem] with ω hω
                    show ENNReal.ofReal (1 + ρ (ω.2.1 0)) ≤ 2
                    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
                    exact ENNReal.ofReal_le_ofReal (by linarith [hnorm _ hω])
                _ = 2 := by simp
            have hmw := hmeanW lam
            change (∫⁻ ω, (π lam).execution.waiting 0 ω ∂P0) = _ at hmw
            rw [hmw, ENNReal.ofReal_add (hCw_nonneg lam) (by norm_num),
              show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
            gcongr
          let Xf : ℝ → ℝ := fun a => ((1 - Real.exp (-3 * a ^ 2 / 32))⁻¹) ^ (1 / 4 : ℝ)
          have hCw_le (lam : M.StableRate) :
              Cw lam.val ≤ 64 / (1 / lam.val - bbar) * Xf (1 / lam.val - bbar) + 1 / lam.val + transportMean := by
            have ha := hstablea lam
            have hq := hQbound lam.val lam.property.1 ha 0
            have hfin := hqueueBound_fin lam.val ha
            have hmQ : mQ lam.val ≤ 64 / (1 / lam.val - bbar) * Xf (1 / lam.val - bbar) := by
              dsimp only [mQ]
              rw [integral_toReal (hQmeas lam.val 0).aemeasurable
                (by filter_upwards [hQfin lam.val lam.property.1 ha] with x hx; exact hx 0)]
              refine (ENNReal.toReal_mono hfin.ne hq).trans (le_of_eq ?_)
              dsimp only [queueBound, Xf]
              generalize 1 / lam.val - bbar = a at ha ⊢
              have hexp : Real.exp (-3 * a ^ 2 / 32) < 1 :=
                Real.exp_lt_one_iff.mpr (by have h := sq_pos_of_pos ha; linarith only [h])
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
                ← ENNReal.ofReal_inv_of_pos (by linarith),
                ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (by linarith)) (by norm_num),
                ← ENNReal.ofReal_mul (div_pos (by norm_num) ha).le, ENNReal.toReal_ofReal]
              have : 0 ≤ ((1 - Real.exp (-3 * a ^ 2 / 32))⁻¹) ^ (1 / 4 : ℝ) :=
                Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _
              exact mul_nonneg (div_pos (by norm_num) ha).le this
            dsimp only [Cw]
            linarith
          have hk : Tendsto (fun a : ℝ => a * Xf a) (𝓝[>] 0) (𝓝 0) := by
            have hup : Tendsto (fun a : ℝ => ((64 / 3) * a ^ 2) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
              have hc : Continuous (fun a : ℝ => ((64 / 3) * a ^ 2) ^ (1 / 4 : ℝ)) :=
                (continuous_const.mul (continuous_pow 2)).rpow_const (fun _ => Or.inr (by norm_num))
              have h0 := hc.tendsto 0
              rw [show ((64 / 3 : ℝ) * (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) = 0 by
                rw [sq, mul_zero, mul_zero, Real.zero_rpow (by norm_num)]] at h0
              exact h0.mono_left nhdsWithin_le_nhds
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
            · filter_upwards [self_mem_nhdsWithin] with a ha
              have ha' : 0 < a := ha
              have hX : 0 < 1 - Real.exp (-3 * a ^ 2 / 32) := by
                have := Real.exp_lt_one_iff.mpr (show -3 * a ^ 2 / 32 < 0 by have h := sq_pos_of_pos ha'; linarith only [h])
                linarith
              exact mul_nonneg ha'.le (Real.rpow_nonneg (inv_nonneg.mpr hX.le) _)
            · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha ha1
              have ha' : 0 < a := ha
              have ha1' : a < 1 := ha1.2
              set s := 3 * a ^ 2 / 32 with hs_def
              have hs : 0 < s := by positivity
              have hs1 : s ≤ 1 := by
                have h := pow_lt_one₀ ha'.le ha1' (by norm_num : (2 : ℕ) ≠ 0)
                linarith only [h, hs_def]
              have hexp : Real.exp (-3 * a ^ 2 / 32) ≤ (1 + s)⁻¹ := by
                have h1 := Real.add_one_le_exp s
                rw [show -3 * a ^ 2 / 32 = -s by rw [hs_def]; ring, Real.exp_neg]
                exact inv_anti₀ (by linarith) (by linarith)
              have hX : s / 2 ≤ 1 - Real.exp (-3 * a ^ 2 / 32) := by
                have h2 : s / 2 ≤ 1 - (1 + s)⁻¹ := by
                  rw [show 1 - (1 + s)⁻¹ = s / (1 + s) by field_simp <;> ring]
                  exact div_le_div_of_nonneg_left hs.le (by linarith) (by linarith)
                linarith
              have hXpos : 0 < 1 - Real.exp (-3 * a ^ 2 / 32) := lt_of_lt_of_le (by positivity) hX
              have hinv : (1 - Real.exp (-3 * a ^ 2 / 32))⁻¹ ≤ 2 / s := by
                rw [show 2 / s = (s / 2)⁻¹ from (inv_div s 2).symm]
                exact inv_anti₀ (by positivity) hX
              have heq : a * Xf a = (a ^ 4 * (1 - Real.exp (-3 * a ^ 2 / 32))⁻¹) ^ (1 / 4 : ℝ) := by
                dsimp only [Xf]
                rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hXpos.le)]
                congr 1
                rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
                exact (Real.pow_rpow_inv_natCast ha'.le (by norm_num)).symm
              rw [heq]
              apply Real.rpow_le_rpow (by positivity)
              · calc a ^ 4 * (1 - Real.exp (-3 * a ^ 2 / 32))⁻¹ ≤ a ^ 4 * (2 / s) :=
                      mul_le_mul_of_nonneg_left hinv (by positivity)
                  _ = 64 / 3 * a ^ 2 := by rw [hs_def]; field_simp <;> ring
              · norm_num
          have hvalT : Tendsto (fun lam : M.StableRate => lam.val) M.stableHeavy (𝓝 (1 / bbar)) := by
            have h1 : Tendsto (fun lam : M.StableRate => M.workload lam.val) M.stableHeavy (𝓝 1) := by
              have h : Tendsto (fun lam : M.StableRate => M.workload lam.val) M.stableHeavy
                  (nhdsWithin 1 (Set.Iio 1)) := tendsto_comap.comp tendsto_comap
              exact h.mono_right nhdsWithin_le_nhds
            have h2 : Tendsto (fun lam : M.StableRate => lam.val * bbar) M.stableHeavy (𝓝 1) := by
              have h3 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
              simp only [ENNReal.toReal_one] at h3
              refine h3.congr (fun lam => ?_)
              show (M.workload lam.val).toReal = _
              rw [hwork _ lam.property.1.le, ENNReal.toReal_ofReal (mul_nonneg lam.property.1.le hbbar.le)]
            have h4 := h2.div_const bbar
            refine h4.congr (fun lam => ?_)
            exact mul_div_cancel_right₀ _ hbbar.ne'
          have haT : Tendsto (fun lam : M.StableRate => 1 / lam.val - bbar) M.stableHeavy (𝓝[>] 0) := by
            apply tendsto_nhdsWithin_iff.mpr
            refine ⟨?_, Filter.Eventually.of_forall (fun lam => hstablea lam)⟩
            have h := ((hvalT.inv₀ (one_div_pos.mpr hbbar).ne').sub_const bbar)
            simp only [one_div, inv_inv, sub_self] at h
            simpa only [one_div] using h
          let U : M.StableRate → ℝ := fun lam =>
            (64 / (1 / lam.val - bbar) * Xf (1 / lam.val - bbar) + 1 / lam.val + transportMean + 2) *
              (1 - lam.val * bbar) ^ 2
          have hUeq (lam : M.StableRate) : U lam = 64 * lam.val ^ 2 * ((1 / lam.val - bbar) * Xf (1 / lam.val - bbar)) +
              (1 / lam.val + transportMean + 2) * (1 - lam.val * bbar) ^ 2 := by
            have hl := lam.property.1
            have ha := hstablea lam
            have hl' : lam.val ≠ 0 := hl.ne'
            have he : 1 - lam.val * bbar = lam.val * (1 / lam.val - bbar) := by
              rw [mul_sub, mul_one_div_cancel hl']
            dsimp only [U]
            rw [he]
            have ha' : (1 / lam.val - bbar) ≠ 0 := ha.ne'
            generalize 1 / lam.val - bbar = a at ha' ⊢
            generalize Xf a = X
            field_simp
            ring
          have hUT : Tendsto U M.stableHeavy (𝓝 0) := by
            have h1 := ((tendsto_const_nhds (x := (64 : ℝ))).mul (hvalT.pow 2)).mul (hk.comp haT)
            have h2 := (((hvalT.inv₀ (by positivity)).add (tendsto_const_nhds (x := transportMean))).add
              (tendsto_const_nhds (x := (2 : ℝ)))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
                (hvalT.mul_const bbar) |>.pow 2)
            have h3 := h1.add h2
            have h4 : Tendsto U M.stableHeavy (𝓝 ((64 : ℝ) * (1 / bbar) ^ 2 * 0 +
                ((1 / bbar)⁻¹ + transportMean + 2) * (1 - 1 / bbar * bbar) ^ 2)) :=
              h3.congr (fun lam => by rw [hUeq lam]; simp only [Function.comp_apply, one_div])
            have h5 : (64 : ℝ) * (1 / bbar) ^ 2 * 0 +
                ((1 / bbar)⁻¹ + transportMean + 2) * (1 - 1 / bbar * bbar) ^ 2 = 0 := by
              rw [one_div_mul_cancel hbbar.ne']; ring
            rwa [h5] at h4
          refine ⟨Ω, inferInstance, A, π, hheavy, fun lam => ⟨hπadmissible lam, hunb lam, ?_⟩, ?_⟩
          · exact lt_of_le_of_lt (hcost lam) ENNReal.ofReal_lt_top
          · have hT := ENNReal.tendsto_ofReal hUT
            rw [ENNReal.ofReal_zero] at hT
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
            · intro lam; exact zero_le
            · intro lam
              simp only [hfinite]
              calc (π lam).cost * ENNReal.ofReal ((1 - lam.val * bbar) ^ 2)
                  ≤ ENNReal.ofReal (Cw lam.val + 2) * ENNReal.ofReal ((1 - lam.val * bbar) ^ 2) := by
                    exact mul_le_mul_of_nonneg_right (hcost lam) zero_le
                _ = ENNReal.ofReal ((Cw lam.val + 2) * (1 - lam.val * bbar) ^ 2) :=
                    (ENNReal.ofReal_mul (by linarith [hCw_nonneg lam])).symm
                _ ≤ ENNReal.ofReal (U lam) := by
                    apply ENNReal.ofReal_le_ofReal
                    dsimp only [U]
                    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                    linarith [hCw_le lam]
