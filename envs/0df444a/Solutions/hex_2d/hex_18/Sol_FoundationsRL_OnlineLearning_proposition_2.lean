-- Prove2me | solution 1 for FoundationsRL.OnlineLearning.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:10.293956+00:00
-- url     : https://prove2.me/submissions/9c4f4988-4081-4fd7-ba2d-9d1e9af5d344

import Mathlib
import Definitions.hex_cc.hex_dc.Def_FoundationsRL_OnlineLearning_Protocol
import Definitions.hex_6b.hex_f7.Def_FoundationsRL_OnlineLearning_ExcessRisk

open MeasureTheory ProbabilityTheory

namespace EWVIIIP2

theorem indep_integral {Ω E : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Measure E) [IsProbabilityMeasure M]
    (hm : m ≤ mΩ) (Z : Ω → E) (hZ : Measurable Z) (hlaw : P.map Z = M)
    (hind : Indep m (MeasurableSpace.comap Z mE) P) (g : Ω × E → ℝ)
    (hg : Measurable[m.prod mE] g) (hgi : Integrable g (P.prod M)) :
    Integrable (fun ω => g (ω, Z ω)) P ∧ ∫ ω, g (ω, Z ω) ∂P = ∫ ω, ∫ z, g (ω, z) ∂M ∂P := by
  have hid : @Measurable Ω Ω mΩ m id := fun s hs => hm s hs
  have hIF : @IndepFun Ω Ω E mΩ m mE id Z P := by
    rw [@IndepFun_iff_Indep Ω Ω E mΩ m mE]
    simpa [MeasurableSpace.comap_id] using hind
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (mβ := m) (mβ' := mE) (f := id) (g := Z) (μ := P)
    ⟨id, hid, Filter.EventuallyEq.rfl⟩ hZ.aemeasurable).1 hIF
  have htrim : @Measure.map Ω Ω mΩ m id P = P.trim hm := by
    refine @Measure.ext Ω m _ _ fun s hs => ?_
    rw [@Measure.map_apply Ω Ω mΩ m _ _ hid s hs, trim_measurableSet_eq hm hs]
    rfl
  rw [htrim, hlaw] at hmap
  have hle : m.prod mE ≤ (mΩ.prod mE : MeasurableSpace (Ω × E)) := by
    exact sup_le_sup_right (MeasurableSpace.comap_mono hm) _
  have hQ : @Measure.prod Ω E m mE (P.trim hm) M = (P.prod M).trim hle := by
    refine @Measure.prod_eq Ω E m mE (P.trim hm) _ M _ _ fun s t hs ht => ?_
    have hst : MeasurableSet[m.prod mE] (s ×ˢ t) := @MeasurableSet.prod Ω E m mE s t hs ht
    rw [trim_measurableSet_eq hle hst, Measure.prod_prod, trim_measurableSet_eq hm hs]
  rw [hQ] at hmap
  have hφ : @Measurable Ω (Ω × E) mΩ (m.prod mE) (fun ω => (id ω, Z ω)) :=
    Measurable.prodMk (f := id) hid hZ
  have hgT : Integrable g ((P.prod M).trim hle) :=
    hgi.trim hle hg.stronglyMeasurable
  have hgm : Integrable g
      (@Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω => (id ω, Z ω)) P) := by
    rw [hmap]; exact hgT
  refine ⟨?_, ?_⟩
  · exact (@integrable_map_measure Ω ℝ mΩ P _ _ (Ω × E) (m.prod mE) (fun ω => (id ω, Z ω)) g
      hg.stronglyMeasurable.aestronglyMeasurable ⟨_, hφ, Filter.EventuallyEq.rfl⟩).1 hgm
  · have h1 := @integral_map Ω ℝ _ _ mΩ P (Ω × E) (m.prod mE) _ ⟨_, hφ, Filter.EventuallyEq.rfl⟩ g
      hg.stronglyMeasurable.aestronglyMeasurable
    have hmap' : @Measure.map Ω (Ω × E) mΩ (m.prod mE) (fun ω => (ω, Z ω)) P =
        (P.prod M).trim hle := hmap
    simp only [id] at h1
    rw [← h1, hmap', ← integral_trim hle hg.stronglyMeasurable,
      integral_prod g hgi]

end EWVIIIP2

open MeasureTheory ProbabilityTheory FoundationsRL.OnlineLearning in
theorem solution {X Y V Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommGroup V] [Module ℝ V] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Mstar : Measure (X × Y)) [IsProbabilityMeasure Mstar]
    (Yp : Set V) (hYp : Convex ℝ Yp) (ℓ : V → Y → ℝ) (hℓ : ∀ b, ConvexOn ℝ Yp fun a => ℓ a b)
    (F : Set (X → V)) (hF : F.Nonempty) (hFYp : ∀ f ∈ F, ∀ x, f x ∈ Yp)
    (hFint : ∀ f ∈ F, Integrable (fun z : X × Y => ℓ (f z.1) z.2) Mstar)
    (T : ℕ) (hT : 0 < T)
    (Z : ℕ → Ω → X × Y) (hZ : ∀ t, Measurable (Z t)) (hZlaw : ∀ t, P.map (Z t) = Mstar)
    (hZindep : iIndepFun Z P)
    (𝓖 : ℕ → MeasurableSpace Ω) (h𝓖 : ∀ t, 𝓖 t ≤ mΩ)
    (h𝓖Z : ∀ t, Indep (𝓖 t) (MeasurableSpace.comap (Z t) inferInstance) P)
    (fhat : ℕ → Ω → X → V) (hfhatYp : ∀ t < T, ∀ ω x, fhat t ω x ∈ Yp)
    (hfhatm : ∀ t < T, Measurable[(𝓖 t).prod inferInstance]
      fun p : Ω × (X × Y) => ℓ (fhat t p.1 p.2.1) p.2.2)
    (hfhatint : ∀ t < T,
      Integrable (fun p : Ω × (X × Y) => ℓ (fhat t p.1 p.2.1) p.2.2) (P.prod Mstar))
    (havgint : Integrable
      (fun p : Ω × (X × Y) => ℓ (onlineAverage T (fun t => fhat t p.1) p.2.1) p.2.2) (P.prod Mstar))
    (hbdd : ∀ᵐ ω ∂P, BddBelow (Set.range fun f : F =>
      cumLoss ℓ (fun _ => (f : X → V)) (fun t => (Z t ω).1) (fun t => (Z t ω).2) T))
    (hReg : Integrable (fun ω =>
      regret ℓ F (fun t => fhat t ω) (fun t => (Z t ω).1) (fun t => (Z t ω).2) T) P) :
    ∫ ω, excessRisk ℓ Mstar F (onlineAverage T fun t => fhat t ω) ∂P ≤
      (1 / T : ℝ) *
        ∫ ω, regret ℓ F (fun t => fhat t ω) (fun t => (Z t ω).1) (fun t => (Z t ω).2) T ∂P := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  -- per-round losses and the independence identity
  set A : ℕ → Ω → ℝ := fun t ω => ℓ (fhat t ω (Z t ω).1) (Z t ω).2 with hA
  set I : ℕ → ℝ := fun t => ∫ ω, ∫ z, ℓ (fhat t ω z.1) z.2 ∂Mstar ∂P with hI
  have key : ∀ t < T, Integrable (A t) P ∧ ∫ ω, A t ω ∂P = I t := by
    intro t ht
    exact EWVIIIP2.indep_integral (𝓖 t) Mstar (h𝓖 t) (Z t) (hZ t) (hZlaw t) (h𝓖Z t)
      (fun p : Ω × (X × Y) => ℓ (fhat t p.1 p.2.1) p.2.2) (hfhatm t ht) (hfhatint t ht)
  set C : Ω → ℝ := fun ω => ∑ t ∈ Finset.range T, A t ω with hC
  set B : Ω → ℝ := fun ω => bestCumLoss ℓ F (fun t => (Z t ω).1) (fun t => (Z t ω).2) T with hB
  have hRegCB : (fun ω => regret ℓ F (fun t => fhat t ω) (fun t => (Z t ω).1)
      (fun t => (Z t ω).2) T) = fun ω => C ω - B ω := rfl
  have hCint : Integrable C P :=
    integrable_finsetSum _ fun t ht => (key t (Finset.mem_range.1 ht)).1
  have hBint : Integrable B P := by
    have := hCint.sub hReg
    rw [hRegCB] at this
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp
  have hEC : ∫ ω, C ω ∂P = ∑ t ∈ Finset.range T, I t := by
    rw [integral_finsetSum _ fun t ht => (key t (Finset.mem_range.1 ht)).1]
    exact Finset.sum_congr rfl fun t ht => (key t (Finset.mem_range.1 ht)).2
  have hEReg : ∫ ω, regret ℓ F (fun t => fhat t ω) (fun t => (Z t ω).1)
      (fun t => (Z t ω).2) T ∂P = ∫ ω, C ω ∂P - ∫ ω, B ω ∂P := by
    rw [hRegCB, integral_sub hCint hBint]
  -- the benchmark
  have hBle : ∀ f ∈ F, ∫ ω, B ω ∂P ≤ T * expectedLoss ℓ Mstar f := by
    intro f hf
    have hlaw : ∀ t, Integrable (fun ω => ℓ (f (Z t ω).1) (Z t ω).2) P ∧
        ∫ ω, ℓ (f (Z t ω).1) (Z t ω).2 ∂P = expectedLoss ℓ Mstar f := by
      intro t
      have hi := hFint f hf
      rw [← hZlaw t] at hi
      refine ⟨hi.comp_measurable (hZ t), ?_⟩
      rw [expectedLoss, ← hZlaw t, integral_map (hZ t).aemeasurable hi.aestronglyMeasurable]
    calc ∫ ω, B ω ∂P ≤ ∫ ω, ∑ t ∈ Finset.range T, ℓ (f (Z t ω).1) (Z t ω).2 ∂P := by
          refine integral_mono_ae hBint (integrable_finsetSum _ fun t _ => (hlaw t).1) ?_
          filter_upwards [hbdd] with ω hω
          exact ciInf_le hω (⟨f, hf⟩ : F)
      _ = T * expectedLoss ℓ Mstar f := by
          rw [integral_finsetSum _ fun t _ => (hlaw t).1]
          simp [fun t => (hlaw t).2]
  have hc : (1 / T : ℝ) * ∫ ω, B ω ∂P ≤ ⨅ g : F, expectedLoss ℓ Mstar g := by
    have : Nonempty F := hF.to_subtype
    refine le_ciInf fun g => ?_
    have := hBle g g.2
    rw [one_div, inv_mul_le_iff₀ hTr]
    exact this
  -- Jensen
  have hJ : ∀ᵐ ω ∂P, expectedLoss ℓ Mstar (onlineAverage T fun t => fhat t ω) ≤
      (1 / T : ℝ) * ∑ t ∈ Finset.range T, ∫ z, ℓ (fhat t ω z.1) z.2 ∂Mstar := by
    have hsec : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T,
        Integrable (fun z : X × Y => ℓ (fhat t ω z.1) z.2) Mstar := by
      rw [Filter.eventually_all_finset]
      intro t ht
      exact (hfhatint t (Finset.mem_range.1 ht)).prod_right_ae
    filter_upwards [hsec, havgint.prod_right_ae] with ω hω havg
    have hpt : ∀ z : X × Y, ℓ (onlineAverage T (fun t => fhat t ω) z.1) z.2 ≤
        ∑ t ∈ Finset.range T, (1 / T : ℝ) * ℓ (fhat t ω z.1) z.2 := by
      intro z
      have h := (hℓ z.2).map_sum_le (t := Finset.range T) (w := fun _ => (1 / T : ℝ))
        (p := fun t => fhat t ω z.1) (fun _ _ => by positivity)
        (by simp [Finset.card_range]; field_simp)
        (fun t ht => hfhatYp t (Finset.mem_range.1 ht) ω z.1)
      simp only [smul_eq_mul] at h
      simpa [onlineAverage, Finset.smul_sum] using h
    unfold expectedLoss
    calc ∫ z, ℓ (onlineAverage T (fun t => fhat t ω) z.1) z.2 ∂Mstar
        ≤ ∫ z, ∑ t ∈ Finset.range T, (1 / T : ℝ) * ℓ (fhat t ω z.1) z.2 ∂Mstar :=
          integral_mono havg (integrable_finsetSum _ fun t ht => (hω t ht).const_mul _) hpt
      _ = _ := by
          rw [integral_finsetSum _ fun t ht => (hω t ht).const_mul _, Finset.mul_sum]
          simp only [integral_const_mul]
  have hLavg : Integrable (fun ω => expectedLoss ℓ Mstar (onlineAverage T fun t => fhat t ω)) P :=
    havgint.integral_prod_left
  have hEJ : ∫ ω, expectedLoss ℓ Mstar (onlineAverage T fun t => fhat t ω) ∂P ≤
      (1 / T : ℝ) * ∑ t ∈ Finset.range T, I t := by
    have hint : Integrable (fun ω => (1 / T : ℝ) *
        ∑ t ∈ Finset.range T, ∫ z, ℓ (fhat t ω z.1) z.2 ∂Mstar) P :=
      (integrable_finsetSum _ fun t ht =>
        (hfhatint t (Finset.mem_range.1 ht)).integral_prod_left).const_mul _
    calc _ ≤ ∫ ω, (1 / T : ℝ) * ∑ t ∈ Finset.range T, ∫ z, ℓ (fhat t ω z.1) z.2 ∂Mstar ∂P :=
          integral_mono_ae hLavg hint hJ
      _ = _ := by
          rw [integral_const_mul, integral_finsetSum _ fun t ht =>
            (hfhatint t (Finset.mem_range.1 ht)).integral_prod_left]
  -- assemble
  have hLHS : ∫ ω, excessRisk ℓ Mstar F (onlineAverage T fun t => fhat t ω) ∂P =
      ∫ ω, expectedLoss ℓ Mstar (onlineAverage T fun t => fhat t ω) ∂P -
        ⨅ g : F, expectedLoss ℓ Mstar g := by
    unfold excessRisk
    rw [integral_sub hLavg (integrable_const _), integral_const]
    simp
  rw [hLHS, hEReg, mul_sub, hEC]
  linarith
