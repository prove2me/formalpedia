-- Prove2me | solution 1 for Roberts1997.RWM.rwm_langevin_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:36.183551+00:00
-- url     : https://prove2.me/submissions/1636ca8b-270b-494d-9364-8b3d6936cc4e

import Definitions.hex_7d.hex_11.Def_Roberts1997_RWM_LibA
import Definitions.hex_90.hex_77.Def_Roberts1997_RWM_LibB3c
import Definitions.hex_a9.hex_e1.Def_Roberts1997_RWM_LibC
import Definitions.hex_e4.hex_98.Def_Roberts1997_RWM_LibD
import Theorems.hex_91.hex_3c.Thm_EthierKurtz_state_dependent_diffusion_approximation


open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM

variable {f : ℝ → ℝ}

theorem natFilt_eq (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) (t : ℝ≥0) :
    natFilt (Xc f N l) (Bc f N l) (Ac f N l) t = ⨆ s : {s : ℝ≥0 // s ≤ t},
      (MeasurableSpace.comap (Xc f N l s.val) inferInstance ⊔
        MeasurableSpace.comap (Bc f N l s.val) inferInstance ⊔
        ⨆ i : Fin 1, ⨆ j : Fin 1,
          MeasurableSpace.comap (fun w => Ac f N l s.val w i j) inferInstance) := by
  show _ ⊓ _ = _
  refine inf_eq_left.2 (iSup_le fun s => sup_le (sup_le ?_ ?_) (iSup_le fun i => iSup_le fun j => ?_))
  · exact (Xc_measurable hf N l s.val).comap_le
  · exact (Bc_measurable hf N l s.val).comap_le
  · exact (Ac_measurable hf N l s.val i j).comap_le

theorem dimN_ge (n : ℕ) : 2 ≤ dimN n := le_max_right _ _

noncomputable def nuK (hf : IsRegularTarget f) (k : ℤ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Measure.map toE1 (condInit f k), by
    have := Xc_zero_law hf 2 le_rfl 1 k
    have hP := condLaw_isProb hf 2 le_rfl k
    rw [← this]
    exact Measure.isProbabilityMeasure_map (Xc_measurable hf 2 1 0).aemeasurable⟩

theorem cond_coupling (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (k : ℤ) :
    ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => Xc f (dimN n) l t w) (condLaw f (dimN n) k)) ∧
      EthierKurtz.IsContinuousDiffusionLaw (aE f l) (bE f l) (nuK hf k) Q
        (fun t z => z.1.val t) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by
  have : ∀ n, IsProbabilityMeasure (condLaw f (dimN n) k) :=
    fun n => condLaw_isProb hf (dimN n) (dimN_ge n) k
  exact EthierKurtz.state_dependent_diffusion_approximation (Ω := fun n => Omega (dimN n))
    (aE f l) (bE f l) (aE_continuous f l) (bE_continuous hf l) (aE_posSemidef hf l)
    (langevin_wellposed hf l hl)
    (fun n => condLaw f (dimN n) k)
    (fun n => Xc f (dimN n) l) (fun n => Bc f (dimN n) l) (fun n => Ac f (dimN n) l)
    (fun n t => Xc_measurable hf _ l t) (fun n t => Bc_measurable hf _ l t)
    (fun n t i j => Ac_measurable hf _ l t i j)
    (fun n => Xc_cadlag f _ l) (fun n => Bc_cadlag f _ l) (fun n i j => Ac_cadlag f _ l i j)
    (fun n t w i j => by fin_cases i; fin_cases j; rfl)
    (fun n w s t hst => Ac_inc hf _ (dimN_ge n) l hl w s t hst)
    (fun n => natFilt (Xc f (dimN n) l) (Bc f (dimN n) l) (Ac f (dimN n) l))
    (fun n t => natFilt_eq hf _ l t)
    (fun n i => by fin_cases i; exact mart_M hf _ (dimN_ge n) l hl k)
    (fun n i j => by fin_cases i; fin_cases j; exact mart_MM hf _ (dimN_ge n) l hl k)
    (fun r hr T hT => hXjump hf l hl k r hr T hT)
    (fun r hr T hT => hBjump hf l hl k r hr T hT)
    (fun r hr T hT i j => hAjump hf l hl k r hr T hT i j)
    (fun r hr T hT i ε hε => hBconv hf l hl k r hr T hT i ε hε)
    (fun r hr T hT i j ε hε => hAconv hf l hl k r hr T hT i j ε hε)
    (nuK hf k)
    (fun g => by
      have h : ∀ n, ∫ w, g (Xc f (dimN n) l 0 w) ∂(condLaw f (dimN n) k) =
          ∫ x, g x ∂(nuK hf k : Measure (EuclideanSpace ℝ (Fin 1))) := by
        intro n
        show _ = ∫ x, g x ∂(Measure.map toE1 (condInit f k))
        rw [← Xc_zero_law hf (dimN n) (dimN_ge n) l k,
          integral_map (Xc_measurable hf _ l 0).aemeasurable
            g.continuous.aestronglyMeasurable]
      simp only [h]
      exact tendsto_const_nhds)

end Roberts1997.RWM



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM.E

variable {f : ℝ → ℝ}

theorem cell_measurable (k : ℤ) : MeasurableSet (cell k) := measurableSet_Ico

theorem cell_disjoint : Pairwise (Function.onFun Disjoint cell) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  apply hij
  have h1 : ⌊x⌋ = i := Int.floor_eq_iff.2 ⟨hi.1, hi.2⟩
  have h2 : ⌊x⌋ = j := Int.floor_eq_iff.2 ⟨hj.1, hj.2⟩
  rw [← h1, ← h2]

theorem cell_iUnion : (⋃ k : ℤ, cell k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

theorem sum_restrict_cell_preimage {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ)
    (hg : Measurable g) :
    Measure.sum (fun k : ℤ => μ.restrict (g ⁻¹' cell k)) = μ := by
  rw [← Measure.restrict_iUnion (fun i j hij => (cell_disjoint hij).preimage g)
    (fun k => hg (cell_measurable k)), ← Set.preimage_iUnion, cell_iUnion, Set.preimage_univ,
    Measure.restrict_univ]

theorem first_measurable (n : ℕ) : Measurable (first : (Fin n → ℝ) → ℝ) := by
  unfold first
  by_cases h : 0 < n
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

theorem condLaw_mix (hf : IsRegularTarget f) (N : ℕ) :
    Measure.sum (fun k : ℤ => cellMass f k • condLaw f N k) = chainLaw f N := by
  have : ∀ k, cellMass f k • condLaw f N k =
      (chainLaw f N).restrict ((fun ω : Omega N => first ω.1) ⁻¹' cell k) := by
    intro k
    unfold condLaw
    rw [smul_smul, ENNReal.mul_inv_cancel (cellMass_pos hf k).ne' (cellMass_lt_top hf k).ne,
      one_smul]
    rfl
  simp_rw [this]
  exact sum_restrict_cell_preimage _ _ ((first_measurable N).comp measurable_fst)

theorem condInit_mix (hf : IsRegularTarget f) :
    Measure.sum (fun k : ℤ => cellMass f k • condInit f k) = fLaw f := by
  have : ∀ k, cellMass f k • condInit f k = (fLaw f).restrict (id ⁻¹' cell k) := by
    intro k
    unfold condInit
    rw [smul_smul, ENNReal.mul_inv_cancel (cellMass_pos hf k).ne' (cellMass_lt_top hf k).ne,
      one_smul]
    rfl
  simp_rw [this]
  exact sum_restrict_cell_preimage _ _ measurable_id

theorem fLaw_isProb (hf : IsRegularTarget f) : IsProbabilityMeasure (fLaw f) := by
  constructor
  unfold fLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable f := by
    by_contra h
    have := integral_undef h
    rw [hf.integral_eq_one] at this
    norm_num at this
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (hf.pos x).le),
    hf.integral_eq_one, ENNReal.ofReal_one]

theorem tsum_cellMass (hf : IsRegularTarget f) : ∑' k : ℤ, cellMass f k = 1 := by
  have h := sum_restrict_cell_preimage (fLaw f) id measurable_id
  have h2 := congrArg (fun μ : Measure ℝ => μ Set.univ) h
  rw [Measure.sum_apply _ MeasurableSet.univ] at h2
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.preimage_id] at h2
  haveI := fLaw_isProb hf
  rw [measure_univ] at h2
  exact h2

theorem Upath_measurable (hf : IsRegularTarget f) (n : ℕ) (l : ℝ) :
    Measurable (Upath f n l) := by
  apply measurable_pi_lambda
  intro t
  exact (first_measurable n).comp (chain_measurable f hf n l _)

end Roberts1997.RWM.E



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace Roberts1997.RWM.E

noncomputable def e1h : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun y := toE1 y
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv y := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ 0
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

noncomputable def e1m : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ := e1h.toMeasurableEquiv

theorem e1m_apply (x : EuclideanSpace ℝ (Fin 1)) : e1m x = x 0 := rfl

def subMEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    {p : α → Prop} {q : β → Prop} (h : ∀ a, p a ↔ q (e a)) : {a // p a} ≃ᵐ {b // q b} where
  toEquiv := e.toEquiv.subtypeEquiv h
  measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk

noncomputable def pathM : (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) ≃ᵐ (ℝ≥0 → ℝ) :=
  MeasurableEquiv.piCongrRight (fun _ => e1m)

theorem pathM_apply (x : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) : pathM x t = x t 0 := rfl

theorem cont_iff (x : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) :
    Continuous x ↔ Continuous (pathM x) :=
  (e1h.comp_continuous_iff (f := x)).symm

theorem cadlag_iff (x : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) :
    ((∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)) ↔
    ((∀ t, ContinuousWithinAt (pathM x) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (pathM x) (𝓝[<] t) (𝓝 a)) := by
  have hx : pathM x = e1h ∘ x := rfl
  rw [hx]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => e1h.continuous.continuousAt.comp_continuousWithinAt (h1 t), fun t ht => ?_⟩
    obtain ⟨v, hv⟩ := h2 t ht
    exact ⟨e1h v, (e1h.continuous.tendsto v).comp hv⟩
  · rintro ⟨h1, h2⟩
    have hx' : x = e1h.symm ∘ (e1h ∘ x) := by funext t; simp
    refine ⟨fun t => ?_, fun t ht => ?_⟩
    · rw [hx']; exact e1h.symm.continuous.continuousAt.comp_continuousWithinAt (h1 t)
    · obtain ⟨a, ha⟩ := h2 t ht
      refine ⟨e1h.symm a, ?_⟩
      rw [hx']; exact (e1h.symm.continuous.tendsto a).comp ha

abbrev CE := {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x}
abbrev DE := {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
  (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧ ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)}
abbrev CR := {x : ℝ≥0 → ℝ // Continuous x}
abbrev DR := {x : ℝ≥0 → ℝ //
  (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧ ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}

noncomputable def Psi : (CE × (ℕ → DE)) ≃ᵐ (CR × (ℕ → DR)) :=
  MeasurableEquiv.prodCongr (subMEquiv pathM cont_iff)
    (MeasurableEquiv.piCongrRight (fun _ => subMEquiv pathM cadlag_iff))

theorem Psi_fst (z : CE × (ℕ → DE)) (t : ℝ≥0) : (Psi z).1.val t = z.1.val t 0 := rfl

theorem Psi_snd (z : CE × (ℕ → DE)) (n : ℕ) (t : ℝ≥0) :
    ((Psi z).2 n).val t = (z.2 n).val t 0 := rfl

theorem pathInt_measurable (G : ℝ → ℝ) (hG : Continuous G) (s t : ℝ) :
    Measurable (fun x : CR => ∫ u in s..t, G (x.val u.toNNReal)) := by
  have hj : Measurable (Function.uncurry fun (u : ℝ) (x : CR) => G (x.val u.toNNReal)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      exact hG.comp (x.2.comp continuous_real_toNNReal)
    · intro u
      exact hG.measurable.comp ((measurable_pi_apply _).comp measurable_subtype_coe)
  have h1 := (hj.stronglyMeasurable).integral_prod_left (μ := volume.restrict (Set.Ioc s t))
  have h2 := (hj.stronglyMeasurable).integral_prod_left (μ := volume.restrict (Set.Ioc t s))
  unfold intervalIntegral
  exact h1.measurable.sub h2.measurable

end Roberts1997.RWM.E



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace Roberts1997.RWM.E

variable {f : ℝ → ℝ}

theorem deriv_logf (hf : IsRegularTarget f) :
    deriv (fun y => Real.log (f y)) = fun y => deriv f y / f y := by
  funext y
  exact deriv.log ((hf.contDiff.differentiable (by norm_num)) y) (hf.pos y).ne'

theorem iteratedDeriv_two (V : ℝ → ℝ) : iteratedDeriv 2 V = deriv (deriv V) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

theorem langevinGen_continuous (hf : IsRegularTarget f) (l : ℝ) {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) : Continuous (langevinGen f l V) := by
  unfold langevinGen
  rw [deriv_logf hf]
  have h2 : Continuous (iteratedDeriv 2 V) :=
    hV.continuous_iteratedDeriv 2 (by first | exact WithTop.coe_le_coe.2 le_top | simp | norm_cast)
  have h1 : Continuous (deriv V) := hV.continuous_deriv (by first | exact WithTop.coe_le_coe.2 le_top | simp | norm_cast)
  have hd : Continuous (deriv f) := hf.contDiff.continuous_deriv (by norm_num)
  have hfc : Continuous f := hf.contDiff.continuous
  have hq : Continuous (fun y => deriv f y / f y) :=
    hd.div hfc (fun y => (hf.pos y).ne')
  fun_prop

theorem langevinGen_bounded (hf : IsRegularTarget f) (l : ℝ) {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hVc : HasCompactSupport V) :
    ∃ C : ℝ, ∀ x, |langevinGen f l V x| ≤ C := by
  have hc : HasCompactSupport (langevinGen f l V) := by
    have hdd : HasCompactSupport (iteratedDeriv 2 V) := by
      rw [iteratedDeriv_two]; exact hVc.deriv.deriv
    have hd : HasCompactSupport (deriv V) := hVc.deriv
    have e : langevinGen f l V = (fun _ => speed f l) *
        ((fun _ => (1 / 2 : ℝ)) * iteratedDeriv 2 V +
          ((fun _ => (1 / 2 : ℝ)) * deriv (fun y => Real.log (f y))) * deriv V) := by
      funext x; simp [langevinGen, Pi.mul_apply, Pi.add_apply]
    rw [e]
    exact HasCompactSupport.mul_left (HasCompactSupport.add hdd.mul_left hd.mul_left)
  obtain ⟨C, hC⟩ := (langevinGen_continuous hf l hV).bounded_above_of_compact_support hc
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

theorem fderiv_coord (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (x v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) => φ (y 0)) x v = v 0 * deriv φ (x 0) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => φ (y 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (x 0))).comp
        (EuclideanSpace.proj (0 : Fin 1))) x := by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    exact (hφ (x 0)).hasDerivAt.hasFDerivAt.comp x hp
  rw [h.fderiv]
  simp

theorem dMO_eq (hf : IsRegularTarget f) (l : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (x : EuclideanSpace ℝ (Fin 1)) :
    EthierKurtz.diffusionMatrixOperator (aE f l) (bE f l) (fun y => V (y 0)) x =
      langevinGen f l V (x 0) := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by simp)
  have hV2 : Differentiable ℝ (deriv V) :=
    (hV.iterate_deriv 1).differentiable (by simp)
  unfold EthierKurtz.diffusionMatrixOperator langevinGen
  simp only [Fin.sum_univ_one]
  have e1 : (fun y : EuclideanSpace ℝ (Fin 1) =>
      fderiv ℝ (fun y => V (y 0)) y (EuclideanSpace.single 0 1)) = fun y => deriv V (y 0) := by
    funext y
    rw [fderiv_coord V hV1]
    simp
  rw [e1, fderiv_coord (deriv V) hV2, fderiv_coord V hV1, iteratedDeriv_two, deriv_logf hf]
  simp [aE, bE, toE1]
  ring

end Roberts1997.RWM.E



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace Roberts1997.RWM.E

theorem upath_transport (f : ℝ → ℝ) (l : ℝ) (n N : ℕ) (h : N = n) :
    Measure.map (Upath f N l) (chainLaw f N) = Measure.map (Upath f n l) (chainLaw f n) := by
  subst h; rfl

theorem main_proof (f : ℝ → ℝ) (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) :
    ∃ Q : Measure ({x : ℝ≥0 → ℝ // Continuous x} ×
        (ℕ → {x : ℝ≥0 → ℝ // (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)})),
      IsProbabilityMeasure Q ∧
      (∀ n, 2 ≤ n → Measurable (Upath f n l)) ∧
      (∀ n, 2 ≤ n →
        Measure.map (fun z => (z.2 n).val) Q = Measure.map (Upath f n l) (chainLaw f n)) ∧
      IsLangevinLaw f l Q (fun t z => z.1.val t) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → |(z.2 n).val t - z.1.val t| < ε) := by
  choose Qk hQk using fun k : ℤ => cond_coupling hf l hl k
  have hprob : ∀ k, IsProbabilityMeasure (Qk k) := fun k => (hQk k).1
  set Q : Measure (CR × (ℕ → DR)) :=
    Measure.sum (fun k : ℤ => cellMass f k • Measure.map Psi (Qk k)) with hQdef
  have hQp : IsProbabilityMeasure Q := by
    constructor
    rw [hQdef, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply Psi.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ,
      mul_one]
    exact tsum_cellMass hf
  have hc : ∀ τ : ℝ≥0, Measurable (fun w : CR × (ℕ → DR) => w.1.val τ) := fun τ =>
    (measurable_pi_apply τ).comp (measurable_subtype_coe.comp measurable_fst)
  have hcE : ∀ τ : ℝ≥0, Measurable (fun w : CE × (ℕ → DE) => w.1.val τ) := fun τ =>
    (measurable_pi_apply τ).comp (measurable_subtype_coe.comp measurable_fst)
  refine ⟨Q, hQp, fun n _ => Upath_measurable hf n l, ?_, ?_, ?_⟩
  · 
    intro n hn
    have hmeas : Measurable (fun z : CR × (ℕ → DR) => (z.2 n).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd)
    have hmeasE : Measurable (fun z : CE × (ℕ → DE) => (z.2 n).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd)
    have hk : ∀ k, Measure.map (fun z : CR × (ℕ → DR) => (z.2 n).val) (Measure.map Psi (Qk k)) =
        Measure.map (Upath f (dimN n) l) (condLaw f (dimN n) k) := by
      intro k
      rw [Measure.map_map hmeas Psi.measurable]
      have : (fun z : CR × (ℕ → DR) => (z.2 n).val) ∘ Psi =
          pathM ∘ (fun z : CE × (ℕ → DE) => (z.2 n).val) := rfl
      rw [this, ← Measure.map_map pathM.measurable hmeasE, (hQk k).2.1 n,
        Measure.map_map pathM.measurable
          (measurable_pi_lambda _ (fun t => Xc_measurable hf _ l t))]
      rfl
    rw [hQdef, Measure.map_sum hmeas.aemeasurable]
    simp_rw [Measure.map_smul, hk]
    rw [← upath_transport f l n (dimN n) (max_eq_left hn), ← condLaw_mix hf (dimN n),
      Measure.map_sum (Upath_measurable hf _ l).aemeasurable]
    simp_rw [Measure.map_smul]
  · 
    refine ⟨hc, fun w => w.1.2, ?_, ?_⟩
    · have hk : ∀ k, Measure.map (fun z : CR × (ℕ → DR) => z.1.val 0)
          (Measure.map Psi (Qk k)) = condInit f k := by
        intro k
        rw [Measure.map_map (hc 0) Psi.measurable]
        have : (fun z : CR × (ℕ → DR) => z.1.val 0) ∘ Psi =
            e1m ∘ (fun z : CE × (ℕ → DE) => z.1.val 0) := rfl
        rw [this, ← Measure.map_map e1m.measurable (hcE 0), (hQk k).2.2.1.2.2.1]
        show Measure.map e1m (Measure.map e1m.symm (condInit f k)) = condInit f k
        exact MeasurableEquiv.map_map_symm _
      rw [hQdef, Measure.map_sum (hc 0).aemeasurable]
      simp_rw [Measure.map_smul, hk]
      exact condInit_mix hf
    · intro V hV hVc s t hst m r hr h hh
      choose C hC using fun i => (hh i).2
      obtain ⟨CG, hCG⟩ := langevinGen_bounded hf l hV hVc
      obtain ⟨CV, hCV⟩ := hV.continuous.bounded_above_of_compact_support hVc
      have hCV0 : 0 ≤ CV := (norm_nonneg _).trans (hCV 0)
      have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG 0)
      have hC0 : 0 ≤ ∏ i, C i := Finset.prod_nonneg (fun i _ => (abs_nonneg _).trans (hC i 0))
      set F : CR × (ℕ → DR) → ℝ := fun w => (V (w.1.val t) - V (w.1.val s) -
          ∫ u in (s : ℝ)..(t : ℝ), langevinGen f l V (w.1.val u.toNNReal)) *
          ∏ i, h i (w.1.val (r i)) with hF
      have hFm : Measurable F := by
        have hpi : Measurable (fun w : CR × (ℕ → DR) =>
            ∫ u in (s : ℝ)..(t : ℝ), langevinGen f l V (w.1.val u.toNNReal)) :=
          (pathInt_measurable _ (langevinGen_continuous hf l hV) s t).comp measurable_fst
        refine (((hV.continuous.measurable.comp (hc t)).sub
          (hV.continuous.measurable.comp (hc s))).sub hpi).mul ?_
        exact Finset.measurable_prod _ (fun i _ => (hh i).1.comp (hc (r i)))
      have hFb : ∀ w, ‖F w‖ ≤ (CV + CV + CG * |(t : ℝ) - s|) * ∏ i, C i := by
        intro w
        rw [Real.norm_eq_abs, hF]
        dsimp only
        rw [abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
        · have h1 : |V (w.1.val t)| ≤ CV := by simpa [Real.norm_eq_abs] using hCV _
          have h2 : |V (w.1.val s)| ≤ CV := by simpa [Real.norm_eq_abs] using hCV _
          have h3 : |∫ u in (s : ℝ)..(t : ℝ), langevinGen f l V (w.1.val u.toNNReal)|
              ≤ CG * |(t : ℝ) - s| := by
            have := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (s : ℝ)) (b := (t : ℝ)) (C := CG)
              (f := fun u => langevinGen f l V (w.1.val u.toNNReal))
              (fun u _ => by rw [Real.norm_eq_abs]; exact hCG _)
            simpa [Real.norm_eq_abs] using this
          calc _ ≤ |V (w.1.val t) - V (w.1.val s)| + |∫ u in (s : ℝ)..(t : ℝ),
                langevinGen f l V (w.1.val u.toNNReal)| := abs_sub _ _
            _ ≤ |V (w.1.val t)| + |V (w.1.val s)| + |∫ u in (s : ℝ)..(t : ℝ),
                langevinGen f l V (w.1.val u.toNNReal)| := by
                  gcongr; exact abs_sub _ _
            _ ≤ _ := by linarith
        · rw [Finset.abs_prod]
          exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hC i _)
      have hFi : Integrable F Q := Integrable.of_bound hFm.aestronglyMeasurable _ (ae_of_all _ hFb)
      show ∫ w, F w ∂Q = 0
      rw [hQdef] at hFi ⊢
      rw [integral_sum_measure hFi]
      have hk : ∀ k, ∫ w, F w ∂(cellMass f k • Measure.map Psi (Qk k)) = 0 := by
        intro k
        rw [integral_smul_measure, integral_map_equiv]
        have hp : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
          (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
        have hE := (hQk k).2.2.1.2.2.2 (fun y => V (y 0)) (hV.comp hp) (hVc.comp_homeomorph e1h)
          s t hst m r hr (fun i y => h i (y 0))
          (fun i => ⟨(hh i).1.comp e1m.measurable, C i, fun y => hC i _⟩)
        simp only [dMO_eq hf l hV] at hE
        have hE' : ∫ z, F (Psi z) ∂(Qk k) = 0 := hE
        rw [hE', smul_zero]
      simp_rw [hk, tsum_zero]
  · 
    rw [hQdef, Measure.ae_sum_eq, Filter.eventually_iSup]
    intro k
    refine Measure.ae_smul_measure_le _ ?_
    rw [← MeasurableEquiv.map_ae]
    refine Filter.eventually_map.2 ?_
    filter_upwards [(hQk k).2.2.2] with z hz
    intro T ε hε
    filter_upwards [hz T ε hε] with n hn t ht
    rw [Psi_fst, Psi_snd]
    calc |(z.2 n).val t 0 - z.1.val t 0| = ‖((z.2 n).val t - z.1.val t) 0‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ ‖(z.2 n).val t - z.1.val t‖ := PiLp.norm_apply_le _ 0
      _ < ε := hn t ht

end Roberts1997.RWM.E
open MeasureTheory ProbabilityTheory Filter in
open scoped NNReal Topology in
theorem solution (f : ℝ → ℝ) (hf : Roberts1997.RWM.IsRegularTarget f) (l : ℝ) (hl : 0 < l) :
    ∃ Q : Measure ({x : ℝ≥0 → ℝ // Continuous x} ×
        (ℕ → {x : ℝ≥0 → ℝ // (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)})),
      IsProbabilityMeasure Q ∧
      (∀ n, 2 ≤ n → Measurable (Roberts1997.RWM.Upath f n l)) ∧
      (∀ n, 2 ≤ n →
        Measure.map (fun z => (z.2 n).val) Q =
          Measure.map (Roberts1997.RWM.Upath f n l) (Roberts1997.RWM.chainLaw f n)) ∧
      Roberts1997.RWM.IsLangevinLaw f l Q (fun t z => z.1.val t) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → |(z.2 n).val t - z.1.val t| < ε) :=
  Roberts1997.RWM.E.main_proof f hf l hl
