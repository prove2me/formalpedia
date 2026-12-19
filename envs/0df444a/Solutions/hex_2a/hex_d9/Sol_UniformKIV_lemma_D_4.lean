-- Prove2me | solution 1 for UniformKIV.lemma_D_4
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:38.747523+00:00
-- url     : https://prove2.me/submissions/a7c498c2-cfbf-47ee-a725-3850e98cd8f4

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace Matrix
open MeasureTheory UniformKIV ContinuousLinearMap

universe u v w z a₁ a₂

noncomputable local instance : InnerProductSpace ℝ (ULift.{w} ℝ) where
  inner x y := x.down * y.down
  norm_sq_eq_re_inner x := by
    change ‖x.down‖ ^ 2 = x.down * x.down
    rw [Real.norm_eq_abs, sq_abs, sq]
  conj_inner_symm x y := mul_comm _ _
  add_left x y z := add_mul x.down y.down z.down
  smul_left x y r := mul_assoc r x.down y.down

private noncomputable def coeff (A : ULift.{w} ℝ →L[ℝ] ULift.{z} ℝ) : ℝ := (A ⟨1⟩).down

private lemma down_apply (A : ULift.{w} ℝ →L[ℝ] ULift.{z} ℝ) (x : ULift.{w} ℝ) :
    (A x).down = coeff A * x.down := by
  have e : x.down • (ULift.up (1 : ℝ) : ULift.{w} ℝ) = x := by
    apply ULift.down_injective
    exact mul_one _
  have he := congrArg ULift.down (map_smul A x.down (ULift.up (1 : ℝ)))
  rw [e] at he
  exact he.trans (mul_comm _ _)

private lemma coeff_comp (A : ULift.{v} ℝ →L[ℝ] ULift.{w} ℝ)
    (B : ULift.{z} ℝ →L[ℝ] ULift.{v} ℝ) : coeff (A ∘L B) = coeff A * coeff B :=
  down_apply A (B ⟨1⟩)

private lemma coeff_add (A B : ULift.{w} ℝ →L[ℝ] ULift.{z} ℝ) :
    coeff (A + B) = coeff A + coeff B := rfl

private lemma coeff_sub (A B : ULift.{w} ℝ →L[ℝ] ULift.{z} ℝ) :
    coeff (A - B) = coeff A - coeff B := rfl

private lemma coeff_smul (r : ℝ) (A : ULift.{w} ℝ →L[ℝ] ULift.{z} ℝ) :
    coeff (r • A) = r * coeff A := rfl

private lemma coeff_one : coeff (1 : ULift.{w} ℝ →L[ℝ] ULift.{w} ℝ) = 1 := rfl

private lemma coeff_outer (x : ULift.{w} ℝ) (y : ULift.{z} ℝ) :
    coeff (outer x y) = y.down * x.down := by
  change y.down * 1 * x.down = _
  rw [mul_one]

private lemma coeff_adjoint (A : ULift.{w} ℝ →L[ℝ] ULift.{z} ℝ) :
    coeff (adjoint A) = coeff A := by
  have e := adjoint_inner_left A ⟨1⟩ ⟨1⟩
  change coeff (adjoint A) * 1 = 1 * coeff A at e
  simpa using e

private lemma coeff_inv (A : ULift.{w} ℝ →L[ℝ] ULift.{w} ℝ) (h : coeff A ≠ 0) :
    coeff (Ring.inverse A) = (coeff A)⁻¹ := by
  have hu : IsUnit A := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · intro x y e
      apply ULift.down_injective
      exact mul_left_cancel₀ h (by rw [← down_apply, ← down_apply, e])
    · intro x
      refine ⟨⟨x.down / coeff A⟩, ULift.down_injective ?_⟩
      rw [down_apply]
      exact mul_div_cancel₀ _ h
  have e : A (Ring.inverse A ⟨1⟩) = ⟨1⟩ := by
    change (A * Ring.inverse A) ⟨1⟩ = _
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel₀ h]
  exact (down_apply A (Ring.inverse A ⟨1⟩)).symm.trans (congrArg ULift.down e)

private lemma coeff_ident {A : ULift.{w} ℝ →L[ℝ] ULift.{w} ℝ} (h : coeff A = 1)
    (a : ℝ) (x : ULift.{w} ℝ) : rpowApply A a x = x := by
  have hid (y : ULift.{w} ℝ) : A y = y := ULift.down_injective (by rw [down_apply, h, one_mul])
  have hp {s : Set (ULift.{w} ℝ)} (b : HilbertBasis s ℝ (ULift.{w} ℝ)) (i : s) :
      ⟪b i, A (b i)⟫_ℝ = 1 := by
    rw [hid, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have basis : ∃ (s : Set (ULift.{w} ℝ)) (b : HilbertBasis s ℝ (ULift.{w} ℝ)),
      ∀ i : s, A (b i) = ⟪b i, A (b i)⟫_ℝ • b i := by
    obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ (ULift.{w} ℝ)
    exact ⟨s, b, fun i => by rw [hp, one_smul, hid]⟩
  unfold rpowApply
  rw [dif_pos basis]
  simpa only [hp, Real.one_rpow, one_mul, HilbertBasis.repr_apply_apply] using
    (basis.choose_spec.choose.hasSum_repr x).tsum_eq

private lemma scalar_trace {A : ULift.{w} ℝ →L[ℝ] ULift.{w} ℝ} (h : 0 ≤ coeff A) :
    posTrace A = coeff A := by
  let E := ULift.{w} ℝ
  let e : E ≃ₗ[ℝ] ℝ := (LinearIsometryEquiv.ulift ℝ ℝ).toLinearEquiv
  let _ := e.symm.finiteDimensional
  have hdim : Module.finrank ℝ E = 1 := e.finrank_eq.trans (Module.finrank_self _)
  have hx (x : ULift.{w} ℝ) (hn : ‖x‖ = 1) : ⟪x, A x⟫_ℝ = coeff A := by
    have hu := real_inner_self_eq_norm_sq x
    rw [hn, one_pow] at hu
    change x.down * x.down = 1 at hu
    change x.down * (A x).down = _
    rw [down_apply, mul_left_comm, hu, mul_one]
  have low (s : ℕ) : BddBelow (Set.range (fun V : {V : Submodule ℝ E //
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ s} =>
        ⨆ x : {x : E // x ∈ V.1ᗮ ∧ ‖x‖ = 1}, ⟪x.val, A x.val⟫_ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨V, rfl⟩
    exact Real.iSup_nonneg fun x => (hx _ x.2.2).symm ▸ h
  unfold posTrace localWidthSq
  rw [tsum_eq_single 1]
  · rw [if_pos (by decide : 0 < 1)]
    apply le_antisymm
    · apply ciInf_le_of_le (low 1) ⟨⊥, inferInstance, by simp⟩
      exact Real.iSup_le (fun x => (hx _ x.2.2).le) h
    · letI : Nonempty {V : Submodule ℝ E // FiniteDimensional ℝ V ∧
          Module.finrank ℝ V + 1 ≤ 1} := ⟨⟨⊥, inferInstance, by simp⟩⟩
      apply le_ciInf
      intro V
      have hdimV := V.2.2
      have hbot : V.val = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have he : (ULift.up (1 : ℝ) : E) ∈ V.valᗮ := by rw [hbot]; simp
      have h1 : ‖(ULift.up (1 : ℝ) : E)‖ = 1 := norm_one (α := ℝ)
      refine le_ciSup_of_le ?_ ⟨_, he, h1⟩ (hx _ h1).ge
      exact ⟨coeff A, by rintro _ ⟨x, rfl⟩; exact (hx _ x.2.2).le⟩
  · intro s hs
    split_ifs with hs'
    · apply le_antisymm
      · apply ciInf_le_of_le (low s) ⟨⊤, inferInstance, by simpa [hdim] using (show 2 ≤ s by omega)⟩
        apply Real.iSup_le _ le_rfl
        intro x
        have hz : ⟪x.val, x.val⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp x.2.1 _ Submodule.mem_top
        rw [real_inner_self_eq_norm_sq, x.2.2, one_pow] at hz
        exact (one_ne_zero hz).elim
      · exact Real.iInf_nonneg fun V => Real.iSup_nonneg fun x => h.trans_eq (hx _ x.2.2).symm
    · rfl

private noncomputable def model (t : ℝ) :
    KIVModel (ULift.{u} Bool) (ULift.{v} Unit) (ULift.{w} ℝ) (ULift.{z} ℝ) where
  ψ := fun _ => ⟨1⟩
  ϕ := fun b => if b.down then ⟨1⟩ else ⟨-1⟩
  P := ENNReal.ofReal ((1 + t) / 2) • Measure.dirac (⟨true⟩, ⟨()⟩, 1) +
    ENNReal.ofReal ((1 - t) / 2) • Measure.dirac (⟨false⟩, ⟨()⟩, 1)
  h0 := ⟨1⟩

section Counterexample

variable {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)


include ht ht' in
private lemma average (f : (ULift.{u} Bool × ULift.{v} Unit × ℝ) →
    (ULift.{a₁} ℝ →L[ℝ] ULift.{a₂} ℝ)) :
    coeff (∫ o, f o ∂(model.{u,v,w,z} t).P) = (1 + t) / 2 * coeff (f (⟨true⟩, ⟨()⟩, 1)) +
      (1 - t) / 2 * coeff (f (⟨false⟩, ⟨()⟩, 1)) := by
  dsimp only [model]
  rw [integral_add_measure ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    coeff_add, coeff_smul, coeff_smul, ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 + t) / 2),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (1 - t) / 2)]

include ht ht' in
private lemma good_model : Standing (model.{u,v,w,z} t) 1 1 (1/10) := by
  have hr : resid (model.{u,v,w,z} t) =ᵐ[(model.{u,v,w,z} t).P] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    simp only [model, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
      Set.mem_setOf_eq, Pi.zero_apply]
    have he (b : ULift.{u} Bool) : resid (model.{u,v,w,z} t) (b, ⟨()⟩, 1) = 0 := by
      change (1 : ℝ) - 1 * 1 = 0
      norm_num
    simp [model] at he
    simp [Set.indicator, he]
  refine ⟨?_, measurable_const, Measurable.of_discrete, by norm_num, by norm_num,
    by norm_num, fun _ => ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    simp only [model, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith : 0 ≤ (1 + t) / 2) (by linarith : 0 ≤ (1 - t) / 2),
      show (1 + t) / 2 + (1 - t) / 2 = 1 by ring, ENNReal.ofReal_one]
  · exact (norm_one (α := ℝ)).le
  · cases i with
    | up b => cases b <;> norm_num [model, ULift.norm_up, Real.norm_eq_abs]
  · suffices h : Submodule.span ℝ (Set.range (model.{u,v,w,z} t).ψ) = ⊤ by rw [h]; exact dense_univ
    apply Submodule.eq_top_iff'.mpr
    intro x
    have e : x = x.down • (model.{u,v,w,z} t).ψ ⟨()⟩ := ULift.down_injective (mul_one _).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · suffices h : Submodule.span ℝ (Set.range (model.{u,v,w,z} t).ϕ) = ⊤ by rw [h]; exact dense_univ
    apply Submodule.eq_top_iff'.mpr
    intro x
    have e : x = x.down • (model.{u,v,w,z} t).ϕ ⟨true⟩ := ULift.down_injective (mul_one _).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · filter_upwards [hr] with o ho
    norm_num [ho]
  · simpa only [condExp_zero] using condExp_congr_ae (m := zSigma) hr

include ht ht' in
private lemma coeff_S : coeff (S (model.{u,v,w,z} t)) = t := by
  rw [S, average ht ht']
  simp only [coeff_outer]
  change (1 + t) / 2 * (1 * 1) + (1 - t) / 2 * (1 * -1) = t
  ring

include ht ht' in
private lemma coeff_Sz : coeff (Sz (model.{u,v,w,z} t)) = 1 := by
  rw [Sz, average ht ht']
  simp only [coeff_outer]
  change (1 + t) / 2 * (1 * 1) + (1 - t) / 2 * (-1 * -1) = 1
  ring

include ht ht' in
private lemma source : SourceCond (model.{u,v,w,z} t) 1 ⟨1⟩ := by
  let _ := (good_model.{u,v,w,z} ht ht').1
  have hz : zSigma ≤ (inferInstance : MeasurableSpace
      (ULift.{u} Bool × ULift.{v} Unit × ℝ)) := measurable_fst.comap_le
  have hc : cme (model.{u,v,w,z} t) = fun _ => ULift.up (1 : ℝ) := condExp_const hz _
  have he : coeff (T (model.{u,v,w,z} t)) = 1 := by
    rw [T, hc, integral_const, probReal_univ, one_smul, coeff_outer]
    exact mul_one _
  exact ⟨by norm_num, le_rfl, (coeff_ident he _ _).symm⟩

include ht ht' in
private lemma link : LinkCond (model.{u,v,w,z} t) 1 1 := by
  refine ⟨by norm_num, le_rfl, zero_le_one, fun x y => ?_⟩
  rw [coeff_ident (coeff_Sz ht ht')]
  change |(S (model.{u,v,w,z} t) x).down * y.down| ≤ 1 * ‖x.down‖ * ‖y.down‖
  rw [down_apply, coeff_S ht ht', abs_mul, abs_mul, abs_of_pos ht, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : t ≤ 1)
    (abs_nonneg _)) (abs_nonneg _)

include ht ht' in
private lemma coeff_Rz : coeff (Rz (model.{u,v,w,z} t) (t^3)) = (1 + t^3)⁻¹ := by
  rw [Rz, coeff_inv, coeff_add, coeff_Sz ht ht', coeff_smul, coeff_one, mul_one]
  rw [coeff_add, coeff_Sz ht ht', coeff_smul, coeff_one]
  positivity

include ht ht' in
private lemma coeff_Tmu : coeff (Tmu (model.{u,v,w,z} t) (t^3)) = t^2 / (1 + t^3) := by
  rw [Tmu, Sstar, coeff_comp, coeff_comp, coeff_adjoint, coeff_S ht ht', coeff_Rz ht ht']
  ring

include ht ht' in
private lemma coeff_Tinv : coeff (TmlInv (model.{u,v,w,z} t) (t^3) (t^2)) = (1 + t^3) / (t^2 * (2 + t^3)) := by
  rw [TmlInv, Tml, coeff_inv, coeff_add, coeff_Tmu ht ht', coeff_smul, coeff_one]
  · field_simp
    <;> ring
  · rw [coeff_add, coeff_Tmu ht ht', coeff_smul, coeff_one]
    positivity

include ht ht' in
private lemma coeff_hml : (hml (model.{u,v,w,z} t) (t^3) (t^2)).down = 1 / (2 + t^3) := by
  rw [hml, down_apply, down_apply, coeff_Tinv ht ht', coeff_Tmu ht ht']
  have e : (model.{u,v,w,z} t).h0.down = 1 := rfl
  rw [e]
  field_simp

include ht ht' in
private lemma effective : mtilde (model.{u,v,w,z} t) (t^3) (t^2) = 1 / (t^2 * (2 + t^3)^2) := by
  let A := TmlInv (model.{u,v,w,z} t) (t^3) (t^2) ∘L Sstar (model.{u,v,w,z} t) ∘L Rz (model.{u,v,w,z} t) (t^3) ∘L Sz (model.{u,v,w,z} t) ∘L Rz (model.{u,v,w,z} t) (t^3) ∘L
    S (model.{u,v,w,z} t) ∘L TmlInv (model.{u,v,w,z} t) (t^3) (t^2)
  have e : coeff A = 1 / (t^2 * (2 + t^3)^2) := by
    simp only [A, Sstar, coeff_comp, coeff_adjoint, coeff_Tinv ht ht', coeff_S ht ht',
      coeff_Rz ht ht', coeff_Sz ht ht']
    field_simp
  exact (scalar_trace (A := A) (by rw [e]; positivity)).trans e

include ht ht' in
private lemma u_value (b : ULift.{u} Bool) :
    (U (model.{u,v,w,z} t) (t^3) (t^2) (b, ⟨()⟩, 1)).down =
      2 * (1 + t^3) / (t * (2 + t^3)^2) * (((model.{u,v,w,z} t).ϕ b).down - t) := by
  let o : ULift.{u} Bool × ULift.{v} Unit × ℝ := (b, ⟨()⟩, 1)
  have hs : coeff (Si (model.{u,v,w,z} t) o) = ((model.{u,v,w,z} t).ϕ b).down := by
    rw [Si, coeff_outer]
    exact one_mul _
  have hz : coeff (Szi (model.{u,v,w,z} t) o) = 1 := by
    rw [Szi, coeff_outer]
    cases b with
    | up b => cases b <;> norm_num [model, o]
  have he : resid (model.{u,v,w,z} t) o = 0 := by
    change (1 : ℝ) - 1 * 1 = 0
    norm_num
  have sub (x y : ULift.{w} ℝ) : (x - y).down = x.down - y.down := rfl
  change (U (model.{u,v,w,z} t) (t^3) (t^2) o).down = _
  rw [U, he, zero_smul, map_zero, map_zero, map_zero, add_zero]
  simp only [down_apply, coeff_add, coeff_comp, coeff_adjoint, Mi, Ni, Sstar, coeff_sub,
    coeff_Tinv ht ht', coeff_Rz ht ht', coeff_S ht ht', coeff_Sz ht ht', hs, hz, sub,
    show (model.{u,v,w,z} t).h0.down = 1 from rfl, coeff_hml ht ht']
  field_simp
  ring

include ht ht' in
private lemma variance : posTrace (SigmaU (model.{u,v,w,z} t) (t^3) (t^2)) =
    mtilde (model.{u,v,w,z} t) (t^3) (t^2) * (4 * (1 + t^3)^2 * (1 - t^2) / (2 + t^3)^2) := by
  have e : coeff (SigmaU (model.{u,v,w,z} t) (t^3) (t^2)) =
      mtilde (model.{u,v,w,z} t) (t^3) (t^2) * (4 * (1 + t^3)^2 * (1 - t^2) / (2 + t^3)^2) := by
    rw [SigmaU, average ht ht', coeff_outer, coeff_outer, u_value ht ht', u_value ht ht',
      effective ht ht']
    rw [show ((model.{u,v,w,z} t).ϕ ⟨true⟩).down = 1 from rfl, show ((model.{u,v,w,z} t).ϕ ⟨false⟩).down = -1 from rfl]
    field_simp
    ring
  refine (scalar_trace ?_).trans e
  rw [e, effective ht ht']
  have hsq : 0 ≤ 1 - t^2 := by nlinarith
  positivity

include ht ht' in
private lemma strong : StrongInstrument (model.{u,v,w,z} t) (t^3) (t^2) (1/9) 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [effective ht ht', Real.rpow_neg_one]
  have h3 : t^3 ≤ 1 := pow_le_one₀ ht.le (by linarith)
  have hs : (2 + t^3)^2 ≤ 9 := by nlinarith [show 0 < t^3 by positivity]
  field_simp
  linarith

include ht ht' in
private lemma impossible : ¬ (localWidth (SigmaU (model.{u,v,w,z} t) (t^3) (t^2)) 0 ≤
    1 / 10 * Real.sqrt ((4 + t * 1 ^ 2 / ((1/9) * 1 ^ 2)) * mtilde (model.{u,v,w,z} t) (t^3) (t^2))) := by
  have hmt : 0 < mtilde (model.{u,v,w,z} t) (t^3) (t^2) := by rw [effective ht ht']; positivity
  have h3 : 0 < t ^ 3 := by positivity
  have hs : 3/4 ≤ 1 - t^2 := by nlinarith
  have hlo : 3/4 ≤ 4 * (1 + t^3)^2 * (1 - t^2) / (2 + t^3)^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4 * (1 + t^3)^2 * (3/4) := by nlinarith [sq_nonneg (t^3)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  intro hh
  change Real.sqrt (posTrace (SigmaU (model.{u,v,w,z} t) (t^3) (t^2))) ≤ _ at hh
  rw [variance ht ht'] at hh
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (mul_nonneg hmt.le (by linarith)), mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hhi : (1/10 : ℝ)^2 * (4 + t * 1 ^ 2 / ((1/9) * 1 ^ 2)) <
      4 * (1 + t^3)^2 * (1 - t^2) / (2 + t^3)^2 := by
    apply lt_of_lt_of_le _ hlo
    norm_num
    linarith only [ht']
  rw [← mul_assoc, mul_comm (mtilde _ _ _)] at hsq
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hhi hmt)) hsq

end Counterexample

private theorem uniformCounterexample : ¬ (∀ (κx κz σbar α β r W δbar : ℝ), 0 ≤ δbar → δbar < 1 →
    ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ),
    ∀ {𝒵 : Type u} {𝒳 : Type v} {Hx : Type w} {Hz : Type z}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (μ lam c1 c2 cm ρx : ℝ), AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        μ ≤ lam → r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        1 ≤ ρx → ρx ≤ 2 → StrongInstrument M μ lam cm ρx →
        localWidth (SigmaU M μ lam) 0 ≤
            σbar * Real.sqrt ((4 + c2 * κx ^ 2 / (cm * κz ^ 2)) * mtilde M μ lam) ∧
          ∀ m : ℕ, 1 ≤ m →
            localWidth (SigmaU M μ lam) m ≤ (2 * σbar / lam) * localWidth (Sx M) m) := by
  intro claim
  obtain ⟨a, ha, b, hb, h⟩ := claim 1 1 (1/10) 1 1 1 1 (1/2) (by norm_num) (by norm_num)
  let t := min a (min b (1/2))
  have ht : 0 < t := lt_min ha (lt_min hb (by norm_num))
  have ht' : t ≤ 1/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hle : t^3 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : t ≤ 1) (sq_nonneg t)]
  have hlt : t^2 < 1 := by nlinarith
  have hd : AssumptionD1 1 (t^3) (t^2) t t := by
    refine ⟨by positivity, hle.trans_lt hlt, by positivity, hlt, ht, ht, ?_, ?_⟩
    · rw [min_eq_right (by norm_num : (2:ℝ)*1+1 ≥ 2), Real.rpow_two]
      exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  have hbias : 1 * (t^3) ^ (1 : ℝ) ≤ 1 / 2 * (t^2) ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht.le]
    nlinarith
  exact impossible.{u,v,w,z} ht ht' (h (model t) (good_model ht ht') ⟨1⟩ (source ht ht')
    (norm_one (α := ℝ)).le (link ht ht') _ _ _ _ _ _ hd (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) hle hbias le_rfl (by norm_num) (strong ht ht')).1

theorem solution : ¬ (∀ (κx κz σbar α β r W δbar : ℝ), 0 ≤ δbar → δbar < 1 →
    ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ),
    ∀ {𝒵 𝒳 Hx Hz : Type}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (μ lam c1 c2 cm ρx : ℝ), AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        μ ≤ lam → r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        1 ≤ ρx → ρx ≤ 2 → StrongInstrument M μ lam cm ρx →
        localWidth (SigmaU M μ lam) 0 ≤
            σbar * Real.sqrt ((4 + c2 * κx ^ 2 / (cm * κz ^ 2)) * mtilde M μ lam) ∧
          ∀ m : ℕ, 1 ≤ m →
            localWidth (SigmaU M μ lam) m ≤ (2 * σbar / lam) * localWidth (Sx M) m) :=
  uniformCounterexample.{0,0,0,0}
