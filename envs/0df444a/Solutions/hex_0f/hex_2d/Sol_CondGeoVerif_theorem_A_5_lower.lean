-- Prove2me | solution 1 for CondGeoVerif.theorem_A_5_lower
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T09:05:36.165804+00:00
-- url     : https://prove2.me/submissions/28ca85d3-8fa1-4fc6-a476-1e4ec7718692

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Definitions.hex_63.hex_95.Def_CondGeoVerif_risk
import Definitions.hex_b5.hex_74.Def_CondGeoVerif_Jprog
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Definitions.hex_1c.hex_a2.Def_CondGeoVerif_hiddenErr
import Definitions.hex_02.hex_26.Def_CondGeoVerif_IsRotInvStiefelLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Definitions.hex_99.hex_08.Def_CondGeoVerif_IVerifier
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Polynomial.Degree.Support
import Definitions.hex_b2.hex_e5.Def_CondGeoVerif_GaussTotallyBounded
-- CGAllocationCore
section CGSource0

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory

namespace CondGeoVerif
open scoped Matrix MatrixOrder

theorem cg_ind_bounds (v : Bool) : 0 ≤ ind v ∧ ind v ≤ 1 := by cases v <;> simp [ind]
theorem cg_ind_measurable : Measurable ind := Measurable.of_discrete

theorem cg_coordinate_mean (r : ℕ) (i : Fin r) :
    ∫ z : Vec r, z i ∂(gauss r) = 0 := by
  let L : Vec r →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin r => ℝ) i
  exact integral_strongDual_stdGaussian L

theorem cg_const_alloc {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (fun _ => η) ∈ errorAllocs j η r := by
  refine ⟨measurable_const,fun _ => ⟨hη0,hη1⟩,by simp,?_⟩
  intro _ i
  rw [integral_mul_const,cg_coordinate_mean,zero_mul]

theorem cg_alloc_subset {r : ℕ} {η : ℝ} : errorAllocs 1 η r ⊆ errorAllocs 0 η r := by
  intro e he
  exact ⟨he.1,he.2.1,he.2.2.1,fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)⟩

theorem cg_bounded_alloc_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) : Integrable e (gauss r) := by
  apply Integrable.of_bound he.aestronglyMeasurable 1
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]
  exact (hb z).2

theorem cg_bounded_obj_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    Integrable (fun z => e z * ind (D z)) (gauss r) := by
  apply cg_bounded_alloc_integrable (he.mul (cg_ind_measurable.comp hD))
  intro z
  have H := cg_ind_bounds (D z)
  exact ⟨mul_nonneg (hb z).1 H.1, (mul_le_of_le_one_right (hb z).1 H.2).trans (hb z).2⟩

noncomputable def cgObj {r : ℕ} (D : Vec r → Bool) (e : Vec r → ℝ) : ℝ :=
  ∫ z, e z * ind (D z) ∂(gauss r)

theorem cg_obj_range {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    0 ≤ cgObj D e ∧ cgObj D e ≤ 1 := by
  constructor
  · exact integral_nonneg (fun z => mul_nonneg (hb z).1 (cg_ind_bounds _).1)
  · have H := integral_mono (cg_bounded_obj_integrable he hb hD)
      (integrable_const (1 : ℝ) (μ:=gauss r)) (fun z =>
        (mul_le_of_le_one_right (hb z).1 (cg_ind_bounds _).2).trans (hb z).2)
    simpa [cgObj] using H

theorem cg_Mprog_bdd {r : ℕ} (j : Fin 2) (η : ℝ) {D : Vec r → Bool} (hD : Measurable D) :
    BddAbove (cgObj D '' errorAllocs j η r) := by
  refine ⟨1,?_⟩
  rintro _ ⟨e,he,rfl⟩
  exact (cg_obj_range he.1 he.2.1 hD).2

theorem cg_Mprog_bounds {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {D : Vec r → Bool} (hD : Measurable D) : 0 ≤ Mprog j η D ∧ Mprog j η D ≤ 1 := by
  let e : Vec r → ℝ := fun _ => η
  have he : e ∈ errorAllocs j η r := cg_const_alloc j hη0 hη1
  change 0 ≤ sSup (cgObj D '' errorAllocs j η r) ∧ _
  refine ⟨(cg_obj_range he.1 he.2.1 hD).1.trans
    (le_csSup (cg_Mprog_bdd j η hD) ⟨e,he,rfl⟩),?_⟩
  exact csSup_le ⟨_,⟨e,he,rfl⟩⟩ (fun _ ⟨a,ha,hr⟩ => hr ▸ (cg_obj_range ha.1 ha.2.1 hD).2)

theorem cg_Mprog_order {r : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {D : Vec r → Bool}
    (hD : Measurable D) : Mprog 1 η D ≤ Mprog 0 η D := by
  change sSup (cgObj D '' errorAllocs 1 η r) ≤ sSup (cgObj D '' errorAllocs 0 η r)
  apply csSup_le (Set.Nonempty.image _ ⟨fun _ => η,cg_const_alloc 1 hη0 hη1⟩)
  rintro _ ⟨e,he,rfl⟩
  exact le_csSup (cg_Mprog_bdd 0 η hD) ⟨e,cg_alloc_subset he,rfl⟩

theorem cg_Mprog_false {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Mprog j η (fun _ : Vec r => false) = 0 := by
  have he : errorAllocs j η r |>.Nonempty := ⟨fun _ => η,cg_const_alloc j hη0 hη1⟩
  have h : (cgObj (fun _ : Vec r => false) '' errorAllocs j η r) = {0} := by
    ext x
    constructor
    · rintro ⟨e,_,rfl⟩
      simp [cgObj,ind]
    · intro H
      obtain ⟨e,he⟩ := he
      exact ⟨e,he,by simpa [cgObj,ind] using H.symm⟩
  change sSup (cgObj (fun _ : Vec r => false) '' errorAllocs j η r)=0
  rw [h,csSup_singleton]

theorem cg_matVec_measurable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (matVec A) := by
  unfold matVec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : Vec n => ∑ j : Fin n, A i j * x j)
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable

theorem cg_Dfga_joint {k : ℕ} (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) := by
  have h := hg.comp (((cg_matVec_measurable Aᵀ).comp measurable_fst).add
    ((cg_matVec_measurable (sqrtGram A)).comp measurable_snd))
  have hh : (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) =
      fun p => if g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 then true else false := by
    funext p
    by_cases h : g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 <;> simp [Dfga,h]
  rw [hh]
  exact measurable_const.ite ((measurableSet_eq_fun h (hf.comp measurable_fst)).compl) measurable_const

theorem cg_Dfga_diagonal {k : ℕ} (f : Vec k → Bool) (u z : Vec k) :
    Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u z = false := by
  have h₀ : sqrtGram (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by simp [sqrtGram,CFC.sqrt_zero]
  have h₁ : matVec (1 : Matrix (Fin k) (Fin k) ℝ) u = u := by simp [matVec]
  have h₂ : matVec (0 : Matrix (Fin k) (Fin k) ℝ) z = 0 := by simp [matVec]
  simp [Dfga, h₀,h₁,h₂]

theorem cg_Jprog_diagonal {k : ℕ} (f : Vec k → Bool) (j : Fin 2) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Jprog j f f 1 η=0 := by
  have h (u : Vec k) : Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u = fun _ => false :=
    funext (cg_Dfga_diagonal f u)
  simp [Jprog,h,cg_Mprog_false j hη0 hη1]

end CondGeoVerif
end CGSource0

-- CGLabelLaw
section CGSource1

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_labelLaw_error_real {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {A : Set (Vec d)}
    (hA : MeasurableSet A) :
    P.real {z | z.1 ∈ A ∧ z.2 ≠ h z.1} = ∫ x in A, p x ∂(gauss d) := by
  unfold Measure.real
  rw [hP.2 A hA, ← ofReal_integral_eq_lintegral_ofReal
    (cg_bounded_alloc_integrable hp hb).restrict
    (Filter.Eventually.of_forall fun x => (hb x).1)]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun x => (hb x).1))

theorem cg_native_labelLaw_risk {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    risk P h = ∫ x, p x ∂(gauss d) := by
  have heq : {z : Vec d × Bool | h z.1 ≠ z.2} =
      {z | z.1 ∈ Set.univ ∧ z.2 ≠ h z.1} := by
    ext z; simp [ne_comm]
  unfold risk
  rw [heq]
  simpa [Measure.real] using cg_labelLaw_error_real P h p hP hp hb MeasurableSet.univ

theorem cg_native_paired_loss {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h g : Vec d → Bool) (hm : Measurable h) (gm : Measurable g)
    (p : Vec d → ℝ) (hP : IsLabelLaw P h p)
    (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    risk P h - risk P g = ∫ x in {x | h x ≠ g x}, (2*p x-1) ∂(gauss d) := by
  let A : Set (Vec d) := {x | h x ≠ g x}
  have hA : MeasurableSet A := (measurableSet_eq_fun hm gm).compl
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let F : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ g z.1}
  let Common : Set (Vec d × Bool) := {z | z.1 ∉ A ∧ z.2 ≠ h z.1}
  have mE : MeasurableSet E := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
  have mF : MeasurableSet F := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (gm.comp measurable_fst)).compl
  have mC : MeasurableSet Common := (measurable_fst hA.compl).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
  have hED : Disjoint E Common := Set.disjoint_left.mpr
    (fun z hz hc => hc.1 hz.1)
  have hFD : Disjoint F Common := Set.disjoint_left.mpr
    (fun z hz hc => hc.1 hz.1)
  have hEF : Disjoint E F := by
    refine Set.disjoint_left.mpr ?_
    intro z hz h' 
    have H : h z.1 ≠ g z.1 := hz.1
    have Hh : z.2 ≠ h z.1 := hz.2
    have Hg : z.2 ≠ g z.1 := h'.2
    cases a : z.2 <;> cases b : h z.1 <;> cases c : g z.1 <;> simp [a,b,c] at *
  have hU : E ∪ F = Prod.fst ⁻¹' A := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => h.1) (fun h => h.1)
    · intro hz
      have hh : h z.1 ≠ g z.1 := hz
      by_cases he : z.2 = h z.1
      · exact Or.inr ⟨hz,he ▸ hh⟩
      · exact Or.inl ⟨hz,he⟩
  have hH : {z : Vec d × Bool | h z.1 ≠ z.2} = E ∪ Common := by
    ext z
    by_cases hz : z.1 ∈ A <;>
      simp [E, Common, hz, ne_comm]
  have hG : {z : Vec d × Bool | g z.1 ≠ z.2} = F ∪ Common := by
    ext z
    by_cases hz : z.1 ∈ A
    · simp [F, Common, hz, ne_comm]
    · have hEq : h z.1 = g z.1 := not_not.mp hz
      simp [F, Common, hz, hEq, ne_comm]
  have hadd : P.real E + P.real F = (gauss d).real A := by
    rw [← measureReal_union hEF mF, hU]
    unfold Measure.real
    rw [← Measure.map_apply measurable_fst hA, hP.1]
  have hInt : P.real E = ∫ x in A, p x ∂(gauss d) :=
    cg_labelLaw_error_real P h p hP hp hb hA
  dsimp [risk]
  change P.real {z | h z.1 ≠ z.2} - P.real {z | g z.1 ≠ z.2} = _
  rw [hH, hG, measureReal_union hED mC, measureReal_union hFD mC]
  change _ = ∫ x in A, 2 * p x - 1 ∂(gauss d)
  rw [integral_sub ((cg_bounded_alloc_integrable hp hb).restrict.const_mul 2) (integrable_const 1),
    integral_const_mul, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  linarith

end CondGeoVerif

end CGSource1

-- CGLabelDensity
section CGSource2

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_labelLaw_success {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hP : IsLabelLaw P h p) {A : Set (Vec d)} (hA : MeasurableSet A) :
    P {z | z.1 ∈ A ∧ z.2 = h z.1} =
      ∫⁻ x in A, ENNReal.ofReal (1 - p x) ∂(gauss d) := by
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let C : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 = h z.1}
  have hmC : MeasurableSet C := (measurable_fst hA).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  have hd : Disjoint E C := disjoint_left.mpr (fun z hz hc => hz.2 hc.2)
  have hc : E ∪ C = Prod.fst ⁻¹' A := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => h.1) (fun h => h.1)
    · intro hz
      by_cases hh : z.2 = h z.1
      · exact Or.inr ⟨hz,hh⟩
      · exact Or.inl ⟨hz,hh⟩
  have heq : P E + P C = gauss d A := by
    rw [← measure_union hd hmC, hc, ← Measure.map_apply measurable_fst hA, hP.1]
  have hi : (∫⁻ x in A, ENNReal.ofReal (p x) ∂(gauss d)) +
      (∫⁻ x in A, ENNReal.ofReal (1-p x) ∂(gauss d)) = gauss d A := by
    have hAdd := lintegral_add_left (μ := (gauss d).restrict A)
      (f := fun x => ENNReal.ofReal (p x)) (ENNReal.measurable_ofReal.comp hp)
      (fun x => ENNReal.ofReal (1-p x))
    rw [← hAdd]
    have HH : (fun x => ENNReal.ofReal (p x) + ENNReal.ofReal (1-p x)) =
        fun _ => (1 : ℝ≥0∞) := by
      funext x
      rw [← ENNReal.ofReal_add (hb x).1 (sub_nonneg.mpr (hb x).2)]
      simp
    rw [HH, lintegral_const, Measure.restrict_apply_univ, one_mul]
  change P C = _
  apply (ENNReal.add_right_inj (a := P E) (measure_ne_top _ _)).mp
  rw [heq, show P E = _ from hP.2 A hA, hi]

noncomputable def cgWrongGraph {d : ℕ} (h : Vec d → Bool) (x : Vec d) : Vec d × Bool :=
  (x, !h x)

noncomputable def cgRightGraph {d : ℕ} (h : Vec d → Bool) (x : Vec d) : Vec d × Bool :=
  (x, h x)

theorem cg_graphs_measurable {d : ℕ} (h : Vec d → Bool) (hm : Measurable h) :
    Measurable (cgWrongGraph h) ∧ Measurable (cgRightGraph h) := by
  exact ⟨measurable_id.prodMk ((Measurable.of_discrete : Measurable Bool.not).comp hm),
    measurable_id.prodMk hm⟩

/-- Two measurable label graphs give a disjoint decomposition of the law. -/
theorem cg_labelLaw_graphs {d : ℕ} (P : Measure (Vec d × Bool))
    [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hP : IsLabelLaw P h p) :
    P = ((gauss d).withDensity (fun x => ENNReal.ofReal (p x))).map (cgWrongGraph h) +
      ((gauss d).withDensity (fun x => ENNReal.ofReal (1-p x))).map (cgRightGraph h) := by
  have hmG := cg_graphs_measurable h hm
  ext S hS
  let A := cgWrongGraph h ⁻¹' S
  let B := cgRightGraph h ⁻¹' S
  have hA : MeasurableSet A := hmG.1 hS
  have hB : MeasurableSet B := hmG.2 hS
  let E : Set (Vec d × Bool) := {z | z.1 ∈ A ∧ z.2 ≠ h z.1}
  let C : Set (Vec d × Bool) := {z | z.1 ∈ B ∧ z.2 = h z.1}
  have hd : Disjoint E C := disjoint_left.mpr (fun z hz hc => hz.2 hc.2)
  have hmC : MeasurableSet C := (measurable_fst hB).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  have wk (z : Vec d × Bool) (hz : z.2 ≠ h z.1) : cgWrongGraph h z.1 = z := by
    refine Prod.ext ?_ ?_
    · rfl
    change (!h z.1) = z.2
    cases ha : h z.1 <;> cases hy : z.2 <;> simp [ha, hy] at *
  have rt (z : Vec d × Bool) (hz : z.2 = h z.1) : cgRightGraph h z.1 = z :=
    Prod.ext rfl hz.symm
  have hpart : S = E ∪ C := by
    ext z
    constructor
    · intro hz
      by_cases hh : z.2 = h z.1
      · exact Or.inr ⟨show cgRightGraph h z.1 ∈ S by rwa [rt z hh],hh⟩
      · exact Or.inl ⟨show cgWrongGraph h z.1 ∈ S by rwa [wk z hh],hh⟩
    · intro hz
      rcases hz with hh | hh
      · have ho : cgWrongGraph h z.1 ∈ S := hh.1
        rwa [wk z hh.2] at ho
      · have ho : cgRightGraph h z.1 ∈ S := hh.1
        rwa [rt z hh.2] at ho
  have hSum : P S =
      (∫⁻ x in A, ENNReal.ofReal (p x) ∂(gauss d)) +
      (∫⁻ x in B, ENNReal.ofReal (1-p x) ∂(gauss d)) := by
    rw [hpart, measure_union hd hmC, show P E = _ from hP.2 A hA,
      show P C = _ from cg_labelLaw_success P h hm p hp hb hP hB]
  rw [hSum, Measure.add_apply, Measure.map_apply hmG.1 hS,
    Measure.map_apply hmG.2 hS, withDensity_apply _ hA, withDensity_apply _ hB]

end CondGeoVerif

end CGSource2

-- CGNormalizedAlloc
section CGSource3

open MeasureTheory ProbabilityTheory

namespace CondGeoVerif

theorem cg_normalized_alloc_measurable {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) :
    Measurable (fun p : Vec k × Vec k => normAlloc η e p.1 p.2) :=
  (he.sub_const _).div_const _

theorem cg_normalized_alloc_mean_zero {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    (∫ z, normAlloc η e u z ∂(gauss k)) = 0 := by
  unfold normAlloc
  rw [integral_div, integral_sub (cg_bounded_alloc_integrable he.1 he.2.1) (integrable_const _),
      he.2.2.1]
  simp

theorem cg_normalized_alloc_first_zero {k : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    {u : Vec k} (he : e u ∈ errorAllocs 1 η k) (i : Fin k) :
    (∫ z, z i * normAlloc η e u z ∂(gauss k)) = 0 := by
  have hI : Integrable (fun z : Vec k => z i) (gauss k) := by
    let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) i
    exact L.integrable_comp IsGaussian.integrable_fun_id
  have hIe : Integrable (fun z : Vec k => z i * e u z) (gauss k) := by
    apply hI.mul_bdd he.1.aestronglyMeasurable (c := 1)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he.2.1 x).1]
    exact (he.2.1 x).2
  have hh (z : Vec k) : z i * normAlloc η e u z =
      ((z i * e u z) - z i * η) / Real.sqrt (η*(1-η)) := by
    unfold normAlloc
    rw [← mul_div_assoc, mul_sub]
  simp_rw [hh]
  rw [integral_div, integral_sub hIe (hI.mul_const _), integral_mul_const,
      he.2.2.2 rfl i, cg_coordinate_mean]
  simp

/-- The standardized allocation has second moment at most one. -/
theorem cg_normalized_alloc_second_le_one {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    (∫ z, normAlloc η e u z ^ 2 ∂(gauss k)) ≤ 1 := by
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c^2 = η*(1-η) := Real.sq_sqrt (by positivity)
  have hI := cg_bounded_alloc_integrable he.1 he.2.1
  have hsq : Integrable (fun z => (e u z - η)^2) (gauss k) := by
    apply Integrable.of_bound ((he.1.sub_const η).pow_const 2).aestronglyMeasurable 1
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := he.2.1 z
    have H : |e u z - η| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) H 2).trans_eq (by norm_num)
  have hupper : (∫ z, (e u z - η)^2 ∂(gauss k)) ≤ η*(1-η) := by
    have hint : (∫ z, (1-2*η)*e u z + η^2 ∂(gauss k)) = η * (1-η) := by
      rw [integral_add (hI.const_mul _) (integrable_const _),
          integral_const_mul, he.2.2.1]
      simp
      ring
    rw [← hint]
    apply integral_mono hsq ((hI.const_mul _).add (integrable_const _))
    intro z
    have hh := mul_nonneg (he.2.1 z).1 (sub_nonneg.mpr (he.2.1 z).2)
    change (e u z - η)^2 ≤ (1-2*η)*e u z + η^2
    nlinarith
  change (∫ z, ((e u z - η) / c)^2 ∂(gauss k)) ≤ 1
  simp_rw [div_pow]
  rw [integral_div, hc2, div_le_one (by positivity)]
  exact hupper

end CondGeoVerif

end CGSource3

-- CGLikelihoodAlgebra
section CGSource4

namespace CondGeoVerif

/-- Two conditional binary likelihood ratios, averaged under the anchor law. -/
theorem cg_binary_likelihood_product (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η * (e / η) * (e' / η) +
      (1-η) * ((1-e) / (1-η)) * ((1-e') / (1-η)) =
        1 + (e-η)*(e'-η)/(η*(1-η)) := by
  have hh : (1 - η : ℝ) ≠ 0 := by linarith
  field_simp [hη0.ne', hh]
  <;> ring

theorem cg_binary_normalized_likelihood (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η * (e / η) * (e' / η) +
      (1-η) * ((1-e) / (1-η)) * ((1-e') / (1-η)) =
        1 + ((e-η)/Real.sqrt (η*(1-η))) * ((e'-η)/Real.sqrt (η*(1-η))) := by
  rw [cg_binary_likelihood_product η e e' hη0 hη1, div_mul_div_comm]
  congr 2
  rw [← pow_two, Real.sq_sqrt (by positivity)]

theorem cg_binary_likelihood_nonnegative (η e e' : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (he : 0 ≤ e ∧ e ≤ 1) (he' : 0 ≤ e' ∧ e' ≤ 1) :
    0 ≤ 1 + ((e-η)/Real.sqrt (η*(1-η))) * ((e'-η)/Real.sqrt (η*(1-η))) := by
  rw [← cg_binary_normalized_likelihood η e e' hη0 hη1]
  have h1 : 0 ≤ 1-η := by linarith
  have h2 : 0 ≤ 1-e := by linarith [he.2]
  have h3 : 0 ≤ 1-e' := by linarith [he'.2]
  exact add_nonneg
    (mul_nonneg (mul_nonneg hη0.le (div_nonneg he.1 hη0.le)) (div_nonneg he'.1 hη0.le))
    (mul_nonneg (mul_nonneg h1 (div_nonneg h2 h1)) (div_nonneg h3 h1))

end CondGeoVerif

end CGSource4

-- CGLikelihoodRatio
section CGSource5

open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 800000

namespace CondGeoVerif

theorem cg_withDensity_map_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hf hS, withDensity_apply _ (hf hS),
    setLIntegral_map hS hg hf]
  rfl

noncomputable def cgLabelRatio {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (z : Vec d × Bool) : ℝ :=
  if z.2 = h z.1 then (1 - p z.1) / (1 - η) else p z.1 / η

theorem cg_labelRatio_measurable {d : ℕ} {h : Vec d → Bool} (hm : Measurable h)
    {p : Vec d → ℝ} (hp : Measurable p) (η : ℝ) : Measurable (cgLabelRatio h η p) := by
  apply Measurable.ite (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  · exact (measurable_const.sub (hp.comp measurable_fst)).div_const _
  · exact (hp.comp measurable_fst).div_const _

theorem cg_labelRatio_nonneg {d : ℕ} {h : Vec d → Bool} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {p : Vec d → ℝ} (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : Vec d × Bool) :
    0 ≤ cgLabelRatio h η p z := by
  unfold cgLabelRatio
  split
  · exact div_nonneg (sub_nonneg.mpr (hb _).2) (by linarith)
  · exact div_nonneg (hb _).1 hη0.le

theorem cg_ratio_error_graph {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (x : Vec d) : cgLabelRatio h η p (cgWrongGraph h x) = p x / η := by
  unfold cgLabelRatio cgWrongGraph
  change (if (!h x) = h x then _ else _) = _
  cases hx : h x <;> simp [hx]

theorem cg_ratio_success_graph {d : ℕ} (h : Vec d → Bool) (η : ℝ)
    (p : Vec d → ℝ) (x : Vec d) : cgLabelRatio h η p (cgRightGraph h x) = (1-p x)/(1-η) := by
  simp [cgLabelRatio,cgRightGraph]

/-- Native labeled law has the explicit binary likelihood relative to the constant-noise anchor. -/
theorem cg_labelLaw_withDensity {d : ℕ} (Q P : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (p : Vec d → ℝ) (hp : Measurable p)
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hQ : IsLabelLaw Q h (fun _ => η))
    (hP : IsLabelLaw P h p) :
    P = Q.withDensity (fun z => ENNReal.ofReal (cgLabelRatio h η p z)) := by
  let L : Vec d × Bool → ℝ≥0∞ := fun z => ENNReal.ofReal (cgLabelRatio h η p z)
  have hL : Measurable L := ENNReal.measurable_ofReal.comp (cg_labelRatio_measurable hm hp η)
  have hgraphs := cg_graphs_measurable h hm
  rw [cg_labelLaw_graphs Q h hm (fun _ => η) measurable_const (fun _ => ⟨hη0.le,hη1.le⟩) hQ,
    cg_labelLaw_graphs P h hm p hp hb hP, withDensity_add_measure,
    cg_withDensity_map_pullback _ hgraphs.1 hL,
    cg_withDensity_map_pullback _ hgraphs.2 hL]
  change _ =
    (((gauss d).withDensity (fun _ => ENNReal.ofReal η)).withDensity (L ∘ cgWrongGraph h)).map _ +
    (((gauss d).withDensity (fun _ => ENNReal.ofReal (1-η))).withDensity (L ∘ cgRightGraph h)).map _
  rw [← withDensity_mul _ measurable_const (hL.comp hgraphs.1),
      ← withDensity_mul _ measurable_const (hL.comp hgraphs.2)]
  have he : (fun _ : Vec d => ENNReal.ofReal η) * (L ∘ cgWrongGraph h) =
      fun x => ENNReal.ofReal (p x) := by
    funext x
    change ENNReal.ofReal η * ENNReal.ofReal (cgLabelRatio h η p (cgWrongGraph h x)) = _
    rw [cg_ratio_error_graph, ← ENNReal.ofReal_mul hη0.le]
    congr 1
    field_simp
  have hc : (fun _ : Vec d => ENNReal.ofReal (1-η)) * (L ∘ cgRightGraph h) =
      fun x => ENNReal.ofReal (1-p x) := by
    funext x
    have H : 0 < (1-η : ℝ) := by linarith
    change ENNReal.ofReal (1-η) * ENNReal.ofReal (cgLabelRatio h η p (cgRightGraph h x)) = _
    rw [cg_ratio_success_graph, ← ENNReal.ofReal_mul H.le]
    congr 1
    field_simp
  rw [he,hc]

theorem cg_labelLaw_rnDeriv {d : ℕ} (Q P : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (h : Vec d → Bool) (hm : Measurable h)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (p : Vec d → ℝ) (hp : Measurable p)
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hQ : IsLabelLaw Q h (fun _ => η))
    (hP : IsLabelLaw P h p) :
    (fun z => (P.rnDeriv Q z).toReal) =ᵐ[Q] cgLabelRatio h η p := by
  rw [cg_labelLaw_withDensity Q P h hm hη0 hη1 p hp hb hQ hP]
  have H : (Q.withDensity (fun z => ENNReal.ofReal (cgLabelRatio h η p z))).rnDeriv Q =ᵐ[Q]
      (fun z => ENNReal.ofReal (cgLabelRatio h η p z)) :=
    Measure.rnDeriv_withDensity Q
      (ENNReal.measurable_ofReal.comp (cg_labelRatio_measurable hm hp η))
  filter_upwards [H] with x hx
  rw [hx, ENNReal.toReal_ofReal (cg_labelRatio_nonneg hη0 hη1 hb x)]

end CondGeoVerif

end CGSource5

-- CGLikelihoodKernel
section CGSource6

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_label_integral {d : ℕ} (Q : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hQ : IsLabelLaw Q h p) (G : Vec d × Bool → ℝ) (hG : Measurable G)
    (hGi : Integrable G Q) :
    (∫ z, G z ∂Q) =
      (∫ x, p x * G (cgWrongGraph h x) ∂(gauss d)) +
      (∫ x, (1-p x) * G (cgRightGraph h x) ∂(gauss d)) := by
  let e (x : Vec d) := ENNReal.ofReal (p x)
  let c (x : Vec d) := ENNReal.ofReal (1-p x)
  let μe := ((gauss d).withDensity e).map (cgWrongGraph h)
  let μc := ((gauss d).withDensity c).map (cgRightGraph h)
  have he : Measurable e := ENNReal.measurable_ofReal.comp hp
  have hc : Measurable c := ENNReal.measurable_ofReal.comp (measurable_const.sub hp)
  have H : Q = μe + μc := cg_labelLaw_graphs Q h hm p hp hb hQ
  rw [H] at hGi ⊢
  rw [integral_add_measure hGi.left_of_add_measure hGi.right_of_add_measure]
  have hg := cg_graphs_measurable h hm
  change (∫ z, G z ∂μe) + (∫ z, G z ∂μc) = _
  unfold μe μc
  rw [integral_map hg.1.aemeasurable hG.aestronglyMeasurable,
    integral_map hg.2.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul he (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hc (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [(show ∀ x, (e x).toReal = p x from fun x => ENNReal.toReal_ofReal (hb x).1),
    (show ∀ x, (c x).toReal = 1-p x from fun x => ENNReal.toReal_ofReal (sub_nonneg.mpr (hb x).2))]

theorem cg_labelRatio_le {d : ℕ} {h : Vec d → Bool} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {p : Vec d → ℝ} (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (z : Vec d × Bool) :
    cgLabelRatio h η p z ≤ 1/η + 1/(1-η) := by
  have hp := hb z.1
  have h1 : 0 < 1-η := by linarith
  unfold cgLabelRatio
  split
  · have hh := div_le_div_of_nonneg_right (show 1-p z.1 ≤ 1 by linarith [hp.1]) h1.le
    linarith [div_nonneg (show 0 ≤ (1 : ℝ) by norm_num) hη0.le]
  · have hh := div_le_div_of_nonneg_right hp.2 hη0.le
    linarith [div_nonneg (show 0 ≤ (1 : ℝ) by norm_num) h1.le]

set_option maxHeartbeats 800000 in
theorem cg_native_label_kernel {d : ℕ} (Q P P' : Measure (Vec d × Bool))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (h : Vec d → Bool) (hm : Measurable h) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (p p' : Vec d → ℝ) (hp : Measurable p) (hp' : Measurable p')
    (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hb' : ∀ x, 0 ≤ p' x ∧ p' x ≤ 1)
    (hQ : IsLabelLaw Q h (fun _ => η)) (hP : IsLabelLaw P h p) (hP' : IsLabelLaw P' h p') :
    likKernel Q P P' =
        1 + ∫ x, ((p x-η)/Real.sqrt (η*(1-η))) * ((p' x-η)/Real.sqrt (η*(1-η))) ∂(gauss d) ∧
      0 ≤ likKernel Q P P' := by
  let G (z : Vec d × Bool) := cgLabelRatio h η p z * cgLabelRatio h η p' z
  let B : ℝ := 1/η + 1/(1-η)
  have hη : 0 < 1-η := by linarith
  have hB : 0 ≤ B := add_nonneg (div_nonneg zero_le_one hη0.le) (div_nonneg zero_le_one hη.le)
  have hG := (cg_labelRatio_measurable hm hp η).mul (cg_labelRatio_measurable hm hp' η)
  have hGm : Measurable G := hG
  have hG0 (z : Vec d × Bool) : 0 ≤ G z :=
    mul_nonneg (cg_labelRatio_nonneg hη0 hη1 hb z) (cg_labelRatio_nonneg hη0 hη1 hb' z)
  have hGb (z : Vec d × Bool) : G z ≤ B*B := by
    exact mul_le_mul (cg_labelRatio_le hη0 hη1 hb z) (cg_labelRatio_le hη0 hη1 hb' z)
      (cg_labelRatio_nonneg hη0 hη1 hb' z) hB
  have hGi : Integrable G Q := by
    apply Integrable.of_bound hGm.aestronglyMeasurable (B*B)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact hGb z
  have he := cg_labelLaw_rnDeriv Q P h hm hη0 hη1 p hp hb hQ hP
  have hc := cg_labelLaw_rnDeriv Q P' h hm hη0 hη1 p' hp' hb' hQ hP'
  have hEQ : likKernel Q P P' = ∫ z, G z ∂Q :=
    integral_congr_ae (by filter_upwards [he,hc] with z h1 h2 using congrArg₂ (· * ·) h1 h2)
  rw [hEQ]
  refine ⟨?_, integral_nonneg hG0⟩
  rw [cg_label_integral Q h hm (fun _ => η) measurable_const (fun _ => ⟨hη0.le,hη1.le⟩) hQ G hGm hGi]
  have hh (f : Vec d → Vec d × Bool) (hf : Measurable f) (a : ℝ) (ha : 0 ≤ a) :
      Integrable (fun x => a * G (f x)) (gauss d) := by
    apply Integrable.of_bound (measurable_const.mul (hGm.comp hf)).aestronglyMeasurable (a*(B*B))
    filter_upwards [] with x
    change ‖a * G (f x)‖ ≤ a*(B*B)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (hG0 (f x)))]
    exact mul_le_mul_of_nonneg_left (hGb (f x)) ha
  have hgraph := cg_graphs_measurable h hm
  rw [← integral_add (hh _ hgraph.1 η hη0.le) (hh _ hgraph.2 _ hη.le)]
  simp_rw [G, cg_ratio_error_graph, cg_ratio_success_graph]
  have hpoint (x : Vec d) :
      η * (p x / η * (p' x / η)) + (1-η)*((1-p x)/(1-η) * ((1-p' x)/(1-η))) =
      1 + (p x-η)/Real.sqrt (η*(1-η)) * ((p' x-η)/Real.sqrt (η*(1-η))) := by
    simpa only [mul_assoc] using cg_binary_normalized_likelihood η (p x) (p' x) hη0 hη1
  simp_rw [hpoint]
  have hprod : Integrable (fun x => (p x-η)/Real.sqrt (η*(1-η)) *
      ((p' x-η)/Real.sqrt (η*(1-η)))) (gauss d) := by
    have H := (hh _ hgraph.1 η hη0.le).add (hh _ hgraph.2 _ hη.le)
    have H' := H.sub (integrable_const (1 : ℝ))
    have HE : (fun x => η * G (cgWrongGraph h x) + (1-η)*G (cgRightGraph h x) - 1) =
        fun x => (p x-η)/Real.sqrt (η*(1-η)) * ((p' x-η)/Real.sqrt (η*(1-η))) := by
      funext x
      simp only [G, cg_ratio_error_graph, cg_ratio_success_graph, hpoint, add_sub_cancel_left]
    exact HE ▸ H'
  rw [integral_add (integrable_const _) hprod]
  simp

end CondGeoVerif

end CGSource6

-- CGGaussianFrame
section CGSource7

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_continuous {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matVec W) := by
  have h : matVec W = (fun x => W.toEuclideanLin x) := by
    funext x
    exact (Matrix.toEuclideanLin_apply W x).symm
  rw [h]
  exact W.toEuclideanLin.continuous_of_finiteDimensional

private theorem cg_transpose_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1

theorem cg_matVec_mul {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin p) ℝ) (x : Vec p) :
    matVec W (matVec V x) = matVec (W * V) x := by
  unfold matVec
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem cg_norm_frame {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) (t : Vec k) :
    ‖matVec W t‖ = ‖t‖ := by
  have hWt : Wᵀ * W = 1 := hW
  have hh : ⟪matVec W t, matVec W t⟫ = ⟪t, matVec Wᵀ (matVec W t)⟫ := by
    simpa only [Matrix.toEuclideanLin_apply, matVec] using
      (show ⟪W.toEuclideanLin t, W.toEuclideanLin t⟫ =
          ⟪t, Wᵀ.toEuclideanLin (W.toEuclideanLin t)⟫ by
        rw [cg_transpose_adjoint, LinearMap.adjoint_inner_right])
  rw [cg_matVec_mul, hWt] at hh
  have h1 : matVec (1 : Matrix (Fin k) (Fin k) ℝ) t = t := by simp [matVec]
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (matVec W t), norm_nonneg t]

theorem cg_gauss_frame_map {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : (gauss d).map (matVec Wᵀ) = gauss k := by
  have hmeas : Measurable (matVec Wᵀ) := (cg_matVec_continuous Wᵀ).measurable
  letI : IsProbabilityMeasure ((gauss d).map (matVec Wᵀ)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((gauss d).map (matVec Wᵀ)) t = charFun (gauss d) (matVec W t) := by
      rw [charFun_apply, charFun_apply,
        integral_map hmeas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      congr 1
      funext x
      have hh : ⟪matVec Wᵀ x, t⟫ = ⟪x, matVec W t⟫ := by
        simpa only [Matrix.toEuclideanLin_apply, matVec] using
          (show ⟪Wᵀ.toEuclideanLin x, t⟫ = ⟪x, W.toEuclideanLin t⟫ by
            rw [← LinearMap.adjoint_inner_right, ← cg_transpose_adjoint, Matrix.transpose_transpose])
      rw [hh]
    _ = charFun (gauss k) t := by rw [charFun_stdGaussian, charFun_stdGaussian, cg_norm_frame hW]

end CondGeoVerif

end CGSource7

-- CGHiddenBlocks
section CGSource8

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_splitU_coord {k D : ℕ} (x : Vec (k+D)) (i : Fin k) :
    splitU x i = x (Fin.castAdd D i) := by
  classical
  have H (a : Fin (k+D)) : a.val = i.val ↔ a = Fin.castAdd D i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (∑ a : Fin (k+D), (if a.val = i.val then (1:ℝ) else 0)*x a) = _
  simp [H, ite_mul]

theorem cg_splitU_continuous {k D : ℕ} : Continuous (splitU : Vec (k+D) → Vec k) :=
  cg_matVec_continuous (coordFrame (k+D) k)ᵀ

theorem cg_splitZ_continuous {k D : ℕ} : Continuous (splitZ : Vec (k+D) → Vec D) := by
  unfold splitZ
  exact (PiLp.continuous_toLp 2 (fun _ : Fin D => ℝ)).comp
    (continuous_pi (fun i => PiLp.continuous_apply 2 (fun _ : Fin (k+D) => ℝ) (Fin.natAdd k i)))

set_option maxHeartbeats 800000 in
theorem cg_gauss_split_blocks (k D : ℕ) :
    (gauss (k+D)).map (fun x => (splitU x, splitZ x)) = (gauss k).prod (gauss D) := by
  let G := gaussianReal 0 1
  let s (x : Fin (k+D) → ℝ) : (Fin k → ℝ) × (Fin D → ℝ) :=
    (fun i => x (Fin.castAdd D i), fun i => x (Fin.natAdd k i))
  have hs : MeasurePreserving s (Measure.pi (fun _ : Fin (k+D) => G))
      ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))) := by
    have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin D => ℝ)
      (fun _ => G) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm
    have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin D => ℝ) (fun _ => G)
    convert h2.comp h1 using 1
    funext x
    apply Prod.ext
    · funext i
      change x (Fin.castAdd D i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inl i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    · funext i
      change x (Fin.natAdd k i) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ⊕ Fin D => ℝ) (finSumFinEquiv : Fin k ⊕ Fin D ≃ Fin (k+D)).symm x (Sum.inr i)
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  let to₁ := (WithLp.toLp 2 : (Fin k → ℝ) → Vec k)
  let to₂ := (WithLp.toLp 2 : (Fin D → ℝ) → Vec D)
  let to₀ := (WithLp.toLp 2 : (Fin (k+D) → ℝ) → Vec (k+D))
  have m₁ : Measurable to₁ := (PiLp.continuous_toLp 2 _).measurable
  have m₂ : Measurable to₂ := (PiLp.continuous_toLp 2 _).measurable
  have m₀ : Measurable to₀ := (PiLp.continuous_toLp 2 _).measurable
  have hm : Measurable (fun x : Vec (k+D) => (splitU x, splitZ x)) :=
    cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  calc
    _ = (Measure.pi (fun _ : Fin (k+D) => G)).map ((Prod.map to₁ to₂) ∘ s) := by
      have h := (map_pi_eq_stdGaussian (ι := Fin (k+D))).symm
      change ((gauss (k+D)).map (fun x => (splitU x, splitZ x))) = _
      rw [show gauss (k+D) = (Measure.pi (fun _ : Fin (k+D) => G)).map to₀ from h,
        Measure.map_map hm m₀]
      congr 1
      funext x
      apply Prod.ext
      · ext i
        exact cg_splitU_coord (to₀ x) i
      · rfl
    _ = ((Measure.pi (fun _ : Fin k => G)).prod (Measure.pi (fun _ : Fin D => G))).map
          (Prod.map to₁ to₂) := by
      rw [← Measure.map_map (m₁.prodMap m₂) hs.measurable, hs.map_eq]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ m₁ m₂]
      exact congrArg₂ Measure.prod (map_pi_eq_stdGaussian (ι := Fin k))
        (map_pi_eq_stdGaussian (ι := Fin D))

theorem cg_hidden_coordinates_map {k D : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) :
    (gauss (k+D)).map (fun x => (splitU x, matVec Vᵀ (splitZ x))) = (gauss k).prod (gauss k) := by
  have hm := cg_splitU_continuous (k := k) (D := D) |>.measurable.prodMk
    (cg_splitZ_continuous (k := k) (D := D)).measurable
  have hm' := (cg_matVec_continuous Vᵀ).measurable
  have H : (fun x : Vec (k+D) => (splitU (k := k) (D := D) x, matVec Vᵀ (splitZ x))) =
      Prod.map (id : Vec k → Vec k) (matVec Vᵀ) ∘
        (fun x : Vec (k+D) => (splitU x,splitZ x)) := rfl
  rw [H, ← Measure.map_map (measurable_id.prodMap hm') hm, cg_gauss_split_blocks,
      ← Measure.map_prod_map _ _ measurable_id hm', Measure.map_id, cg_gauss_frame_map hV]

end CondGeoVerif

end CGSource8

-- CGHiddenFrame
section CGSource9

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_sqrtGram_symm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (sqrtGram A)ᵀ = sqrtGram A := by
  have H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᵀ * A))).isHermitian
  simpa [sqrtGram, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H

noncomputable def cgHiddenFrame {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) : Matrix (Fin (k+D)) (Fin k) ℝ :=
  fun i j => Fin.addCases (fun a => A a j) (fun b => (V * sqrtGram A) b j) i

theorem cg_hiddenFrame_gram {k D : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin D) (Fin k) ℝ) :
    (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V =
      Aᵀ * A + (V * sqrtGram A)ᵀ * (V * sqrtGram A) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, Matrix.mul_apply]

theorem cg_hiddenFrame_stiefel {k D : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : IsContraction A) {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) : cgHiddenFrame A V ∈ stiefel (k+D) k := by
  have ha : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ 1 - Aᵀ * A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hs : sqrtGram A * sqrtGram A = 1 - Aᵀ * A := CFC.sqrt_mul_sqrt_self _ ha
  have hv : Vᵀ * V = 1 := hV
  change (cgHiddenFrame A V)ᵀ * cgHiddenFrame A V = 1
  rw [cg_hiddenFrame_gram, Matrix.transpose_mul, cg_sqrtGram_symm]
  have heq : sqrtGram A * Vᵀ * (V * sqrtGram A) = sqrtGram A * (Vᵀ * V) * sqrtGram A := by
    simp only [Matrix.mul_assoc]
  rw [heq, hv, mul_one, hs]
  abel

theorem cg_hiddenFrame_value {k D : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : matVec Aᵀ (splitU x) + matVec (sqrtGram A) (matVec Vᵀ (splitZ x)) =
      matVec (cgHiddenFrame A V)ᵀ x := by
  rw [cg_matVec_mul, ← cg_sqrtGram_symm A, ← Matrix.transpose_mul]
  ext i
  change (∑ j : Fin k, A j i * splitU x j) +
    (∑ j : Fin D, (V * sqrtGram A) j i * splitZ x j) =
      ∑ j : Fin (k+D), cgHiddenFrame A V j i * x j
  rw [Fin.sum_univ_add]
  simp [cgHiddenFrame, cg_splitU_coord, splitZ]

theorem cg_hiddenFrame_prediction {k D : ℕ} (g : Vec k → Bool)
    (A : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin D) (Fin k) ℝ)
    (x : Vec (k+D)) : hiddenComp g A V x = frameRule g (cgHiddenFrame A V) x := by
  unfold hiddenComp frameRule
  rw [cg_hiddenFrame_value]

theorem cg_hiddenComp_proper {k D : ℕ} {F : Set (Vec k → Bool)} {g : Vec k → Bool}
    (hg : g ∈ F) {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsContraction A)
    {V : Matrix (Fin D) (Fin k) ℝ} (hV : V ∈ stiefel D k) :
    hiddenComp g A V ∈ projClass F (k+D) :=
  ⟨g,hg,cgHiddenFrame A V,cg_hiddenFrame_stiefel hA hV,funext (cg_hiddenFrame_prediction g A V)⟩

end CondGeoVerif

end CGSource9

-- CGGaussianCovariance
section CGSource10

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) (y : Vec m) :
    ⟪matVec W x,y⟫ = ⟪x, matVec Wᵀ y⟫ := by
  have H : Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
  simpa only [Matrix.toEuclideanLin_apply, matVec] using
    (show ⟪W.toEuclideanLin x, y⟫ = ⟪x,Wᵀ.toEuclideanLin y⟫ by
      rw [H, LinearMap.adjoint_inner_right])

theorem cg_gauss_linear_char {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (y : Vec m) :
    charFun ((gauss n).map (matVec W)) y = charFun (gauss n) (matVec Wᵀ y) := by
  have hm := (cg_matVec_continuous W).measurable
  rw [charFun_apply, charFun_apply,
      integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  congr 1
  funext x
  rw [cg_matVec_adjoint]

theorem cg_gauss_linear_map_eq_of_gram {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin p) ℝ) (h : W * Wᵀ = V * Vᵀ) :
    (gauss n).map (matVec W) = (gauss p).map (matVec V) := by
  letI : IsProbabilityMeasure ((gauss n).map (matVec W)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous W).measurable.aemeasurable
  letI : IsProbabilityMeasure ((gauss p).map (matVec V)) :=
    Measure.isProbabilityMeasure_map (cg_matVec_continuous V).measurable.aemeasurable
  apply Measure.ext_of_charFun
  funext y
  rw [cg_gauss_linear_char, cg_gauss_linear_char, charFun_stdGaussian, charFun_stdGaussian]
  have hw : ‖matVec Wᵀ y‖ ^ 2 = ⟪y, matVec (W * Wᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hv : ‖matVec Vᵀ y‖ ^ 2 = ⟪y, matVec (V * Vᵀ) y⟫ := by
    rw [← real_inner_self_eq_norm_sq, cg_matVec_adjoint, Matrix.transpose_transpose, cg_matVec_mul]
  have hs : ‖matVec Wᵀ y‖ ^ 2 = ‖matVec Vᵀ y‖ ^ 2 := by rw [hw,hv,h]
  have he : ‖matVec Wᵀ y‖ = ‖matVec Vᵀ y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  rw [he]

/-- Concatenation of two frame matrices. -/
noncomputable def cgJoinCols {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) :
    Matrix (Fin D) (Fin (k+k)) ℝ :=
  fun i j => Fin.addCases (fun a => V i a) (fun b => W i b) j

theorem cg_joinCols_gram_eq {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (cgJoinCols V W)ᵀ * cgJoinCols V W = (cgJoinCols V' W')ᵀ * cgJoinCols V' W' := by
  have hVV : Vᵀ * V = 1 := hV
  have hWW : Wᵀ * W = 1 := hW
  have hVV' : V'ᵀ * V' = 1 := hV'
  have hWW' : W'ᵀ * W' = 1 := hW'
  have hrev : Wᵀ * V = W'ᵀ * V' := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose h
  ext i j
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j
  · have hh := congrFun (congrFun (hVV.trans hVV'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun h i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun hrev i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh
  · have hh := congrFun (congrFun (hWW.trans hWW'.symm) i) j
    simpa [cgJoinCols, Matrix.mul_apply, -Fin.natAdd_eq_addNat] using hh

theorem cg_joinCols_split {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (z : Vec D) :
    (splitU (matVec (cgJoinCols V W)ᵀ z), splitZ (matVec (cgJoinCols V W)ᵀ z)) =
      (matVec Vᵀ z, matVec Wᵀ z) := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [cg_splitU_coord]
    change (∑ j, cgJoinCols V W j (Fin.castAdd k i) * z j) = ∑ j, V j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]
  · ext i
    change (∑ j, cgJoinCols V W j (Fin.natAdd k i) * z j) = ∑ j, W j i * z j
    simp [cgJoinCols, -Fin.natAdd_eq_addNat]

theorem cg_gauss_joint_frames_of_cross {D E k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (V' W' : Matrix (Fin E) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (hV' : V' ∈ stiefel E k) (hW' : W' ∈ stiefel E k)
    (h : Vᵀ * W = V'ᵀ * W') :
    (gauss D).map (fun z => (matVec Vᵀ z,matVec Wᵀ z)) =
      (gauss E).map (fun z => (matVec V'ᵀ z,matVec W'ᵀ z)) := by
  have hCov : (cgJoinCols V W)ᵀ * ((cgJoinCols V W)ᵀ)ᵀ =
      (cgJoinCols V' W')ᵀ * ((cgJoinCols V' W')ᵀ)ᵀ := by
    simpa only [Matrix.transpose_transpose] using cg_joinCols_gram_eq V W V' W' hV hW hV' hW' h
  have h1 := cg_gauss_linear_map_eq_of_gram _ _ hCov
  let S (x : Vec (k+k)) : Vec k × Vec k := (splitU x, splitZ x)
  have hS : Measurable S := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have H := congrArg (Measure.map S) h1
  rw [Measure.map_map hS (cg_matVec_continuous _).measurable,
      Measure.map_map hS (cg_matVec_continuous _).measurable] at H
  have hL : S ∘ matVec (cgJoinCols V W)ᵀ = fun z => (matVec Vᵀ z, matVec Wᵀ z) :=
    funext (cg_joinCols_split V W)
  have hR : S ∘ matVec (cgJoinCols V' W')ᵀ = fun z => (matVec V'ᵀ z, matVec W'ᵀ z) :=
    funext (cg_joinCols_split V' W')
  rw [hL,hR] at H
  exact H

end CondGeoVerif

end CGSource10

-- CGFrameCorrelation
section CGSource11

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix MatrixOrder

namespace CondGeoVerif

theorem cg_corr_coord_stiefel {d k : ℕ} (h : k ≤ d) : coordFrame d k ∈ stiefel d k := by
  classical
  change (coordFrame d k)ᵀ * coordFrame d k = 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordFrame]
  by_cases hij : i = j
  · subst j
    have H (a : Fin d) : a.val = i.val ↔ a = Fin.castLE h i := by
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [H, Matrix.one_apply]
  · have H (a : Fin d) :
      ((if a.val = i.val then (1 : ℝ) else 0) * (if a.val = j.val then 1 else 0)) = 0 := by
      by_cases ha : a.val = i.val
      · have hb : a.val ≠ j.val := fun hb => hij (Fin.ext (ha.symm.trans hb))
        simp [ha, (show i.val ≠ j.val from fun h => hij (Fin.ext h))]
      · simp [ha]
    simp [H, Matrix.one_apply, hij]

theorem cg_frame_cross_contraction {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) : IsContraction (Vᵀ * W) := by
  let R := Vᵀ * W
  let C := W - V * R
  have hv : Vᵀ * V = 1 := hV
  have hw : Wᵀ * W = 1 := hW
  have hc : Vᵀ * C = 0 := by
    unfold C
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hv, Matrix.one_mul, sub_self]
  have hct : Cᵀ * V = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hc
  have hWsplit : W = V * R + C := by dsimp [C]; abel
  have xcalc : Wᵀ * W = Rᵀ * R + Cᵀ * C := by
    calc
      Wᵀ * W = (V * R + C)ᵀ * (V * R + C) :=
        congrArg (fun M => Mᵀ * M) hWsplit
      _ = _ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_add, Matrix.mul_assoc Rᵀ Vᵀ (V*R),
          ← Matrix.mul_assoc Vᵀ V R, hv, Matrix.one_mul,
          Matrix.mul_assoc Rᵀ Vᵀ C, hc, Matrix.mul_zero,
          ← Matrix.mul_assoc Cᵀ V R, hct, Matrix.zero_mul, add_zero, zero_add]
  have heq : 1 - Rᵀ * R = Cᵀ * C := by
    rw [← hw, xcalc]
    abel
  change (1 - Rᵀ * R).PosSemidef
  rw [heq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self C

theorem cg_canonical_frame_cross {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    (coordFrame (k+k) k)ᵀ * cgHiddenFrame R 1 = R := by
  classical
  apply Matrix.ext
  intro i j
  have H (a : Fin (k+k)) : a.val = i.val ↔ a = Fin.castAdd k i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (∑ a : Fin (k+k), coordFrame (k+k) k a i * cgHiddenFrame R 1 a j) = R i j
  simp [coordFrame, H, cgHiddenFrame, ite_mul]

theorem cg_frame_pair_map {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ)
    (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    (gauss D).map (fun z => (matVec Vᵀ z,matVec Wᵀ z)) = corrPair (Vᵀ * W) := by
  let R := Vᵀ * W
  let U := coordFrame (k+k) k
  let H := cgHiddenFrame R (1 : Matrix (Fin k) (Fin k) ℝ)
  have hI : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ stiefel k k := by
    change (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
    simp
  have hU : U ∈ stiefel (k+k) k := cg_corr_coord_stiefel (Nat.le_add_right k k)
  have hH : H ∈ stiefel (k+k) k := cg_hiddenFrame_stiefel (cg_frame_cross_contraction V W hV hW) hI
  have hCross : Vᵀ * W = Uᵀ * H := (cg_canonical_frame_cross R).symm
  have hPair := cg_gauss_joint_frames_of_cross V W U H hV hW hU hH hCross
  have fSplit : Measurable (fun x : Vec (k+k) => (splitU (k := k) x, splitZ (k := k) x)) :=
    cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have hT : Measurable (fun p : Vec k × Vec k =>
      (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) :=
    measurable_fst.prodMk (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd))
  have hg (x : Vec (k+k)) :
      matVec Rᵀ (splitU x) + matVec (sqrtGram R) (splitZ x) = matVec Hᵀ x := by
    simpa only [Matrix.transpose_one, matVec, Matrix.one_mulVec, WithLp.toLp_ofLp] using
      cg_hiddenFrame_value R (1 : Matrix (Fin k) (Fin k) ℝ) x
  change _ = corrPair R
  rw [hPair]
  unfold corrPair
  rw [← cg_gauss_split_blocks k k, Measure.map_map hT fSplit]
  have H' : (fun z : Vec (k+k) => (matVec Uᵀ z, matVec Hᵀ z)) =
      (fun p : Vec k × Vec k => (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) ∘
        (fun x : Vec (k+k) => (splitU (k := k) x, splitZ (k := k) x)) := by
    funext z
    exact Prod.ext rfl (hg z).symm
  rw [H']

end CondGeoVerif

end CGSource11

-- CGChaosOrthogonality
section CGSource12

open MeasureTheory ProbabilityTheory

namespace CondGeoVerif

theorem cg_poly_orthogonality_low {k : ℕ} (j : Fin 2) (b : Vec k → ℝ)
    (hi : Integrable b (gauss k)) (h0 : (∫ x, b x ∂(gauss k)) = 0)
    (h1 : j = 1 → ∀ i : Fin k, Integrable (fun z => z i * b z) (gauss k) ∧
      (∫ z, z i * b z ∂(gauss k)) = 0)
    (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree < (j : ℕ)+1) :
    (∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k)) = 0 := by
  classical
  let T (a : Fin k →₀ ℕ) (z : Vec k) :=
    b z * MvPolynomial.eval (fun i => z i) (MvPolynomial.monomial a (q.coeff a))
  have hT (a : Fin k →₀ ℕ) (ha : a ∈ q.support) :
      Integrable (T a) (gauss k) ∧ (∫ z, T a z ∂(gauss k)) = 0 := by
    have H : a.degree ≤ q.totalDegree := MvPolynomial.le_totalDegree ha
    by_cases hz : a.degree = 0
    · have ha' : a = 0 := (Finsupp.degree_eq_zero_iff a).mp hz
      have hEq : T a = fun z => b z * q.coeff a := by
        funext z; simp [T, MvPolynomial.eval_monomial, ha']
      rw [hEq, integral_mul_const, h0, zero_mul]
      exact ⟨hi.mul_const _, rfl⟩
    · have hJ : j = 1 := by
        have hj : (j : ℕ) < 2 := j.isLt
        apply Fin.ext
        change (j : ℕ) = 1
        omega
      have hd : a.degree = 1 := by
        have hj : (j : ℕ) < 2 := j.isLt
        omega
      obtain ⟨i, hi⟩ := (show a ∈ Set.range (fun i : Fin k => Finsupp.single i 1) by
        rw [Finsupp.range_single_one]; exact hd)
      have hEq : T a = fun z => (z i * b z) * q.coeff a := by
        funext z
        rw [← hi]
        dsimp only [T]
        rw [← MvPolynomial.C_mul_X_eq_monomial, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring
      rw [hEq, integral_mul_const, (h1 hJ i).2, zero_mul]
      exact ⟨(h1 hJ i).1.mul_const _, rfl⟩
  have heq (z : Vec k) : b z * MvPolynomial.eval (fun i => z i) q =
      ∑ a ∈ q.support, T a z := by
    have H := congrArg (MvPolynomial.eval (fun i => z i)) q.as_sum
    rw [map_sum] at H
    rw [H, Finset.mul_sum]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun a ha => (hT a ha).1)]
  exact Finset.sum_eq_zero (fun a ha => (hT a ha).2)

theorem cg_normalized_low_orthogonality {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k)
    (q : MvPolynomial (Fin k) ℝ) (hq : q.totalDegree < (j : ℕ)+1) :
    (∫ z, normAlloc η e u z * MvPolynomial.eval (fun i => z i) q ∂(gauss k)) = 0 := by
  let B := normAlloc η e u
  have hI := cg_bounded_alloc_integrable he.1 he.2.1
  have hBI : Integrable B (gauss k) :=
    (hI.sub (integrable_const _)).div_const _
  refine cg_poly_orthogonality_low j B hBI (cg_normalized_alloc_mean_zero j he) ?_ q hq
  intro hj i
  have he1 : e u ∈ errorAllocs 1 η k := hj ▸ he
  refine ⟨?_, cg_normalized_alloc_first_zero he1 i⟩
  have hI : Integrable (fun z : Vec k => z i) (gauss k) := by
    let L : Vec k →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) i
    exact L.integrable_comp IsGaussian.integrable_fun_id
  have hIe : Integrable (fun z : Vec k => z i * e u z) (gauss k) := by
    apply hI.mul_bdd he.1.aestronglyMeasurable (c := 1)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (he.2.1 x).1]
    exact (he.2.1 x).2
  have H (z : Vec k) : z i * B z =
      ((z i * e u z) - z i * η) / Real.sqrt (η*(1-η)) := by
    dsimp [B,normAlloc]
    rw [← mul_div_assoc, mul_sub]
  simp_rw [H]
  exact (hIe.sub (hI.mul_const _)).div_const _

theorem cg_normalized_memLp_two {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) :
    MemLp (normAlloc η e u) 2 (gauss k) := by
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hm : Measurable (normAlloc η e u) := (he.1.sub_const _).div_const _
  apply MemLp.of_bound hm.aestronglyMeasurable (1/c)
  filter_upwards [] with x
  change ‖(e u x - η)/c‖ ≤ 1/c
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hc.le]
  have hb := he.2.1 x
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩) hc.le

end CondGeoVerif


end CGSource12

-- CGChaosBoundary
section CGSource13

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

theorem cg_corrPair_zero {k : ℕ} :
    corrPair (0 : Matrix (Fin k) (Fin k) ℝ) = (gauss k).prod (gauss k) := by
  have H : sqrtGram (0 : Matrix (Fin k) (Fin k) ℝ) = 1 := by simp [sqrtGram, CFC.sqrt_one]
  simpa [corrPair,H,matVec,Prod.mk.eta] using (Measure.map_id (μ := (gauss k).prod (gauss k)))

theorem cg_corrPair_centered_independent {k : ℕ} (b c : Vec k → ℝ)
    (hb : Integrable b (gauss k)) (hc : Integrable c (gauss k))
    (hmean : (∫ x, b x ∂(gauss k)) = 0) :
    (∫ p, b p.1 * c p.2 ∂(corrPair (0 : Matrix (Fin k) (Fin k) ℝ))) = 0 := by
  rw [cg_corrPair_zero, integral_prod_mul, hmean, zero_mul]

theorem cg_corrPair_fst {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    (corrPair R).map Prod.fst = gauss k := by
  have hM : Measurable (fun p : Vec k × Vec k =>
      (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)) :=
    measurable_fst.prodMk (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd))
  unfold corrPair
  rw [Measure.map_map measurable_fst hM]
  change ((gauss k).prod (gauss k)).map Prod.fst = _
  simp

theorem cg_corrPair_snd {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (hR : IsContraction R) :
    (corrPair R).map Prod.snd = gauss k := by
  let V : Matrix (Fin k) (Fin k) ℝ := 1
  have hV : V ∈ stiefel k k := by change Vᵀ * V = 1; simp [V]
  let g (p : Vec k × Vec k) := matVec Rᵀ p.1 + matVec (sqrtGram R) p.2
  have hg : Measurable g :=
    ((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd)
  let s (x : Vec (k+k)) : Vec k × Vec k := (splitU x, splitZ x)
  have hs : Measurable s := cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
  have heq : g ∘ s = matVec (cgHiddenFrame R V)ᵀ := by
    funext x
    have H := cg_hiddenFrame_value R V x
    have H1 : matVec Vᵀ (splitZ x) = splitZ x := by simp [V,matVec]
    rw [H1] at H
    exact H
  unfold corrPair
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk hg)]
  change ((gauss k).prod (gauss k)).map g = _
  rw [← cg_gauss_split_blocks k k, Measure.map_map hg hs, heq,
    cg_gauss_frame_map (cg_hiddenFrame_stiefel hR hV)]

/-- Endpoint estimate for any correlation, including singular laws.
The interior improvement by the correlation norm requires chaos cancellation. -/
theorem cg_corrPair_cauchy {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (b c : Vec k → ℝ)
    (hb : MemLp b 2 (gauss k)) (hc : MemLp c 2 (gauss k)) :
    |∫ p, b p.1 * c p.2 ∂(corrPair R)| ≤
      Real.sqrt (∫ x, b x^2 ∂(gauss k)) * Real.sqrt (∫ x, c x^2 ∂(gauss k)) := by
  let Q := corrPair R
  let f (p : Vec k × Vec k) := b p.1
  let g (p : Vec k × Vec k) := c p.2
  have hfst : MeasurePreserving Prod.fst Q (gauss k) := ⟨measurable_fst, cg_corrPair_fst R⟩
  have hsnd : MeasurePreserving Prod.snd Q (gauss k) := ⟨measurable_snd, cg_corrPair_snd R hR⟩
  have hf : MemLp f 2 Q := hb.comp_measurePreserving hfst
  have hg : MemLp g 2 Q := hc.comp_measurePreserving hsnd
  have H := integral_mul_norm_le_Lp_mul_Lq (μ := Q) (f := f) (g := g) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have he1 : (∫ p, f p^2 ∂Q) = ∫ x, b x^2 ∂(gauss k) := by
    change (∫ p, b p.1^2 ∂Q) = _
    have hm : AEStronglyMeasurable (fun x => b x^2) (Q.map Prod.fst) :=
      hfst.map_eq.symm ▸ hb.integrable_sq.aestronglyMeasurable
    rw [← integral_map hfst.measurable.aemeasurable hm, hfst.map_eq]
  have he2 : (∫ p, g p^2 ∂Q) = ∫ x, c x^2 ∂(gauss k) := by
    change (∫ p, c p.2^2 ∂Q) = _
    have hm : AEStronglyMeasurable (fun x => c x^2) (Q.map Prod.snd) :=
      hsnd.map_eq.symm ▸ hc.integrable_sq.aestronglyMeasurable
    rw [← integral_map hsnd.measurable.aemeasurable hm, hsnd.map_eq]
  change |∫ p, f p * g p ∂Q| ≤ _
  calc
    _ ≤ ∫ p, ‖f p‖ * ‖g p‖ ∂Q := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (f := fun p => f p * g p) (μ := Q))
    _ ≤ _ := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow, he1, he2] using H

end CondGeoVerif


end CGSource13

-- CGFrameKernel
section CGSource14

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_normalized_abs_bound {k : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {e : Vec k → Vec k → ℝ} (j : Fin 2) {u : Vec k} (he : e u ∈ errorAllocs j η k) (z : Vec k) :
    |normAlloc η e u z| ≤ 1 / Real.sqrt (η*(1-η)) := by
  have hc : 0 < Real.sqrt (η*(1-η)) := by positivity
  unfold normAlloc
  rw [abs_div, abs_of_nonneg hc.le]
  have hb := he.2.1 z
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩) hc.le

theorem cg_hiddenErr_measurable {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (V : Matrix (Fin D) (Fin k) ℝ) :
    Measurable (hiddenErr e V) :=
  he.comp (cg_splitU_continuous.measurable.prodMk
    ((cg_matVec_continuous Vᵀ).measurable.comp cg_splitZ_continuous.measurable))

set_option maxHeartbeats 900000 in
theorem cg_hidden_kernel_equalities {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q PV PW : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (V W : Matrix (Fin D) (Fin k) ℝ)
    (hPV : IsLabelLaw (PV : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (hPW : IsLabelLaw (PW : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (hiddenErr e W)) :
    let a : ℝ := 1 - 2*η
    let Δ : Matrix (Fin D) (Fin k) ℝ → Vec (k+D) → ℝ := fun V' x =>
      sgn (f (splitU x)) * (1 - 2 * hiddenErr e V' x) - a * sgn (f (splitU x))
    let K := likKernel (Q : Measure (Vec (k+D) × Bool)) (PV : Measure (Vec (k+D) × Bool))
      (PW : Measure (Vec (k+D) × Bool))
    K = 1 + (∫ x, Δ V x * Δ W x ∂(gauss (k+D))) / (1 - a^2) ∧
    K = 1 + ∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k) ∧
    0 ≤ K := by
  intro a Δ K
  let c := Real.sqrt (η*(1-η))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c^2 = η*(1-η) := Real.sq_sqrt (by positivity)
  have heB (S : Matrix (Fin D) (Fin k) ℝ) (x : Vec (k+D)) :
      0 ≤ hiddenErr e S x ∧ hiddenErr e S x ≤ 1 :=
    (heE (splitU x)).2.1 _
  let bV (x : Vec (k+D)) := (hiddenErr e V x-η)/c
  let bW (x : Vec (k+D)) := (hiddenErr e W x-η)/c
  obtain ⟨hK,hK0⟩ := cg_native_label_kernel (Q : Measure (Vec (k+D) × Bool))
    (PV : Measure (Vec (k+D) × Bool)) (PW : Measure (Vec (k+D) × Bool))
    (fun x => f (splitU x)) (hf.comp cg_splitU_continuous.measurable)
    hη0 hη1 (hiddenErr e V) (hiddenErr e W) (cg_hiddenErr_measurable he V)
    (cg_hiddenErr_measurable he W) (heB V) (heB W) hQ hPV hPW
  change K = 1 + ∫ x, bV x * bW x ∂(gauss (k+D)) at hK
  refine ⟨?_,?_,hK0⟩
  · have hden : 1 - a^2 = 4*c^2 := by rw [hc2]; dsimp [a]; ring
    have H (x : Vec (k+D)) : Δ V x * Δ W x = (4*c^2) * (bV x * bW x) := by
      have hh : sgn (f (splitU x)) ^ 2 = 1 := by cases f (splitU x) <;> norm_num [sgn]
      have hΔ (S : Matrix (Fin D) (Fin k) ℝ) : Δ S x =
          -2 * sgn (f (splitU x)) * (hiddenErr e S x - η) := by dsimp [Δ,a]; ring
      rw [hΔ V, hΔ W]
      dsimp [bV,bW]
      calc
        _ = 4 * sgn (f (splitU x))^2 * ((hiddenErr e V x-η)*(hiddenErr e W x-η)) := by ring
        _ = _ := by rw [hh]; field_simp [hc.ne'] <;> ring
    simp_rw [H]
    rw [integral_const_mul, hden]
    have hn : (4*c^2 : ℝ) ≠ 0 := by positivity
    rw [mul_comm (4*c^2), mul_div_cancel_right₀ _ hn]
    exact hK
  · let G (p : Vec k × Vec D) :=
      normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)
    have hG : Measurable G := by
      exact ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
        ((cg_matVec_continuous Vᵀ).measurable.comp measurable_snd))).mul
        ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
          ((cg_matVec_continuous Wᵀ).measurable.comp measurable_snd)))
    have hGi : Integrable G ((gauss k).prod (gauss D)) := by
      apply Integrable.of_bound hG.aestronglyMeasurable ((1/c)*(1/c))
      filter_upwards [] with p
      change |normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _)
        (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _) (abs_nonneg _) (by positivity)
    have hs : Measurable (fun x : Vec (k+D) => (splitU x, splitZ x)) :=
      cg_splitU_continuous.measurable.prodMk cg_splitZ_continuous.measurable
    have H : (∫ x, bV x * bW x ∂(gauss (k+D))) = ∫ p, G p ∂((gauss k).prod (gauss D)) := by
      change (∫ x, G (splitU x, splitZ x) ∂(gauss (k+D))) = _
      rw [← integral_map hs.aemeasurable hG.aestronglyMeasurable, cg_gauss_split_blocks]
    rw [hK,H,integral_prod _ hGi]

end CondGeoVerif

end CGSource14

-- CGDensityProducts
section CGSource15

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace CondGeoVerif

theorem cg_lintegral_ofReal_finite_product {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] (f : I → X → ℝ)
    (hf : ∀ i, Measurable (f i)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B) :
    (∫⁻ x, ENNReal.ofReal (∏ i, f i (x i)) ∂Measure.pi μ) =
      ∏ i, (∫⁻ x, ENNReal.ofReal (f i x) ∂(μ i)) := by
  classical
  have hb' (i : I) : Integrable (f i) (μ i) := by
    apply Integrable.of_bound (hf i).aestronglyMeasurable B
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hb i x).1]
    exact (hb i x).2
  have hP : Integrable (fun x => ∏ i, f i (x i)) (Measure.pi μ) := by
    apply Integrable.of_bound (Finset.measurable_prod _ (fun i _ =>
      (hf i).comp (measurable_pi_apply i))).aestronglyMeasurable (B^Fintype.card I)
    filter_upwards [] with x
    have H : 0 ≤ ∏ i, f i (x i) := Finset.prod_nonneg (fun i _ => (hb i _).1)
    change ‖∏ i, f i (x i)‖ ≤ B ^ Fintype.card I
    rw [Real.norm_eq_abs,abs_of_nonneg H]
    calc
      _ ≤ ∏ _ : I, B := Finset.prod_le_prod (fun i _ => (hb i _).1) (fun i _ => (hb i _).2)
      _ = _ := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hP
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg (fun i _ => (hb i _).1)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => (hb i x).1))]
  exact Finset.prod_congr rfl (fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (hb' i) (Filter.Eventually.of_forall fun x => (hb i x).1))

theorem cg_pi_withDensity_real {X I : Type*} [MeasurableSpace X] [Fintype I]
    (Q P : Measure X) [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (L : X → ℝ) (hL : Measurable L) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, 0 ≤ L x ∧ L x ≤ B) (hP : P = Q.withDensity (fun x => ENNReal.ofReal (L x))) :
    Measure.pi (fun _ : I => P) =
      (Measure.pi (fun _ : I => Q)).withDensity (fun xs => ENNReal.ofReal (∏ i, L (xs i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [cg_lintegral_ofReal_finite_product (fun i => Q.restrict (s i)) (fun _ => L)
      (fun _ => hL) hB (fun _ => hb)]
  simp_rw [hP]
  exact Finset.prod_congr rfl (fun i _ => (withDensity_apply _ (hs i)).symm)

/-- A mixture of explicit densities has the integrated density. -/
theorem cg_bind_withDensity {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) (Q : Measure X) [SFinite ν] [SFinite Q]
    (f : U × X → ℝ≥0∞) (hf : Measurable f) :
    ν.bind (fun u => Q.withDensity (fun x => f (u,x))) =
      Q.withDensity (fun x => ∫⁻ u, f (u,x) ∂ν) := by
  have hme : Measurable (fun u => Q.withDensity (fun x => f (u,x))) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [withDensity_apply _ hS]
    exact hf.lintegral_prod_right' (ν := Q.restrict S)
  ext S hS
  rw [Measure.bind_apply hS hme.aemeasurable, withDensity_apply _ hS]
  simp_rw [withDensity_apply _ hS]
  exact lintegral_lintegral_swap (μ := ν) (ν := Q.restrict S) hf.aemeasurable

end CondGeoVerif

end CGSource15

-- CGDensityMixture
section CGSource16

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option maxHeartbeats 280000

namespace CondGeoVerif

section

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]

noncomputable def cgSampleDensity (g : U × X → ℝ) (n : ℕ) (u : U) (x : Fin n → X) : ℝ :=
  ∏ i, g (u,x i)

theorem cgSampleDensity_measurable (g : U × X → ℝ) (hm : Measurable g) (n : ℕ) :
    Measurable (fun p : U × (Fin n → X) => cgSampleDensity g n p.1 p.2) := by
  unfold cgSampleDensity
  exact Finset.measurable_prod _ (fun i _ =>
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem cgSampleDensity_bounded (g : U × X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) (u : U) (xs : Fin n → X) :
    0 ≤ cgSampleDensity g n u xs ∧ cgSampleDensity g n u xs ≤ B^n := by
  unfold cgSampleDensity
  refine ⟨Finset.prod_nonneg (fun i _ => (hb (u,xs i)).1), ?_⟩
  have H := Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin n => B)
    (fun i _ => (hb (u,xs i)).1) (fun i _ => (hb (u,xs i)).2)
  simpa using H

noncomputable def cgMixtureDensity (ν : Measure U) (g : U × X → ℝ) (n : ℕ) (x : Fin n → X) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (cgSampleDensity g n u x) ∂ν

theorem cgMixtureDensity_measurable (ν : Measure U) [SFinite ν]
    (g : U × X → ℝ) (hm : Measurable g) (n : ℕ) :
    Measurable (cgMixtureDensity ν g n) :=
  (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).lintegral_prod_left'

theorem cgMixtureDensity_bound (ν : Measure U) [IsProbabilityMeasure ν]
    (g : U × X → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (n : ℕ) (x : Fin n → X) : cgMixtureDensity ν g n x ≤ ENNReal.ofReal (B^n) := by
  calc
    _ ≤ ∫⁻ _ : U, ENNReal.ofReal (B^n) ∂ν :=
      lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (cgSampleDensity_bounded g hB hb n u x).2)
    _ = _ := by simp

theorem cg_sample_mixture_eq {P : U → Measure X} [∀ u, IsFiniteMeasure (P u)]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) (n : ℕ) :
    ν.bind (fun u => Measure.pi (fun _ : Fin n => P u)) =
      (Measure.pi (fun _ : Fin n => Q)).withDensity (cgMixtureDensity ν g n) := by
  have heq : (fun u => Measure.pi (fun _ : Fin n => P u)) =ᵐ[ν]
      (fun u => (Measure.pi (fun _ : Fin n => Q)).withDensity
        (fun x => ENNReal.ofReal (cgSampleDensity g n u x))) := by
    filter_upwards [hP] with u hu
    exact cg_pi_withDensity_real Q (P u) (fun x => g (u,x))
      (hm.comp (measurable_const.prodMk measurable_id)) hB (fun x => hb (u,x)) hu
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let F : U × (Fin n → X) → ℝ≥0∞ := fun z => ENNReal.ofReal (cgSampleDensity g n z.1 z.2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)
  calc
    _ = ν.bind (fun u => Qn.withDensity (fun x => F (u,x))) := Measure.bind_congr_right heq
    _ = _ := cg_bind_withDensity ν Qn F hF

/-- The nonnegative second moment of the mixture density is the moment of
two independent latent states and n independent observations. -/
theorem cg_sample_mixture_cross_moment (ν : Measure U) [IsProbabilityMeasure ν]
    (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) :
    (∫⁻ x, (cgMixtureDensity ν g n x)^2 ∂(Measure.pi (fun _ : Fin n => Q))) =
      ∫⁻ q, (∫⁻ x, ENNReal.ofReal (g (q.1,x)*g (q.2,x)) ∂Q)^n ∂(ν.prod ν) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let F (z : (Fin n → X) × (U × U)) := ENNReal.ofReal (cgSampleDensity g n z.2.1 z.1) *
    ENNReal.ofReal (cgSampleDensity g n z.2.2 z.1)
  have hF : Measurable F := by
    have H := ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)
    exact (H.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (H.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have he (xs : Fin n → X) : cgMixtureDensity ν g n xs ^2 =
      ∫⁻ q, F (xs,q) ∂(ν.prod ν) := by
    have hh : Measurable (fun u => ENNReal.ofReal (cgSampleDensity g n u xs)) :=
      (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).comp
        (measurable_id.prodMk measurable_const)
    rw [show (fun q => F (xs,q)) = fun q => ENNReal.ofReal (cgSampleDensity g n q.1 xs) *
        ENNReal.ofReal (cgSampleDensity g n q.2 xs) from rfl, lintegral_prod_mul hh.aemeasurable hh.aemeasurable]
    rw [pow_two]
    rfl
  change (∫⁻ x, (cgMixtureDensity ν g n x)^2 ∂Qn) = _
  rw [lintegral_congr he]
  have hswap := lintegral_lintegral_swap (μ := Qn) (ν := ν.prod ν)
    (f := fun xs q => F (xs,q)) (by exact hF.aemeasurable)
  rw [hswap]
  apply lintegral_congr
  intro q
  let d (x : X) := g (q.1,x)*g (q.2,x)
  have hd : Measurable d :=
    (hm.comp (measurable_const.prodMk measurable_id)).mul
      (hm.comp (measurable_const.prodMk measurable_id))
  have hdb (x : X) : 0 ≤ d x ∧ d x ≤ B*B := by
    exact ⟨mul_nonneg (hb (q.1,x)).1 (hb (q.2,x)).1,
      mul_le_mul (hb (q.1,x)).2 (hb (q.2,x)).2 (hb (q.2,x)).1 hB⟩
  have hh (xs : Fin n → X) : F (xs,q) = ENNReal.ofReal (∏ i, d (xs i)) := by
    unfold F cgSampleDensity d
    rw [Finset.prod_mul_distrib, ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => (hb _).1))]
  rw [lintegral_congr hh]
  rw [cg_lintegral_ofReal_finite_product (fun _ : Fin n => Q) (fun _ => d)
      (fun _ => hd) (mul_nonneg hB hB) (fun _ => hdb)]
  simp [d]

end

end CondGeoVerif

end CGSource16

-- CGTVChi
section CGSource17

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_density_real_bounded {X : Type*} [MeasurableSpace X] {Q : Measure X}
    [IsProbabilityMeasure Q] {L : X → ℝ≥0∞} (hL : Measurable L) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, L x ≤ ENNReal.ofReal B) :
    (∀ x, L x ≠ ⊤) ∧ (∀ x, 0 ≤ (L x).toReal ∧ (L x).toReal ≤ B) ∧
      Integrable (fun x => (L x).toReal) Q := by
  have ht (x : X) : L x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb x)
  have hc (x : X) : 0 ≤ (L x).toReal ∧ (L x).toReal ≤ B := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb x)
  have hi : Integrable (fun x => (L x).toReal) Q := by
    apply Integrable.of_bound (ENNReal.measurable_toReal.comp hL).aestronglyMeasurable B
    filter_upwards [] with x
    change ‖(L x).toReal‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (hc x).1]
    exact (hc x).2
  exact ⟨ht,hc,hi⟩

theorem cg_density_integral_mass {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {L : X → ℝ≥0∞} (hL : Measurable L)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, L x ≤ ENNReal.ofReal B) (hP : P = Q.withDensity L) :
    (∫ x, (L x).toReal ∂Q) = 1 := by
  obtain ⟨ht,hc,hi⟩ := cg_density_real_bounded (Q := Q) hL hB hb
  have H := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => (hc x).1)
  simp_rw [ENNReal.ofReal_toReal (ht _)] at H
  have hmass : (∫⁻ x, L x ∂Q) = 1 := by
    calc
      _ = Q.withDensity L univ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by rw [← hP, measure_univ]
  rw [hmass,← ENNReal.ofReal_one] at H
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun x => (hc x).1)) zero_le_one).mp H

set_option maxHeartbeats 1000000 in
theorem cg_tv_le_half_sqrt_chi {X : Type*} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {L : X → ℝ≥0∞} (hL : Measurable L)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, L x ≤ ENNReal.ofReal B) (hP : P = Q.withDensity L) :
    MarkovChainCLT.tvDist P Q ≤ (1/2) * Real.sqrt (chiSq P Q) := by
  obtain ⟨ht,hc,hi⟩ := cg_density_real_bounded (Q := Q) hL hB hb
  let l (x : X) := (L x).toReal
  let g (x : X) := l x - 1
  have hlm : Measurable l := ENNReal.measurable_toReal.comp hL
  have hmass : (∫ x, l x ∂Q) = 1 := cg_density_integral_mass Q P hL hB hb hP
  have hgi : Integrable g Q := hi.sub (integrable_const _)
  have hg0 : (∫ x, g x ∂Q) = 0 := by
    unfold g
    rw [integral_sub hi (integrable_const _), hmass]
    simp
  have hgsq : Integrable (fun x => g x^2) Q := by
    apply Integrable.of_bound ((hlm.sub_const _).pow_const 2).aestronglyMeasurable ((B+1)^2)
    filter_upwards [] with x
    change ‖g x^2‖ ≤ (B+1)^2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h := hc x
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) 2
  have hgLp : MemLp g 2 Q := (memLp_two_iff_integrable_sq hgi.aestronglyMeasurable).mpr hgsq
  have hlLp : MemLp l 2 Q := by
    apply MemLp.of_bound hlm.aestronglyMeasurable B
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hc x).1]
    exact (hc x).2
  have hRn : (fun x => (P.rnDeriv Q x).toReal) =ᵐ[Q] l := by
    rw [hP]
    exact (Measure.rnDeriv_withDensity Q hL).mono (fun x hx => congrArg ENNReal.toReal hx)
  have hchi : chiSq P Q = ∫ x, g x^2 ∂Q := by
    unfold chiSq
    have H := integral_congr_ae (hRn.mono fun x hx => congrArg (fun y : ℝ => y^2) hx)
    rw [H]
    have hpoint (x : X) : g x^2 = (l x^2 - 2*l x)+1 := by dsimp [g]; ring
    simp_rw [hpoint]
    have him : Integrable l Q := hi
    change (∫ x, l x^2 ∂Q) - 1 =
      ∫ x, (((fun y => l y^2) - (fun y => 2 * l y)) x + (fun _ => (1:ℝ)) x) ∂Q
    rw [integral_add (hlLp.integrable_sq.sub (him.const_mul 2)) (integrable_const 1)]
    change _ = (∫ x, l x^2 - 2*l x ∂Q) + _
    rw [integral_sub hlLp.integrable_sq (him.const_mul 2)]
    rw [integral_const_mul, hmass]
    simp
    ring
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := Q) (f := g) (g := fun _ => (1:ℝ))
    Real.HolderConjugate.two_two (by simpa using hgLp) (memLp_const 1)
  have hCS : (∫ x, |g x| ∂Q) ≤ Real.sqrt (∫ x, g x^2 ∂Q) := by
    simpa only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,sq_abs,
      ← Real.sqrt_eq_rpow, integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,Real.sqrt_one,one_pow]
      using hholder
  unfold MarkovChainCLT.tvDist
  apply csSup_le
  · exact ⟨0,∅,MeasurableSet.empty,by simp⟩
  rintro r ⟨A,hA,rfl⟩
  have hAden : (P A).toReal = ∫ x in A, l x ∂Q := by
    rw [hP, withDensity_apply _ hA]
    change (∫⁻ x, L x ∂(Q.restrict A)).toReal = ∫ x, l x ∂(Q.restrict A)
    exact (integral_toReal hL.aemeasurable
      (Filter.Eventually.of_forall fun x => (ht x).lt_top)).symm
  have hAg : (P A).toReal - (Q A).toReal = ∫ x in A, g x ∂Q := by
    unfold g
    have hil : Integrable l (Q.restrict A) := hi.restrict
    rw [hAden, integral_sub hil (integrable_const _), setIntegral_const]
    simp [Measure.real]
  have hAc : (∫ x in Aᶜ, g x ∂Q) = -(∫ x in A, g x ∂Q) := by
    have H := integral_add_compl hA hgi
    linarith
  have h1 : |∫ x in A, g x ∂Q| ≤ ∫ x in A, |g x| ∂Q := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f := g) (μ := Q.restrict A))
  have h2 : |∫ x in A, g x ∂Q| ≤ ∫ x in Aᶜ, |g x| ∂Q := by
    have H := norm_integral_le_integral_norm (f := g) (μ := Q.restrict Aᶜ)
    simpa only [Real.norm_eq_abs,hAc,abs_neg] using H
  have hh := integral_add_compl hA hgi.abs
  rw [hAg,hchi]
  linarith

end CondGeoVerif

end CGSource17

-- CGMixtureReal
section CGSource18

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 1500000 in
theorem cg_mixture_chi_real {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B) (n : ℕ) (Pn : Measure (Fin n → X))
    (hPn : Pn = (Measure.pi (fun _ : Fin n => Q)).withDensity (cgMixtureDensity ν g n)) :
    1 + chiSq Pn (Measure.pi (fun _ : Fin n => Q)) =
      ∫ q, (∫ x, g (q.1,x)*g (q.2,x) ∂Q)^n ∂(ν.prod ν) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let L := cgMixtureDensity ν g n
  let d (q : U × U) (x : X) := g (q.1,x)*g (q.2,x)
  let J (q : U × U) := ∫⁻ x, ENNReal.ofReal (d q x) ∂Q
  have hL : Measurable L := cgMixtureDensity_measurable ν g hm n
  have hLt (x : Fin n → X) : L x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cgMixtureDensity_bound ν g hB hb n x)
  have hd : Measurable (fun z : (U × U) × X => d z.1 z.2) :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hd0 (q : U × U) (x : X) : 0 ≤ d q x := mul_nonneg (hb _).1 (hb _).1
  have hdb (q : U × U) (x : X) : d q x ≤ B*B :=
    mul_le_mul (hb (q.1,x)).2 (hb (q.2,x)).2 (hb (q.2,x)).1 hB
  have hJ : Measurable J :=
    (ENNReal.measurable_ofReal.comp hd).lintegral_prod_right'
  have hJt (q : U × U) : J q ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (B*B)) ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal (B*B) ∂Q :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hdb q x))
      _ = _ := by simp
  have heq (q : U × U) : (J q).toReal = ∫ x, d q x ∂Q := by
    have hm' : AEMeasurable (fun x => ENNReal.ofReal (d q x)) Q :=
      (ENNReal.measurable_ofReal.comp
        (hd.comp (measurable_const.prodMk measurable_id))).aemeasurable
    calc
      _ = ∫ x, (ENNReal.ofReal (d q x)).toReal ∂Q :=
        (integral_toReal hm' (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => ENNReal.toReal_ofReal (hd0 q x))
  have hre : (fun x => (Pn.rnDeriv Qn x).toReal ^ 2) =ᵐ[Qn] fun x => (L x).toReal ^ 2 := by
    rw [hPn]
    exact (Measure.rnDeriv_withDensity Qn hL).mono (fun x hx => congrArg (fun y : ℝ≥0∞ => y.toReal^2) hx)
  change 1 + chiSq Pn Qn = ∫ q, (∫ x, d q x ∂Q)^n ∂(ν.prod ν)
  unfold chiSq
  rw [integral_congr_ae hre]
  rw [show 1 + ((∫ x, (L x).toReal ^ 2 ∂Qn) - 1) = (∫ x, (L x).toReal ^ 2 ∂Qn) by ring]
  have H := congrArg ENNReal.toReal (cg_sample_mixture_cross_moment ν Q g hm hB hb n)
  change (∫⁻ x, L x^2 ∂Qn).toReal = (∫⁻ q, J q^n ∂(ν.prod ν)).toReal at H
  rw [← integral_toReal (hL.pow_const 2).aemeasurable
      (Filter.Eventually.of_forall fun x => (ENNReal.pow_ne_top (hLt x)).lt_top),
    ← integral_toReal (hJ.pow_const n).aemeasurable
      (Filter.Eventually.of_forall fun q => (ENNReal.pow_ne_top (hJt q)).lt_top)] at H
  simp_rw [ENNReal.toReal_pow, heq] at H
  exact H

end CondGeoVerif
end CGSource18

-- CGExactMixture
section CGSource19

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_joint_hiddenErr {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) :
    Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => hiddenErr e p.1 p.2) := by
  refine he.comp ((cg_splitU_continuous.measurable.comp measurable_snd).prodMk ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable.comp (measurable_pi_iff.mpr ?_)
  intro i
  change Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) =>
    ∑ d : Fin D, p.1 d i * splitZ p.2 d)
  apply Finset.measurable_sum
  intro d hd
  have hm : Measurable (fun M : Matrix (Fin D) (Fin k) ℝ => M d i) := by
    change Measurable (fun M : Fin D → Fin k → ℝ => M d i)
    exact (measurable_pi_apply i).comp
      (measurable_pi_apply d : Measurable (fun M : Fin D → Fin k → ℝ => M d))
  have ha : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => p.1 d i) :=
    hm.comp measurable_fst
  have hb : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Vec (k+D) => splitZ p.2 d) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin D => ℝ) d).measurable.comp
      cg_splitZ_continuous.measurable).comp measurable_snd)
  exact ha.mul hb

theorem cg_joint_labelRatio {k D : ℕ} {e : Vec k → Vec k → ℝ}
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (h : Vec (k+D) → Bool) (hh : Measurable h) (η : ℝ) :
    Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × (Vec (k+D) × Bool) =>
      cgLabelRatio h η (hiddenErr e p.1) p.2) := by
  have H : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × (Vec (k+D) × Bool) =>
      hiddenErr e p.1 p.2.1) := (cg_joint_hiddenErr (D := D) he).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold cgLabelRatio
  apply Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
    (hh.comp (measurable_fst.comp measurable_snd)))
  · exact (measurable_const.sub H).div_const _
  · exact H.div_const _

set_option maxHeartbeats 1500000 in
theorem cg_mixture_probability {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (P : U → Measure X) [∀ u, IsProbabilityMeasure (P u)]
    (g : U × X → ℝ) (hm : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p, 0 ≤ g p ∧ g p ≤ B)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) (n : ℕ) :
    IsProbabilityMeasure (ν.bind (fun u => Measure.pi (fun _ : Fin n => P u))) := by
  let Qn := Measure.pi (fun _ : Fin n => Q)
  let d (u : U) := Qn.withDensity (fun x => ENNReal.ofReal (cgSampleDensity g n u x))
  have hd : Measurable d := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [d, withDensity_apply _ hS]
    exact (ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)).lintegral_prod_right'
  have heq : (fun u => Measure.pi (fun _ : Fin n => P u)) =ᵐ[ν] d := by
    filter_upwards [hP] with u hu
    exact cg_pi_withDensity_real Q (P u) (fun x => g (u,x))
      (hm.comp (measurable_const.prodMk measurable_id)) hB (fun x => hb (u,x)) hu
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (hd.aemeasurable.congr heq.symm)]
  calc
    _ = ∫⁻ _ : U, (1 : ℝ≥0∞) ∂ν := by simp
    _ = _ := by simp

theorem cg_kernel_measurable_ae {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [IsProbabilityMeasure ν] (Q : Measure X) [IsProbabilityMeasure Q]
    (P : U → Measure X) (g : U × X → ℝ) (hm : Measurable g)
    (hg : ∀ z, 0 ≤ g z)
    (hP : ∀ᵐ u ∂ν, P u = Q.withDensity (fun x => ENNReal.ofReal (g (u,x)))) :
    AEMeasurable (fun z : U × U => likKernel Q (P z.1) (P z.2)) (ν.prod ν) := by
  let G (z : (U × U) × X) := g (z.1.1,z.2)*g (z.1.2,z.2)
  have hG : Measurable G :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  apply (hG.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable.aemeasurable.congr
  have ha : ∀ᵐ z : U × U ∂(ν.prod ν), P z.1 = Q.withDensity
      (fun x => ENNReal.ofReal (g (z.1,x))) := Measure.quasiMeasurePreserving_fst.ae hP
  have hb : ∀ᵐ z : U × U ∂(ν.prod ν), P z.2 = Q.withDensity
      (fun x => ENNReal.ofReal (g (z.2,x))) := Measure.quasiMeasurePreserving_snd.ae hP
  filter_upwards [ha,hb] with z h1 h2
  unfold likKernel
  rw [h1,h2]
  apply integral_congr_ae
  have H (u : U) : Measurable (fun x => ENNReal.ofReal (g (u,x))) :=
    (ENNReal.measurable_ofReal.comp hm).comp (measurable_const.prodMk measurable_id)
  filter_upwards [Measure.rnDeriv_withDensity Q (H z.1), Measure.rnDeriv_withDensity Q (H z.2)]
    with x h1 h2
  change _ = _ * _
  rw [h1,h2,ENNReal.toReal_ofReal (hg _),ENNReal.toReal_ofReal (hg _)]

set_option maxHeartbeats 700000 in
theorem cg_eq_B_5_first_two {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : Matrix (Fin D) (Fin k) ℝ → ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : ∀ V ∈ stiefel D k,
      IsLabelLaw (PV V : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) (n : ℕ) :
    let Pn := frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
      (fun V => (PV V : Measure (Vec (k + D) × Bool))) n
    let Qn := Measure.pi (fun _ : Fin n => (Q : Measure (Vec (k + D) × Bool)))
    1 + chiSq Pn Qn = ∫ p, likKernel (Q : Measure (Vec (k + D) × Bool))
        (PV p.1 : Measure (Vec (k + D) × Bool)) (PV p.2 : Measure (Vec (k + D) × Bool)) ^ n
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) ∧
    MarkovChainCLT.tvDist Pn Qn ≤ (1 / 2) * Real.sqrt (chiSq Pn Qn) ∧
    AEMeasurable (fun a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
      likKernel (Q : Measure (Vec (k+D) × Bool)) (PV a.1 : Measure (Vec (k+D) × Bool)) (PV a.2 : Measure (Vec (k+D) × Bool)))
      ((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) := by
  intro Pn Qn
  let U := Matrix (Fin D) (Fin k) ℝ
  let X := Vec (k + D) × Bool
  let q : Measure X := Q
  let v : Measure U := ν
  let p (u : U) : Measure X := PV u
  letI : IsProbabilityMeasure q := Q.prop
  letI : IsProbabilityMeasure v := ν.prop
  letI (u : U) : IsProbabilityMeasure (p u) := (PV u).prop
  let h (x : Vec (k+D)) := f (splitU x)
  let g (z : U × X) := cgLabelRatio h η (hiddenErr e z.1) z.2
  let B : ℝ := 1/η + 1/(1-η)
  have heta : η < 1 := by linarith
  have hh : Measurable h := hf.comp cg_splitU_continuous.measurable
  have hm : Measurable g := cg_joint_labelRatio he h hh η
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have herr (u : U) (x : Vec (k+D)) : 0 ≤ hiddenErr e u x ∧ hiddenErr e u x ≤ 1 :=
    (heE (splitU x)).2.1 _
  have hb (z : U × X) : 0 ≤ g z ∧ g z ≤ B :=
    ⟨cg_labelRatio_nonneg hη0 heta (herr z.1) z.2,cg_labelRatio_le hη0 heta (herr z.1) z.2⟩
  have hs : ∀ᵐ u ∂v, u ∈ stiefel D k := ae_iff.mpr hν.1
  have hden (u : U) (hu : u ∈ stiefel D k) :
      p u = q.withDensity (fun x => ENNReal.ofReal (g (u,x))) :=
    cg_labelLaw_withDensity q (p u) h hh hη0 heta (hiddenErr e u)
      (cg_hiddenErr_measurable he u) (herr u) hQ (hPV u hu)
  have hae : ∀ᵐ u ∂v, p u = q.withDensity (fun x => ENNReal.ofReal (g (u,x))) :=
    hs.mono hden
  letI : IsProbabilityMeasure Pn := cg_mixture_probability v q p g hm hB hb hae n
  letI : IsProbabilityMeasure Qn := by dsimp [Qn]; infer_instance
  have hPn : Pn = Qn.withDensity (cgMixtureDensity v g n) :=
    cg_sample_mixture_eq v q g hm hB hb hae n
  refine ⟨?_, cg_tv_le_half_sqrt_chi Qn Pn (cgMixtureDensity_measurable v g hm n)
    (pow_nonneg hB _) (cgMixtureDensity_bound v g hB hb n) hPn,
      cg_kernel_measurable_ae v q p g hm (fun z => (hb z).1) hae⟩
  calc
    _ = ∫ a, (∫ x, g (a.1,x)*g (a.2,x) ∂q)^n ∂(v.prod v) :=
      cg_mixture_chi_real v q g hm hB hb n Pn hPn
    _ = _ := by
      apply integral_congr_ae
      have hleft : ∀ᵐ a : U × U ∂(v.prod v), a.1 ∈ stiefel D k :=
        Measure.quasiMeasurePreserving_fst.ae hs
      have hright : ∀ᵐ a : U × U ∂(v.prod v), a.2 ∈ stiefel D k :=
        Measure.quasiMeasurePreserving_snd.ae hs
      filter_upwards [hleft,hright] with a ha hb
      congr 1
      unfold likKernel
      apply integral_congr_ae
      have h1 := cg_labelLaw_rnDeriv q (p a.1) h hh hη0 heta (hiddenErr e a.1)
        (cg_hiddenErr_measurable he a.1) (herr a.1) hQ (hPV _ ha)
      have h2 := cg_labelLaw_rnDeriv q (p a.2) h hh hη0 heta (hiddenErr e a.2)
        (cg_hiddenErr_measurable he a.2) (herr a.2) hQ (hPV _ hb)
      filter_upwards [h1,h2] with x hx hy
      exact (congrArg₂ (· * ·) hx hy).symm

end CondGeoVerif
end CGSource19

-- CGFrameMoments
section CGSource20

open Set MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace CondGeoVerif

private noncomputable def cgRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    StrongDual ℝ (Vec n) :=
  innerSL ℝ (WithLp.toLp 2 (M i))

private theorem cgRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : Vec n) : cgRow M i x = matVec M x i := by
  rw [cgRow, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [matVec, Matrix.mulVec, dotProduct, mul_comm]

private theorem cgRow_integrable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Integrable (fun x : Vec n => (matVec M x i)^2) (gauss n) := by
  simp_rw [← cgRow_apply]
  have h : MemLp (cgRow M i) 2 (gauss n) :=
    (IsGaussian.memLp_two_id (μ := gauss n)).continuousLinearMap_comp (cgRow M i)
  exact h.integrable_sq

private theorem cgRow_square {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∫ x, (matVec M x i)^2 ∂(gauss n)) = ∑ j, M i j ^ 2 := by
  simp_rw [← cgRow_apply]
  have h := variance_dual_stdGaussian (cgRow M i)
  rw [variance_eq_integral (cgRow M i).continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero, cgRow, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] using h

theorem cg_matVec_integrable_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun x => ‖matVec M x‖ ^ 2) (gauss n) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => cgRow_integrable M i)

theorem cg_matVec_mean_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∫ x, ‖matVec M x‖ ^ 2 ∂(gauss n)) = frob M ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => cgRow_integrable M i)]
  simp_rw [cgRow_square]
  rw [frob, Real.sq_sqrt (by positivity)]

theorem cg_frob_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frob Mᵀ = frob M := by
  unfold frob
  congr 1
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (f := fun (i : Fin n) (j : Fin m) => M j i ^ 2))

theorem cg_matVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matVec M x - matVec N x = matVec (M - N) x := by
  unfold matVec
  rw [Matrix.sub_mulVec]
  rfl

theorem cg_frame_tail {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) {r : ℝ≥0}
    (hr : 0 < r) :
    gauss d {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ≤
      ENNReal.ofReal (frob (W - W') ^ 2 / (r : ℝ) ^ 2) := by
  let M := (W - W')ᵀ
  let g : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖matVec M x‖ ^ 2)
  have hg : Measurable g := by
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((cg_matVec_continuous M).norm.pow 2).measurable)
  have hpos : 0 < (r : ℝ) ^ 2 := by positivity
  have ht : {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ⊆
      {x | ENNReal.ofReal ((r : ℝ)^2) ≤ g x} := by
    intro x hx
    change (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x) at hx
    rw [edist_dist, dist_eq_norm, cg_matVec_sub, ← Matrix.transpose_sub] at hx
    change (r : ℝ≥0∞) < ENNReal.ofReal ‖matVec M x‖ at hx
    have hh : (r : ℝ) < ‖matVec M x‖ := by
      by_contra! h
      have hh' := ENNReal.ofReal_le_ofReal h
      exact hx.not_ge (by simpa using hh')
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r.2 hh.le 2)
  refine (measure_mono ht).trans ?_
  refine (meas_ge_le_lintegral_div hg.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans_eq ?_
  change ((∫⁻ x, ENNReal.ofReal (‖matVec M x‖ ^ 2) ∂(gauss d)) /
      ENNReal.ofReal ((r : ℝ) ^ 2)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (cg_matVec_integrable_norm_sq M)
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖matVec M x‖),
      cg_matVec_mean_norm_sq, cg_frob_transpose, ENNReal.ofReal_div_of_pos hpos]

end CondGeoVerif

end CGSource20

-- CGVolumetricNet
section CGSource21

open MeasureTheory Set Metric
open scoped ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A finite collection of r-separated centers in a bounded ball has a
dimension-proportional logarithmic size bound, by disjoint smaller balls. -/
theorem cg_card_separated_ball (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) :
    (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let c : ℝ≥0∞ := (volume : Measure E) (ball 0 1)
  have hc : 0 < c := measure_ball_pos volume _ (by norm_num)
  have hc' : c ≠ ∞ := measure_ball_ne_top
  have hb (x : E) {a : ℝ} (ha : 0 < a) :
      (volume : Measure E) (ball x a) = ENNReal.ofReal (a ^ d) * c :=
    Measure.addHaar_ball_of_pos volume x ha
  have hd : Set.PairwiseDisjoint (↑s : Set E) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : E) (R+r) := by
    intro y hy
    simp only [mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨x, hx, hdist⟩ := hy
    have H := dist_triangle y x (0 : E)
    simp only [dist_zero_right] at H ⊢
    linarith [hs x hx, (show dist y (0 : E) = ‖y‖ from dist_zero_right y)]
  have heq : (volume : Measure E) (⋃ x ∈ s, ball x r) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (r ^ d) * c) := by
    rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
    simp_rw [hb _ hr]
    simp
  have hle := measure_mono (μ := (volume : Measure E)) hsub
  rw [heq, hb 0 (by linarith)] at hle
  have ht := ENNReal.toReal_mono (b := ENNReal.ofReal ((R+r)^d) * c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ r^d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (R+r)^d by positivity)] at ht
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc'
  have hu : (s.card : ℝ) * r^d ≤ (R+r)^d := by
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht hcR
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr hu

/-- An internal finite net of a bounded set, with a volumetric size bound. -/
theorem cg_internal_net_of_bounded {A : Set E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ 2*r) ∧
      (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  classical
  let Ok (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y
  let B : ℝ := ((R+r)/r) ^ Module.finrank ℝ E
  let P (n : ℕ) := ∃ s : Finset E, Ok s ∧ s.card = n
  have hsize {s : Finset E} (hs : Ok s) : (s.card : ℝ) ≤ B :=
    cg_card_separated_ball s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hsizeNat {s : Finset E} (hs : Ok s) : s.card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hsize hs).trans (Nat.le_ceil B)
  have hzero : P 0 := ⟨∅, by simp [Ok], by simp⟩
  let N := Nat.findGreatest P ⌈B⌉₊
  obtain ⟨s, hs, hcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s, hs.1, ?_, hsize hs⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun H => (by linarith [h x H, dist_self x] : False)
  let t := insert x s
  have ht : Ok t := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hh : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      exact hh.elim (fun h => h ▸ hx) (fun hn => hs.1 hn)
    · intro y hy z hz hyz
      have hay : y = x ∨ y ∈ s := Finset.mem_insert.mp hy
      have haz : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      rcases hay with hyx | hys
      · rcases haz with hzx | hzs
        · exact (hyz (hyx.trans hzx.symm)).elim
        · rw [hyx]; exact (h z hzs).le
      · rcases haz with hzx | hzs
        · rw [hzx, dist_comm]; exact (h y hys).le
        · exact hs.2 y hys z hzs hyz
  have htc : t.card = N + 1 := by rw [show t = insert x s from rfl, Finset.card_insert_of_notMem hxs, hcard]
  have hmax := Nat.le_findGreatest (hsizeNat ht) (show P t.card from ⟨t, ht, rfl⟩)
  change t.card ≤ N at hmax
  omega

end

end CGSource21

-- CGFrameNet
section CGSource22

open Set Metric ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

private noncomputable def cgVecMat {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin k) :=
  WithLp.toLp 2 (fun p => W p.1 p.2)

private theorem cg_vecMat_norm {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖cgVecMat W‖ = frob W := by
  rw [EuclideanSpace.norm_eq, frob]
  congr 1
  simpa only [cgVecMat, Finset.univ_product_univ, Finset.sum_product,
    Real.norm_eq_abs, sq_abs] using
    (Finset.sum_product (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin k)))
      (f := fun p : Fin d × Fin k => W p.1 p.2 ^ 2))

private theorem cg_vecMat_dist {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) :
    dist (cgVecMat W) (cgVecMat W') = frob (W-W') := by
  rw [dist_eq_norm, ← cg_vecMat_norm]
  rfl

theorem cg_stiefel_frob {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : frob W = Real.sqrt k := by
  have hh : Wᵀ * W = 1 := hW
  have hcol (j : Fin k) : ∑ i : Fin d, W i j ^ 2 = 1 := by
    have H := congrFun (congrFun hh j) j
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two] at H ⊢
    exact H
  unfold frob
  congr 1
  rw [Finset.sum_comm]
  simp [hcol]

/-- At fixed feature count, the logarithm of the number of frame candidates
grows at most linearly with ambient dimension. -/
theorem cg_stiefel_finite_net (d k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Net : Finset (Matrix (Fin d) (Fin k) ℝ), (↑Net : Set _) ⊆ stiefel d k ∧
      (∀ W ∈ stiefel d k, ∃ V ∈ Net, frob (W-V) ≤ ρ) ∧
      (Net.card : ℝ) ≤ ((Real.sqrt k + ρ/2)/(ρ/2)) ^ (d*k) := by
  classical
  let A := cgVecMat '' stiefel d k
  have hA (z : EuclideanSpace ℝ (Fin d × Fin k)) (hz : z ∈ A) :
      ‖z‖ ≤ Real.sqrt k := by
    rcases hz with ⟨W, hW, rfl⟩
    rw [cg_vecMat_norm, cg_stiefel_frob hW]
  obtain ⟨S, hS, hnet, hc⟩ := cg_internal_net_of_bounded
    (A := A) (Real.sqrt_nonneg k) (show 0 < ρ/2 by linarith) hA
  let decode (z : EuclideanSpace ℝ (Fin d × Fin k)) : Matrix (Fin d) (Fin k) ℝ :=
    fun i j => z (i,j)
  have he (z : EuclideanSpace ℝ (Fin d × Fin k)) : cgVecMat (decode z) = z := by
    ext p; rfl
  have hd (W : Matrix (Fin d) (Fin k) ℝ) : decode (cgVecMat W) = W := by
    ext i j; rfl
  refine ⟨S.image decode, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨W, hW, rfl⟩ := hS hz
    simpa [hd] using hW
  · intro W hW
    obtain ⟨z, hz, hzdist⟩ := hnet (cgVecMat W) ⟨W,hW,rfl⟩
    refine ⟨decode z, Finset.mem_image.mpr ⟨z,hz,rfl⟩, ?_⟩
    rw [← cg_vecMat_dist, he]
    linarith
  · have hcard := (show ((S.image decode).card : ℝ) ≤ (S.card : ℝ) by exact_mod_cast Finset.card_image_le)
    refine hcard.trans ?_
    simpa [finrank_euclideanSpace] using hc

end CondGeoVerif

end CGSource22

-- CGHaarGaussian
section CGSource23

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_gauss_norm_sq_integrable (D : ℕ) :
    Integrable (fun z : Vec D => ‖z‖ ^ 2) (gauss D) := by
  simpa [matVec] using cg_matVec_integrable_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)

theorem cg_gauss_norm_sq_mean (D : ℕ) :
    (∫ z : Vec D, ‖z‖ ^ 2 ∂(gauss D)) = D := by
  have H := cg_matVec_mean_norm_sq (1 : Matrix (Fin D) (Fin D) ℝ)
  have hc : (1 : Matrix (Fin D) (Fin D) ℝ) ∈ ProjLikeRetr.Stiefel.stiefel D D := by
    change (1 : Matrix (Fin D) (Fin D) ℝ)ᵀ * 1 = 1
    simp
  simpa [matVec,cg_stiefel_frob hc,Real.sq_sqrt] using H

theorem cg_unit_inner_gaussian {D : ℕ} (u : Vec D) (hu : ‖u‖ = 1) :
    (gauss D).map (fun z => ⟪u,z⟫) = gaussianReal 0 1 := by
  let L : StrongDual ℝ (Vec D) := innerSL ℝ u
  change (stdGaussian (Vec D)).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  dsimp [L]
  simp [innerSL_apply_norm,hu]

/-- Jensen for the positive exponential in lower-integral form, even when the
right-hand side is infinite. -/
theorem cg_exp_jensen_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  let G (x : X) := Real.exp (f x)
  by_cases hh : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) = ⊤
  · rw [show (fun x => ENNReal.ofReal (Real.exp (f x))) =
      (fun x => ENNReal.ofReal (G x)) from rfl,hh]
    exact le_top
  · have hm : Measurable G := Real.continuous_exp.measurable.comp hf
    have hG : Integrable G μ := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm G).mpr (by
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, G] at *
      exact lt_top_iff_ne_top.mpr hh)⟩
    have H := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun x => mem_univ (f x)) hi hG
    change ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal H

set_option maxHeartbeats 800000 in
theorem cg_gaussian_exp_square {a : ℝ} (ha : a < 1/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*x^2)) ∂(gaussianReal 0 1)) =
      ENNReal.ofReal ((1-2*a)^ (-(1/2 : ℝ))) := by
  let b := 1/2-a
  have hb : 0 < b := sub_pos.mpr ha
  have hc : 0 < 1-2*a := by linarith
  let C := (Real.sqrt (2*Real.pi))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcalc (x : ℝ) :
      gaussianPDFReal 0 1 x * Real.exp (a*x^2) = C * Real.exp (-b*x^2) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    ring
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, gaussianPDF]
  simp_rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),hcalc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul C)
        (Filter.Eventually.of_forall fun x => mul_nonneg hC (Real.exp_pos _).le),
      integral_const_mul, integral_gaussian]
  congr 1
  dsimp [C]
  rw [mul_comm, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  have he : (Real.pi / b) / (2 * Real.pi) = (1-2*a)⁻¹ := by
    field_simp [Real.pi_pos.ne',hb.ne',hc.ne']
    dsimp [b]
    ring
  rw [he, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hc.le]

end CondGeoVerif

end CGSource23

-- CGHaarRotation
section CGSource24

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace CondGeoVerif

theorem cg_unit_rotation {D : ℕ} (u v : Vec D) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ∃ R : Vec D ≃ₗᵢ[ℝ] Vec D, R u = v := by
  by_cases hn : u+v = 0
  · exact ⟨LinearIsometryEquiv.neg ℝ, (neg_eq_of_add_eq_zero_right hn)⟩
  let R := (ℝ ∙ (u+v)).reflection
  have hh : 2 * ⟪u+v,u⟫ = ‖u+v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left,inner_add_right,real_inner_comm v u]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu,hv]
    ring
  have hn' : 0 < ‖u+v‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  have hs : 2 * (⟪u+v,u⟫ / ‖u+v‖^2) = 1 := by
    rw [← mul_div_assoc,hh,div_self hn'.ne']
  refine ⟨R,?_⟩
  dsimp only [R]
  rw [Submodule.reflection_singleton_apply]
  have hTwo (x : Vec D) : (2:ℕ) • x = (2:ℝ) • x := by simp [two_nsmul,two_smul]
  rw [hTwo, smul_smul, RCLike.ofReal_real_eq_id, id_eq, hs, one_smul]
  abel

theorem cg_matrix_rotation {D : ℕ} (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin D) ℝ, ∀ z, matVec O z = R z := by
  let O : Matrix (Fin D) (Fin D) ℝ := Matrix.toEuclideanLin.symm R.toLinearEquiv.toLinearMap
  have hL : O.toEuclideanLin = R.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hm (x : Vec D) : matVec O x = R x := by
    calc
      _ = O.toEuclideanLin x := (Matrix.toEuclideanLin_apply O x).symm
      _ = _ := by rw [hL]; rfl
  refine ⟨O,?_,hm⟩
  rw [Matrix.mem_orthogonalGroup_iff']
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  change matVec (Oᵀ*O) z = matVec (1 : Matrix (Fin D) (Fin D) ℝ) z
  rw [← cg_matVec_mul]
  have h1 : matVec (1 : Matrix (Fin D) (Fin D) ℝ) z = z := by simp [matVec]
  rw [h1]
  apply ext_inner_left ℝ
  intro x
  rw [← cg_matVec_adjoint O x (matVec O z), hm,hm,R.inner_map_map]

noncomputable def cgFrameColumn {D k : ℕ} (V : Matrix (Fin D) (Fin k) ℝ) (j : Fin k) : Vec D :=
  WithLp.toLp 2 (fun i => V i j)

theorem cg_frameColumn_measurable {D k : ℕ} (j : Fin k) :
    Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr (fun i => (measurable_pi_apply j).comp (measurable_pi_apply i)))

theorem cg_frameColumn_norm {D k : ℕ} {V : Matrix (Fin D) (Fin k) ℝ}
    (hV : V ∈ stiefel D k) (j : Fin k) : ‖cgFrameColumn V j‖ = 1 := by
  have H : Vᵀ*V = 1 := hV
  have H' := congrFun (congrFun H j) j
  have hs : ‖cgFrameColumn V j‖^2 = (1:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [cgFrameColumn,Matrix.mul_apply,pow_two] using H'
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs

theorem cg_frameColumn_invariant {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) (R : Vec D ≃ₗᵢ[ℝ] Vec D) :
    (ν.map (fun W => cgFrameColumn W j)).map R = ν.map (fun W => cgFrameColumn W j) := by
  obtain ⟨O,hO,hEq⟩ := cg_matrix_rotation R
  let L (W : Matrix (Fin D) (Fin k) ℝ) := O*W
  have hL : Measurable L := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro l
    change Measurable (fun W : Matrix (Fin D) (Fin k) ℝ => ∑ p, O i p * W p l)
    exact Finset.measurable_sum _ fun p _ =>
      measurable_const.mul ((measurable_pi_apply l : Measurable (fun y : Fin k → ℝ => y l)).comp
        (measurable_pi_apply p : Measurable (fun W : Fin D → Fin k → ℝ => W p)))
  rw [Measure.map_map R.continuous.measurable (cg_frameColumn_measurable j)]
  have he : (R ∘ (fun W => cgFrameColumn W j)) = (fun W => cgFrameColumn W j) ∘ L := by
    funext W
    change R (cgFrameColumn W j) = cgFrameColumn (O*W) j
    rw [← hEq]
    rfl
  rw [he, ← Measure.map_map (cg_frameColumn_measurable j) hL, hν.2 O hO]

end CondGeoVerif

end CGSource24

-- CGHaarScalarExp
section CGSource25

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 900000

namespace CondGeoVerif

theorem cg_radial_exp {D : ℕ} (ν : Measure (Vec D))
    (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (u : Vec D) (hu : ‖u‖ = 1) (a : ℝ) (z : Vec D) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖z‖^2 * ⟪u,x⟫^2)) ∂ν) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2)) ∂ν := by
  by_cases hz : z = 0
  · simp [hz]
  let v := ‖z‖⁻¹ • z
  have hn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  obtain ⟨R,hR⟩ := cg_unit_rotation u v hu hv
  have hscale : z = ‖z‖ • R u := by
    rw [hR]
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  let T (x : Vec D) := ENNReal.ofReal (Real.exp (a * ⟪z,x⟫^2))
  have hT : Measurable T := by dsimp [T]; fun_prop
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2)) = T (R x) := by
    dsimp [T]
    have hi : ⟪z,R x⟫ = ‖z‖ * ⟪u,x⟫ := by
      conv_lhs => rw [hscale,real_inner_smul_left,R.inner_map_map]
    rw [hi]
    congr 2
    ring
  simp_rw [he]
  change (∫⁻ x, T (R x) ∂ν) = ∫⁻ x, T x ∂ν
  rw [← lintegral_map hT R.continuous.measurable,hν]

/-- On a rotationally invariant unit sphere, a squared linear projection has
a Gaussian upper bound on its positive exponential moment. -/
theorem cg_spherical_exp {D : ℕ} (hD : 0 < D) (ν : Measure (Vec D))
    [IsProbabilityMeasure ν] (hν : ∀ R : Vec D ≃ₗᵢ[ℝ] Vec D, ν.map R = ν)
    (hSphere : ∀ᵐ x ∂ν, ‖x‖ = 1) (u : Vec D) (hu : ‖u‖ = 1)
    (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * ⟪u,x⟫^2)) ∂ν) ≤
      ENNReal.ofReal ((1 - 2*t/(D : ℝ)) ^ (-(1/2:ℝ))) := by
  let a := t/(D : ℝ)
  let μ := gauss D
  let f (x z : Vec D) := ENNReal.ofReal (Real.exp (a*‖z‖^2*⟪u,x⟫^2))
  let g (z x : Vec D) := ENNReal.ofReal (Real.exp (a*⟪z,x⟫^2))
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ha : a < 1/2 := (div_lt_iff₀ hD').mpr (by linarith)
  have he (x : Vec D) : ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2)) ≤ ∫⁻ z, f x z ∂μ := by
    let j (z : Vec D) := (a*⟪u,x⟫^2) * ‖z‖^2
    have hm : Measurable j := by dsimp [j]; fun_prop
    have hi : Integrable j μ := (cg_gauss_norm_sq_integrable D).const_mul _
    have hj : (∫ z, j z ∂μ) = t*⟪u,x⟫^2 := by
      unfold j μ
      rw [integral_const_mul, cg_gauss_norm_sq_mean]
      dsimp [a]
      field_simp
    have H := cg_exp_jensen_lintegral hm hi
    rw [hj] at H
    exact H.trans_eq (lintegral_congr (fun z => by dsimp [j,f]; congr 2; ring))
  have hf : Measurable (Function.uncurry f) := by dsimp [f, Function.uncurry]; fun_prop
  have hg : Measurable (Function.uncurry g) := by dsimp [g, Function.uncurry]; fun_prop
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, f x z ∂μ ∂ν := lintegral_mono he
    _ = ∫⁻ z, ∫⁻ x, f x z ∂ν ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ z, ∫⁻ x, g z x ∂ν ∂μ := lintegral_congr (fun z => cg_radial_exp ν hν u hu a z)
    _ = ∫⁻ x, ∫⁻ z, g z x ∂μ ∂ν := lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ _ : Vec D, ENNReal.ofReal ((1-2*a)^ (-(1/2:ℝ))) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hSphere] with x hx
      have hh : Measurable (fun z : Vec D => ⟪x,z⟫) := by fun_prop
      have hF : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (a*z^2))) := by fun_prop
      dsimp only [g,μ]
      simp_rw [real_inner_comm x]
      rw [← lintegral_map hF hh, cg_unit_inner_gaussian x hx, cg_gaussian_exp_square ha]
    _ = _ := by
      simp only [lintegral_const, measure_univ, mul_one]
      congr 2
      dsimp [a]
      ring

end CondGeoVerif

end CGSource25

-- CGHaarAverage
section CGSource26

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal NNReal RealInnerProductSpace Matrix
set_option maxHeartbeats 850000

namespace CondGeoVerif

theorem cg_frame_entry_inner {D k : ℕ} (V W : Matrix (Fin D) (Fin k) ℝ) (i j : Fin k) :
    (Vᵀ*W) i j = ⟪cgFrameColumn V i,cgFrameColumn W j⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [cgFrameColumn,Matrix.mul_apply,dotProduct,mul_comm]

theorem cg_frameColumn_sphere {D k : ℕ} (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw ν) (j : Fin k) :
    ∀ᵐ x ∂(ν.map (fun W => cgFrameColumn W j)), ‖x‖ = 1 := by
  apply ae_iff.mpr
  have hS : MeasurableSet {a : Vec D | ¬‖a‖ = 1} :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl
  rw [Measure.map_apply (cg_frameColumn_measurable j) hS]
  refine measure_mono_null ?_ hν.1
  intro W hW hw
  exact hW (cg_frameColumn_norm hw j)

theorem cg_stiefel_entry_exp {D k : ℕ} (hD : 0 < D)
    (ν : Measure (Matrix (Fin D) (Fin k) ℝ)) [IsProbabilityMeasure ν]
    (hν : IsRotInvStiefelLaw ν) (i j : Fin k) (t : ℝ) (ht : t < (D : ℝ)/2) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (t*((p.1ᵀ*p.2) i j)^2)) ∂(ν.prod ν)) ≤
      ENNReal.ofReal ((1 - 2*t/(D:ℝ))^(-(1/2:ℝ))) := by
  let M := ν.map (fun W => cgFrameColumn W j)
  letI : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map (cg_frameColumn_measurable j).aemeasurable
  let B : ℝ≥0∞ := ENNReal.ofReal ((1-2*t/(D:ℝ))^(-(1/2:ℝ)))
  let f (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    ENNReal.ofReal (Real.exp (t*⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫^2))
  have hmI : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
      ⟪cgFrameColumn p.1 i,cgFrameColumn p.2 j⟫) :=
    continuous_inner.measurable.comp (((cg_frameColumn_measurable i).comp measurable_fst).prodMk
      ((cg_frameColumn_measurable j).comp measurable_snd))
  have hm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hmI.pow_const 2)))
  have htS : ∀ᵐ V ∂ν, V ∈ stiefel D k := ae_iff.mpr hν.1
  have H (V : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) :
      (∫⁻ W, f (V,W) ∂ν) ≤ B := by
    let u := cgFrameColumn V i
    have hu : ‖u‖=1 := cg_frameColumn_norm hV i
    have hm' : Measurable (fun x : Vec D => ENNReal.ofReal (Real.exp (t*⟪u,x⟫^2))) := by fun_prop
    have H := cg_spherical_exp hD M (cg_frameColumn_invariant ν hν j)
      (cg_frameColumn_sphere ν hν j) u hu t ht
    rw [← lintegral_map hm' (cg_frameColumn_measurable j)]
    exact H
  simp_rw [cg_frame_entry_inner]
  change ∫⁻ p, f p ∂(ν.prod ν) ≤ B
  rw [lintegral_prod _ hm.aemeasurable]
  have hbound : ∀ᵐ V ∂ν, (∫⁻ W, f (V,W) ∂ν) ≤ (fun _ => B) V :=
    htS.mono (fun V hV => H V hV)
  exact (lintegral_mono_ae hbound).trans_eq (by simp)

theorem cg_finite_exp_sum_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {N : ℝ} (hN : 0 < N) (hc : (Fintype.card I : ℝ) = N) {B : ℝ≥0∞}
    (hE : ∀ i, (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, X i x)) ∂μ) ≤ B := by
  let c := 1/N
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have hcN : c*N=1 := by dsimp[c]; field_simp
  have hweight : (∑ _ : I, c) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,mul_comm,hcN]
  have hpoint (x : Ω) : Real.exp (∑ i, X i x) ≤ ∑ i, c * Real.exp (N*X i x) := by
    have H := convexOn_exp.map_sum_le (t := (Finset.univ : Finset I))
      (w := fun _ => c) (p := fun i => N * X i x) (fun _ _ => hcp) hweight (fun _ _ => mem_univ _)
    simp only [smul_eq_mul] at H
    simpa only [← mul_assoc,hcN,one_mul] using H
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, c * Real.exp (N*X i x)) ∂μ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hpoint x))
    _ = ∑ i, ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (Real.exp (N * X i x)) ∂μ) := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hcp (Real.exp_pos _).le),
        ENNReal.ofReal_mul hcp]
      have hm (i : I) : Measurable (fun x => ENNReal.ofReal (Real.exp (N * X i x))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hX i)))
      have hm' (i : I) : Measurable (fun x => ENNReal.ofReal c * ENNReal.ofReal (Real.exp (N * X i x))) :=
        measurable_const.mul (hm i)
      rw [lintegral_finsetSum (Finset.univ : Finset I) (fun i _ => hm' i)]
      exact Finset.sum_congr rfl (fun i _ => lintegral_const_mul _ (hm i))
    _ ≤ ∑ _ : I, ENNReal.ofReal c * B :=
      Finset.sum_le_sum (fun i _ => by gcongr; exact hE i)
    _ = B := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),hc,mul_comm N c,hcN,ENNReal.ofReal_one,one_mul]

end CondGeoVerif

end CGSource26

-- CGExactHaar
section CGSource27

open MeasureTheory
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

/-- **Lemma B.4 (Haar-frame overlap moments)** (Chen, *The Conditional Geometry of Statistical
Verification*, manuscript, October 2026, sha256 07a66d18…, §B.4, p.26 = PDF p.29). Let `V, W` be
independent uniform elements of the Stiefel manifold of orthonormal `k`-frames in `ℝᴰ`. For
`0 ≤ t < D/(2k²)`, `E exp{t‖VᵀW‖_F²} ≤ (1 − 2tk²/D)^{−1/2}`. The proof is valid for `k = 1`.

**Formalization Note** The uniform law is any rotation-invariant probability measure carried by
the Stiefel set (`IsRotInvStiefelLaw`), which is the Haar law; independence is the product
`ν ⊗ ν`. The expectation is a lower Lebesgue integral of the nonnegative integrand, so no
integrability is presupposed. -/
theorem lemma_B_4 {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < D / (2 * k ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ * p.2) ^ 2))
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
      ≤ ENNReal.ofReal ((1 - 2 * t * k ^ 2 / D) ^ (-(1 / 2 : ℝ))) := by
  let Q : Measure (Matrix (Fin D) (Fin k) ℝ) := ν
  let L : Measure (Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) := Q.prod Q
  let N := (k:ℝ)^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := by omega
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have ht' : t*N < D/2 := by
    have H := (lt_div_iff₀ (show 0 < 2*(k:ℝ)^2 by positivity)).mp ht
    dsimp [N]
    linarith
  let B : ℝ≥0∞ := ENNReal.ofReal ((1 - 2*t*N/(D:ℝ))^(-(1/2:ℝ)))
  let x (i : Fin k × Fin k) (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    t * ((p.1ᵀ*p.2) i.1 i.2)^2
  have hxm (i : Fin k × Fin k) : Measurable (x i) := by
    dsimp [x]
    simp_rw [cg_frame_entry_inner]
    have hm (j : Fin k) : Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => cgFrameColumn V j) :=
      cg_frameColumn_measurable j
    have h : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.1 i.1) := (hm i.1).comp measurable_fst
    have h' : Measurable (fun p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ =>
        cgFrameColumn p.2 i.2) := (hm i.2).comp measurable_snd
    exact measurable_const.mul ((continuous_inner.measurable.comp (h.prodMk h')).pow_const _)
  have hpt (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :
      t * frob (p.1ᵀ*p.2)^2 = ∑ i : Fin k × Fin k, x i p := by
    unfold frob
    rw [Real.sq_sqrt (by positivity)]
    simp [x, ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
  have hE (i : Fin k × Fin k) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (N * x i p)) ∂L) ≤ B := by
    have H := cg_stiefel_entry_exp hD Q hν i.1 i.2 (t*N) ht'
    unfold L
    change (∫⁻ p, ENNReal.ofReal (Real.exp (N * (t*((p.1ᵀ*p.2) i.1 i.2)^2))) ∂(Q.prod Q)) ≤ B
    simpa [B, mul_assoc, mul_comm N t, mul_left_comm] using H
  have hc : (Fintype.card (Fin k × Fin k) : ℝ) = N := by simp [N,pow_two]
  have h := cg_finite_exp_sum_bound L x hxm hN hc hE
  change (∫⁻ p, ENNReal.ofReal (Real.exp (t * frob (p.1ᵀ*p.2)^2)) ∂L) ≤ _
  simp_rw [hpt]
  simpa [B,N,mul_assoc] using h

end CondGeoVerif


end CGSource27

-- CGChaosLink
section CGSource28

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

/-- Only the linear and quadratic gap degrees are needed by the likelihood kernel. -/
def cgLowChaosEstimate : Prop :=
  ∀ {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ), IsContraction R →
    ∀ j : Fin 2, ∀ b : Vec k → ℝ, MemLp b 2 (gauss k) →
      (∀ q : MvPolynomial (Fin k) ℝ, q.totalDegree < (j : ℕ)+1 →
        ∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k) = 0) →
      |∫ p, b p.1 * b p.2 ∂(corrPair R)| ≤
        opNorm R ^ ((j : ℕ)+1) * (∫ z, b z^2 ∂(gauss k))

theorem cg_opNorm_nonneg {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ opNorm R := by
  let L : Vec k →L[ℝ] Vec k := R.toEuclideanLin.toContinuousLinearMap
  have H (x : Vec k) : L x = matVec R x := Matrix.toEuclideanLin_apply R x
  let I := {v : Vec k // ‖v‖ ≤ 1}
  have hb : BddAbove (Set.range fun v : I => ‖matVec R v.val‖) := by
    refine ⟨‖L‖, ?_⟩
    rintro _ ⟨v,rfl⟩
    change ‖matVec R v.val‖ ≤ ‖L‖
    rw [← H]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) v.2)
  let v : I := ⟨0, by simp⟩
  exact (norm_nonneg (matVec R v.val)).trans (le_ciSup hb v)

theorem cg_hidden_section_integrable {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (j : Fin 2) {e : Vec k → Vec k → ℝ} (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (V W : Matrix (Fin D) (Fin k) ℝ) :
    Integrable (fun u => ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D)) (gauss k) := by
  let G (p : Vec k × Vec D) :=
    normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)
  have hG : Measurable G :=
    ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
      ((cg_matVec_continuous Vᵀ).measurable.comp measurable_snd))).mul
      ((cg_normalized_alloc_measurable he).comp (measurable_fst.prodMk
        ((cg_matVec_continuous Wᵀ).measurable.comp measurable_snd)))
  let C := 1 / Real.sqrt (η*(1-η))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGi : Integrable G ((gauss k).prod (gauss D)) := by
    apply Integrable.of_bound hG.aestronglyMeasurable (C*C)
    filter_upwards [] with p
    change |normAlloc η e p.1 (matVec Vᵀ p.2) * normAlloc η e p.1 (matVec Wᵀ p.2)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _)
      (cg_normalized_abs_bound hη0 hη1 j (heE p.1) _) (abs_nonneg _) hC
  exact hGi.integral_prod_left

theorem cg_hidden_section_corr {k D : ℕ} {η : ℝ} {e : Vec k → Vec k → ℝ}
    (j : Fin 2) (u : Vec k) (he : e u ∈ errorAllocs j η k)
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    (∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z) ∂(gauss D)) =
      ∫ p, normAlloc η e u p.1 * normAlloc η e u p.2 ∂(corrPair (Vᵀ * W)) := by
  have hvm : Measurable (fun z => (matVec Vᵀ z,matVec Wᵀ z)) :=
    (cg_matVec_continuous Vᵀ).measurable.prodMk (cg_matVec_continuous Wᵀ).measurable
  have hB : Measurable (normAlloc η e u) := (he.1.sub_const _).div_const _
  have hM : Measurable (fun p : Vec k × Vec k => normAlloc η e u p.1 * normAlloc η e u p.2) :=
    (hB.comp measurable_fst).mul (hB.comp measurable_snd)
  rw [← integral_map hvm.aemeasurable hM.aestronglyMeasurable, cg_frame_pair_map V W hV hW]

theorem cg_kernel_contraction_of_lowChaos (hChaos : cgLowChaosEstimate)
    {k D : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k) :
    |∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k)| ≤ opNorm (Vᵀ*W)^((j : ℕ)+1) := by
  let R := Vᵀ * W
  let B := opNorm R ^ ((j : ℕ)+1)
  have hR : IsContraction R := cg_frame_cross_contraction V W hV hW
  have hB : 0 ≤ B := pow_nonneg (cg_opNorm_nonneg R) _
  let M (u : Vec k) := ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z) ∂(gauss D)
  have hMi : Integrable M (gauss k) := cg_hidden_section_integrable hη0 hη1 j he heE V W
  have hpt (u : Vec k) : |M u| ≤ B := by
    unfold M
    rw [cg_hidden_section_corr j u (heE u) V W hV hW]
    have H := hChaos R hR j _ (cg_normalized_memLp_two hη0 hη1 j (heE u))
      (cg_normalized_low_orthogonality hη0 hη1 j (heE u))
    exact H.trans ((mul_le_mul_of_nonneg_left (cg_normalized_alloc_second_le_one hη0 hη1 j (heE u))
      hB).trans_eq (mul_one B))
  change |∫ u, M u ∂(gauss k)| ≤ B
  have hh : ∀ᵐ u ∂(gauss k), ‖M u‖ ≤ B := Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs]; exact hpt u)
  have H := norm_integral_le_of_norm_le_const hh
  simpa [Real.norm_eq_abs] using H

end CondGeoVerif

end CGSource28

-- CGOverlapBounds
section CGSource29

open MeasureTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_opNorm_le_frob {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) :
    opNorm R ≤ frob R := by
  unfold opNorm
  letI : Nonempty {v : Vec n // ‖v‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  apply ciSup_le
  intro ⟨v,hv⟩
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hvs : (∑ j, v j^2) ≤ 1 := by
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hv2
  have hsum : ∑ i, (matVec R v i)^2 ≤ ∑ i, ∑ j, R i j^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    change (∑ j, R i j * v j)^2 ≤ _
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_of_le_one_right (by positivity) hvs)
  have hm : ‖matVec R v‖^2 ≤ ∑ i, ∑ j, R i j^2 := by
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hsum
  exact Real.le_sqrt_of_sq_le hm

theorem cg_exp_small (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  apply (le_div_iff₀ (by linarith)).mpr
  have h := mul_le_mul_of_nonneg_left ((show 1-x ≤ Real.exp (-x) by linarith [Real.add_one_le_exp (-x)])) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  exact h

theorem cg_haar_rpow_small (a : ℝ) (ha : a ≤ 1/50) :
    (1-a) ^ (-(1/2 : ℝ)) ≤ 50/49 := by
  have h : 0 < 1-a := by linarith
  rw [Real.rpow_neg h.le, ← Real.sqrt_eq_rpow]
  have hs : (49/50 : ℝ) ≤ Real.sqrt (1-a) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  rw [inv_eq_one_div]
  calc
    _ ≤ 1 / (49/50 : ℝ) := one_div_le_one_div_of_le (by norm_num) hs
    _ = _ := by norm_num

theorem cg_power_le_exp (K r : ℝ) (n : ℕ) (hK : 0 ≤ K) (hr : K ≤ 1+r) :
    K^n ≤ Real.exp (n*r) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hK (hr.trans (by linarith [Real.add_one_le_exp r])) n

theorem cg_linear_power_le_exp (K r : ℝ) (n : ℕ) (hK : 0 ≤ K) (hr : K ≤ 1+r) :
    K^n ≤ Real.exp (1/100 : ℝ) * Real.exp ((25*(n:ℝ)^2) * r^2) := by
  rw [← Real.exp_add]
  exact (cg_power_le_exp K r n hK hr).trans (Real.exp_le_exp.mpr (by
    nlinarith [sq_nonneg (5*(n:ℝ)*r-1/10)]))

set_option maxHeartbeats 850000 in
theorem cg_haar_overlap_power_bound {D k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D)
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)))
    (K : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ → ℝ)
    (j : Fin 2) (n : ℕ) (hn0 : j = 0 → (n : ℝ) ≤ Real.sqrt D / (100*k))
    (hn1 : j = 1 → (n : ℝ) ≤ D / (100*k^2))
    (hK : ∀ᵐ p ∂((ν : Measure _).prod (ν : Measure _)),
      0 ≤ K p ∧ |K p - 1| ≤ opNorm (p.1ᵀ * p.2)^((j:ℕ)+1))
    (hm : AEMeasurable K ((ν : Measure _).prod (ν : Measure _))) :
    (∫ p, (K p)^n ∂((ν : Measure _).prod (ν : Measure _))) < 10/9 := by
  let L : Measure (Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    (ν : Measure _).prod (ν : Measure _)
  let r (p : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) := frob (p.1ᵀ*p.2)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hD' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hub (t : ℝ) (ht0 : 0 ≤ t) (ht : 2*t*(k:ℝ)^2/(D:ℝ) ≤ 1/50) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (t*(r p)^2)) ∂L) ≤ ENNReal.ofReal (50/49) := by
    have H := (div_le_iff₀ hD').mp ht
    have ht' : t < (D:ℝ)/(2*(k:ℝ)^2) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
    exact (lemma_B_4 hk hkD ν hν t ht0 ht').trans
      (ENNReal.ofReal_le_ofReal (cg_haar_rpow_small _ ht))
  have hkReal : ∀ᵐ p ∂L, 0 ≤ K p ∧ K p ≤ 1+(r p)^((j:ℕ)+1) := by
    filter_upwards [hK] with p hp
    have ho := pow_le_pow_left₀ (cg_opNorm_nonneg _) (cg_opNorm_le_frob (p.1ᵀ*p.2)) ((j:ℕ)+1)
    exact ⟨hp.1,by linarith [(le_abs_self (K p-1)).trans (hp.2.trans ho)]⟩
  have Hreal : (∫ p, K p ^ n ∂L) = (∫⁻ p, ENNReal.ofReal (K p ^ n) ∂L).toReal := by
    have hF : AEMeasurable (fun p => ENNReal.ofReal (K p ^ n)) L :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hm.pow_const n)
    exact (integral_congr_ae (hkReal.mono fun p hp =>
      (ENNReal.toReal_ofReal (pow_nonneg hp.1 n)).symm)).trans
        (integral_toReal hF (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)))
  change (∫ p, K p ^ n ∂L) < _
  rw [Hreal]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with hj | hj
  · have H := (le_div_iff₀ (by positivity : 0 < 100*(k:ℝ))).mp (hn0 hj)
    have H' := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)*(100*k) by positivity) H 2
    rw [Real.sq_sqrt hD'.le] at H'
    let t : ℝ := 25*(n:ℝ)^2
    have HT : 2*t*(k:ℝ)^2/(D:ℝ) ≤ 1/50 := (div_le_iff₀ hD').mpr (by dsimp [t]; nlinarith)
    have hb := hub t (by dsimp [t]; positivity) HT
    have hb' : (∫⁻ p, ENNReal.ofReal (Real.exp (1/100 : ℝ) * Real.exp (t*(r p)^2)) ∂L)
        ≤ ENNReal.ofReal ((100/99)*(50/49)) := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 100/99)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
        convert cg_exp_small (1/100) (by norm_num) using 1 <;> norm_num)) hb
    have hf := (lintegral_mono_ae (μ := L) (hkReal.mono (fun p hp =>
      ENNReal.ofReal_le_ofReal (cg_linear_power_le_exp (K p) (r p) n hp.1
        (by simpa [hj] using hp.2))))).trans hb'
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    exact htr.trans_lt (by norm_num)
  · have H := (le_div_iff₀ (by positivity : 0 < 100*(k:ℝ)^2)).mp (hn1 hj)
    have HT : 2*(n:ℝ)*(k:ℝ)^2/(D:ℝ) ≤ 1/50 := (div_le_iff₀ hD').mpr (by nlinarith)
    have hb := hub n (by positivity) HT
    have hf := (lintegral_mono_ae (μ := L) (hkReal.mono (fun p hp =>
      ENNReal.ofReal_le_ofReal (cg_power_le_exp (K p) ((r p)^2) n hp.1
        (by simpa [hj] using hp.2))))).trans hb
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    exact htr.trans_lt (by norm_num)

end CondGeoVerif

end CGSource29

-- CGExactKernelReduction
section CGSource30

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal

namespace CondGeoVerif

/-- **The likelihood kernel bound (B.4), with the identities (B.3)** (Chen, *The Conditional
Geometry of Statistical Verification*, manuscript, October 2026, sha256 07a66d18…, §B.3, p.26 =
PDF p.29). Let `e` be a jointly measurable allocation with `e(u, ·) ∈ E_j` for every `u`, `Q` the
random-noise anchor and `P_V`, `P_W` the alternatives of two residual frames `V, W ∈ ℝ^{D×k}`.
With `r₀ = af(U)`, `a = 1 − 2η`, `r_V = f(U)(1 − 2e(U, VᵀZ))` and `∆_V = r_V − r₀`, the
one-observation likelihood cross-moment satisfies
`K(V, W) := E_Q[(dP_V/dQ)(dP_W/dQ)] = 1 + E∆_V(X)∆_W(X)/(1 − a²)
= 1 + E_U E_Z[b_U(VᵀZ)b_U(WᵀZ)]`, `b_u(g) = (e(u, g) − η)/√(η(1 − η))` (B.3), and with `s = j + 1`
and `R = VᵀW`, `|K(V, W) − 1| ≤ ‖VᵀW‖_op^{j+1}` (B.4). Also `K(V, W) ≥ 0`.

**Formalization Note** Labels are `Bool`; the paper's `±1` regressions are transcribed with
`sgn`. `E∆_V∆_W` is an expectation over `X ∼ N(0, I_d)`, `d = k + D`. The laws are given through
their characterizing property `IsLabelLaw`; densities are Radon–Nikodym derivatives. -/
theorem cg_eq_B_4_of_lowChaos (hChaos : cgLowChaosEstimate) {k D : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (V W : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) (hW : W ∈ stiefel D k)
    (PV PW : ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : IsLabelLaw (PV : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (hPW : IsLabelLaw (PW : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e W)) :
    let a : ℝ := 1 - 2 * η
    let Δ : Matrix (Fin D) (Fin k) ℝ → Vec (k + D) → ℝ := fun V' x =>
      sgn (f (splitU x)) * (1 - 2 * hiddenErr e V' x) - a * sgn (f (splitU x))
    let K : ℝ := likKernel (Q : Measure (Vec (k + D) × Bool)) (PV : Measure (Vec (k + D) × Bool))
      (PW : Measure (Vec (k + D) × Bool))
    K = 1 + (∫ x, Δ V x * Δ W x ∂(gauss (k + D))) / (1 - a ^ 2) ∧
    K = 1 + ∫ u, ∫ z, normAlloc η e u (matVec Vᵀ z) * normAlloc η e u (matVec Wᵀ z)
      ∂(gauss D) ∂(gauss k) ∧
    |K - 1| ≤ opNorm (Vᵀ * W) ^ ((j : ℕ) + 1) ∧
    0 ≤ K := by
  intro a Δ K
  obtain ⟨h1,h2,h0⟩ := cg_hidden_kernel_equalities hη0 (by linarith) f hf j e he heE Q PV PW hQ V W hPV hPW
  refine ⟨h1,h2,?_,h0⟩
  have H := cg_kernel_contraction_of_lowChaos hChaos hη0 (by linarith) j e he heE V W hV hW
  dsimp only [K]
  rw [h2]
  simpa only [add_sub_cancel_left] using H

end CondGeoVerif


end CGSource30

-- CGExactIndistinguishability
section CGSource31

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 1200000 in
theorem cg_eq_B_5_of_lowChaos (hChaos : cgLowChaosEstimate)
    {k D : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f : Vec k → Bool) (hf : Measurable f) (j : Fin 2) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun p : Vec k × Vec k => e p.1 p.2)) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k + D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (PV : Matrix (Fin D) (Fin k) ℝ → ProbabilityMeasure (Vec (k + D) × Bool))
    (hPV : ∀ V ∈ stiefel D k,
      IsLabelLaw (PV V : Measure (Vec (k + D) × Bool)) (fun x => f (splitU x)) (hiddenErr e V))
    (ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ))
    (hν : IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) (n : ℕ)
    (hn0 : j = 0 → (n : ℝ) ≤ Real.sqrt D / (100 * k))
    (hn1 : j = 1 → (n : ℝ) ≤ D / (100 * k ^ 2)) :
    let Pn := frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ))
      (fun V => (PV V : Measure (Vec (k + D) × Bool))) n
    let Qn := Measure.pi (fun _ : Fin n => (Q : Measure (Vec (k + D) × Bool)))
    1 + chiSq Pn Qn = ∫ p, likKernel (Q : Measure (Vec (k + D) × Bool))
        (PV p.1 : Measure (Vec (k + D) × Bool)) (PV p.2 : Measure (Vec (k + D) × Bool)) ^ n
        ∂((ν : Measure (Matrix (Fin D) (Fin k) ℝ)).prod (ν : Measure (Matrix (Fin D) (Fin k) ℝ))) ∧
    MarkovChainCLT.tvDist Pn Qn ≤ (1 / 2) * Real.sqrt (chiSq Pn Qn) ∧
    (1 / 2) * Real.sqrt (chiSq Pn Qn) < 1 / 6 := by
  intro Pn Qn
  obtain ⟨heq,htv,hm⟩ := cg_eq_B_5_first_two hη0 hη1 f hf j e he heE Q hQ PV hPV ν hν n
  let L : Measure (Matrix (Fin D) (Fin k) ℝ) := ν
  let K (a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ) :=
    likKernel (Q : Measure (Vec (k+D) × Bool)) (PV a.1 : Measure (Vec (k+D) × Bool)) (PV a.2 : Measure (Vec (k+D) × Bool))
  letI : IsProbabilityMeasure L := ν.prop
  have hs : ∀ᵐ u ∂L, u ∈ stiefel D k := ae_iff.mpr hν.1
  have hleft : ∀ᵐ a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ ∂(L.prod L),
      a.1 ∈ stiefel D k := Measure.quasiMeasurePreserving_fst.ae hs
  have hright : ∀ᵐ a : Matrix (Fin D) (Fin k) ℝ × Matrix (Fin D) (Fin k) ℝ ∂(L.prod L),
      a.2 ∈ stiefel D k := Measure.quasiMeasurePreserving_snd.ae hs
  have hK : ∀ᵐ a ∂(L.prod L), 0 ≤ K a ∧ |K a - 1| ≤ opNorm (a.1ᵀ*a.2)^((j:ℕ)+1) := by
    filter_upwards [hleft,hright] with a ha hb
    have H := cg_eq_B_4_of_lowChaos hChaos hk hη0 hη1 f hf j e he heE Q hQ
      a.1 a.2 ha hb (PV a.1) (PV a.2) (hPV _ ha) (hPV _ hb)
    exact ⟨H.2.2.2,H.2.2.1⟩
  have hbound := cg_haar_overlap_power_bound hk hkD ν hν K j n hn0 hn1 hK hm
  change 1 + chiSq Pn Qn = (∫ a, K a^n ∂(L.prod L)) at heq
  have hc : chiSq Pn Qn < 1/9 := by linarith
  refine ⟨heq,htv,?_⟩
  have hh : Real.sqrt (chiSq Pn Qn) < 1/3 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/3)).mpr (by norm_num; linarith)
  linarith

end CondGeoVerif
end CGSource31

-- CGProtocolTV
section CGSource32

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_tv_event_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    |(P A).toReal-(Q A).toReal| ≤ MarkovChainCLT.tvDist P Q := by
  unfold MarkovChainCLT.tvDist
  apply le_csSup
  · use 1
    rintro r ⟨S,hS,rfl⟩
    have hP := ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := P) (s := S))
    have hQ := ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := Q) (s := S))
    simp only [ENNReal.toReal_one] at hP hQ
    exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := P S)],by linarith [ENNReal.toReal_nonneg (a := Q S)]⟩
  · exact ⟨A,hA,rfl⟩

set_option maxHeartbeats 850000 in
theorem cg_tv_event_prod_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (C : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C]
    {A : Set (X × Y)} (hA : MeasurableSet A) :
    |((P.prod C) A).toReal-((Q.prod C) A).toReal| ≤ MarkovChainCLT.tvDist P Q := by
  let S (y : Y) := (fun x : X => (x,y)) ⁻¹' A
  have hs (y : Y) : MeasurableSet (S y) := hA.preimage (measurable_id.prodMk measurable_const)
  have HI (M : Measure X) [IsProbabilityMeasure M] :
      ((M.prod C) A).toReal = ∫ y, (M (S y)).toReal ∂C := by
    have hMe : Measurable (fun y => M (S y)) := measurable_measure_prodMk_right hA
    have hN (y : Y) : M (S y) < ⊤ := measure_lt_top _ _
    rw [integral_toReal hMe.aemeasurable (Filter.Eventually.of_forall hN)]
    congr 1
    rw [Measure.prod_apply_symm hA]
  have hi (M : Measure X) [IsProbabilityMeasure M] :
      Integrable (fun y => (M (S y)).toReal) C := by
    have hMe : Measurable (fun y => M (S y)) := measurable_measure_prodMk_right hA
    apply Integrable.of_bound (ENNReal.measurable_toReal.comp hMe).aestronglyMeasurable 1
    filter_upwards [] with y
    change ‖(M (S y)).toReal‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (b := 1) ENNReal.one_ne_top (prob_le_one (μ := M) (s := S y))
  rw [HI P,HI Q,← integral_sub (hi P) (hi Q)]
  change |∫ y, (P (S y)).toReal-(Q (S y)).toReal ∂C| ≤ _
  rw [← Real.norm_eq_abs]
  have H := norm_integral_le_of_norm_le_const (μ := C) (Filter.Eventually.of_forall (fun y => by
    change ‖(P (S y)).toReal-(Q (S y)).toReal‖ ≤ _
    rw [Real.norm_eq_abs]
    exact cg_tv_event_le P Q (hs y)))
  rw [show C.real univ = 1 by simp [Measure.real], mul_one] at H
  exact H

end CondGeoVerif
end CGSource32

-- CGProtocolMeasurable
section CGSource33

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

abbrev cgProtocolRuns {d : ℕ} (V : IVerifier d) := (Fin V.m → Vec d × Bool) × V.Ω

set_option maxHeartbeats 850000 in
theorem cg_protocol_answers_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2))
    (n : ℕ) (hn : n ≤ V.R) :
    Measurable (fun p : U × cgProtocolRuns V =>
      answersUpTo V (hon p.1) p.2.1 p.2.2 n hn) := by
  induction n with
  | zero =>
    exact measurable_pi_iff.mpr (fun i => Fin.elim0 i)
  | succ n ih =>
    let T := U × cgProtocolRuns V
    let prev (p : T) := answersUpTo V (hon p.1) p.2.1 p.2.2 n (Nat.le_of_succ_le hn)
    have hprev : Measurable prev := ih _
    let i : Fin V.R := ⟨n,hn⟩
    let qry (p : T) (j : Fin (n+1)) :=
      V.query ⟨j,lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hn⟩ p.2.1 p.2.2
        (fun l => prev p ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩)
    have hq : Measurable qry := by
      apply measurable_pi_iff.mpr
      intro j
      let J : Fin V.R := ⟨j,lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hn⟩
      have hh : Measurable (fun p : T => fun l : Fin (J:ℕ) =>
          prev p ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩) := by
        apply measurable_pi_iff.mpr
        intro l
        exact (measurable_pi_apply (⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩ : Fin n) :
          Measurable (fun v : Fin n → V.As => v ⟨l,lt_of_lt_of_le l.2 (Nat.le_of_lt_succ j.2)⟩)).comp hprev
      exact (V.query_meas J).comp (measurable_snd.prodMk hh)
    let z (p : T) := hon p.1 i (qry p)
    have hz : Measurable z := (hHon i).comp (measurable_fst.prodMk hq)
    apply measurable_pi_iff.mpr
    intro l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · change Measurable (fun p : T => Fin.snoc (α := fun _ => V.As) (prev p) (z p) (Fin.last n))
      simpa only [Fin.snoc_last] using hz
    · change Measurable (fun p : T => Fin.snoc (α := fun _ => V.As) (prev p) (z p) (Fin.castSucc j))
      have H : Measurable (fun p : T => prev p j) := (measurable_pi_apply j).comp hprev
      simpa only [Fin.snoc_castSucc]

noncomputable def cg_protocol_pred {d : ℕ} (V : IVerifier d) {U : Type}
    (hon : U → Strategy V) (run : U × cgProtocolRuns V) : Vec d → Bool :=
  V.pred run.2.1 run.2.2 (answersUpTo V (hon run.1) run.2.1 run.2.2 V.R le_rfl)

noncomputable def cg_protocol_accept {d : ℕ} (V : IVerifier d) {U : Type}
    (hon : U → Strategy V) (run : U × cgProtocolRuns V) : Bool :=
  V.accept run.2.1 run.2.2 (answersUpTo V (hon run.1) run.2.1 run.2.2 V.R le_rfl)

theorem cg_protocol_accept_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    Measurable (cg_protocol_accept V hon) :=
  V.accept_meas.comp (measurable_snd.prodMk (cg_protocol_answers_measurable V hon hHon V.R le_rfl))

theorem cg_protocol_pred_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    Measurable (fun p : (U × cgProtocolRuns V) × Vec d => cg_protocol_pred V hon p.1 p.2) :=
  V.pred_meas.comp (((measurable_snd.prodMk
    (cg_protocol_answers_measurable V hon hHon V.R le_rfl)).comp measurable_fst).prodMk measurable_snd)

theorem cg_predictor_risk_measurable {d : ℕ} {U : Type} [MeasurableSpace U]
    (P : Measure (Vec d × Bool)) [SFinite P] (h : U → Vec d → Bool)
    (hh : Measurable (fun p : U × Vec d => h p.1 p.2)) :
    Measurable (fun u => risk P (h u)) := by
  let S : Set (U × (Vec d × Bool)) := {p | h p.1 p.2.1 ≠ p.2.2}
  have hS : MeasurableSet S := (measurableSet_eq_fun
    (hh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)).compl
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS)

theorem cg_outcome_eq_of_accept {d : ℕ} (V : IVerifier d) {U : Type} (hon : U → Strategy V)
    (run : U × cgProtocolRuns V) (h : cg_protocol_accept V hon run = true) :
    outcome V (hon run.1) run.2.1 run.2.2 = some (cg_protocol_pred V hon run) := by
  unfold cg_protocol_accept at h
  simp [outcome,h,cg_protocol_pred]

theorem cg_accept_pred_of_outcome {d : ℕ} (V : IVerifier d) {U : Type} (hon : U → Strategy V)
    (run : U × cgProtocolRuns V) (p : Vec d → Bool)
    (h : outcome V (hon run.1) run.2.1 run.2.2 = some p) :
    cg_protocol_accept V hon run = true ∧ cg_protocol_pred V hon run = p := by
  unfold outcome at h
  split at h
  · exact ⟨by assumption,Option.some.inj h⟩
  · simp at h

end CondGeoVerif
end CGSource33

-- CGProtocolHoldout
section CGSource34

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CondGeoVerif

theorem cg_protocol_split_samples {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (m n : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => X)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => X) finSumFinEquiv.symm))
      (Measure.pi (fun _ : Fin (m+n) => P))
      ((Measure.pi (fun _ : Fin m => P)).prod (Measure.pi (fun _ : Fin n => P))) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => P)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => P) finSumFinEquiv.symm)

noncomputable def cg_holdoutMean {X : Type*} {n : ℕ} (f : X → ℝ) (s : Fin n → X) : ℝ :=
  (∑ i, f (s i)) / n

set_option maxHeartbeats 850000 in
theorem cg_protocol_holdout_upper {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (h01 : ∀ x, f x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    (Measure.pi (fun _ : Fin n => P)).real {s | e ≤ cg_holdoutMean f s - ∫ x, f x ∂P} ≤
      Real.exp (-2*(n:ℝ)*e^2) := by
  let Q := Measure.pi (fun _ : Fin n => P)
  let a := ∫ x, f x ∂P
  let Z (i : Fin n) (s : Fin n → X) := f (s i)-a
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hi : iIndepFun Z Q :=
    iIndepFun_pi (fun i => (hf.sub_const a).aemeasurable)
  have hsub (i : Fin n) : HasSubgaussianMGF (Z i) (1/4) Q := by
    have H := hasSubgaussianMGF_of_mem_Icc
      ((hf.comp (measurable_pi_apply i)).aemeasurable : AEMeasurable (fun s : Fin n → X => f (s i)) Q)
      (Filter.Eventually.of_forall (fun s => h01 (s i)))
    have hm : MeasurePreserving (fun s : Fin n → X => s i) Q P :=
      measurePreserving_eval (μ := fun _ : Fin n => P) i
    have Hm := integral_map hm.measurable.aemeasurable
      (μ := Q) (f := f) (hf.aestronglyMeasurable)
    rw [hm.map_eq] at Hm
    have hmean : (∫ s : Fin n → X, f (s i) ∂Q) = a := Hm.symm
    simp only [Function.comp_apply] at H
    rw [hmean] at H
    norm_num at H
    exact H
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (s := Finset.univ)
    (fun i _ => hsub i) (show 0 ≤ (n:ℝ)*e by positivity)
  have hs : {s : Fin n → X | e ≤ cg_holdoutMean f s - a} =
      {s | (n:ℝ)*e ≤ ∑ i, Z i s} := by
    ext s
    simp only [mem_setOf_eq,cg_holdoutMean,Z,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    constructor
    · intro hx
      have hh := (le_div_iff₀ hnR).mp (by linarith : e+a ≤ (∑ i, f (s i))/n)
      nlinarith
    · intro hx
      have hh : (e+a)*(n:ℝ) ≤ ∑ i, f (s i) := by nlinarith
      have hh' := (le_div_iff₀ hnR).mpr hh
      linarith
  change Q.real {s | e ≤ cg_holdoutMean f s - a} ≤ _
  rw [hs]
  refine H.trans_eq ?_
  congr 1
  simp only [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  push_cast
  field_simp [hnR.ne']
  <;> ring

theorem cg_protocol_holdout_lower {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (hf : Measurable f)
    (h01 : ∀ x, f x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    (Measure.pi (fun _ : Fin n => P)).real {s | e ≤ (∫ x, f x ∂P) - cg_holdoutMean f s} ≤
      Real.exp (-2*(n:ℝ)*e^2) := by
  let g (x : X) := 1-f x
  have hg : Measurable g := measurable_const.sub hf
  have hgr (x : X) : g x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := h01 x
    exact ⟨sub_nonneg.mpr hu,sub_le_self 1 hl⟩
  have hi : (∫ x, g x ∂P) = 1 - ∫ x, f x ∂P := by
    unfold g
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1 hf.aemeasurable
      (Filter.Eventually.of_forall h01))]
    simp
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm (s : Fin n → X) : cg_holdoutMean g s = 1-cg_holdoutMean f s := by
    unfold cg_holdoutMean g
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hnR]
    <;> ring
  have H := cg_protocol_holdout_upper P g hg hgr hn he
  simpa only [hm,hi,sub_sub_sub_cancel_left] using H

noncomputable def cg_protocol_loss {d : ℕ} (h : Vec d → Bool) (x : Vec d × Bool) : ℝ :=
  if h x.1 ≠ x.2 then 1 else 0

theorem cg_protocol_loss_measurable {d : ℕ} {h : Vec d → Bool} (hh : Measurable h) :
    Measurable (cg_protocol_loss h) := by
  unfold cg_protocol_loss
  exact Measurable.ite (measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd).compl
    measurable_const measurable_const

theorem cg_protocol_loss_bounded {d : ℕ} (h : Vec d → Bool) (x : Vec d × Bool) :
    cg_protocol_loss h x ∈ Icc (0:ℝ) 1 := by
  unfold cg_protocol_loss
  split <;> norm_num

theorem cg_protocol_loss_risk {d : ℕ} (P : Measure (Vec d × Bool))
    (h : Vec d → Bool) (hm : Measurable h) :
    (∫ x, cg_protocol_loss h x ∂P) = risk P h := by
  let A : Set (Vec d × Bool) := {x | h x.1 ≠ x.2}
  have hA : MeasurableSet A := (measurableSet_eq_fun (hm.comp measurable_fst) measurable_snd).compl
  have H : cg_protocol_loss h = A.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases H : h x.1 ≠ x.2 <;> simp [H,cg_protocol_loss,A,Set.indicator]
  rw [H,integral_indicator hA, setIntegral_const]
  simp [risk,A,Measure.real]

theorem cg_holdout_size_arithmetic (g : ℝ) (hg : 0 < g) :
    let ell : ℕ := ⌈128*Real.log 24 / g^2⌉₊
    0 < ell ∧ Real.exp (-2*(ell:ℝ)*(g/4)^2) ≤ 1/24 := by
  intro ell
  have hg2 : 0 < g^2 := sq_pos_of_pos hg
  have hlog : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have hl : 128*Real.log 24/g^2 ≤ (ell:ℝ) := Nat.le_ceil _
  have hx : 128*Real.log 24 ≤ (ell:ℝ)*g^2 := (div_le_iff₀ hg2).mp hl
  have he : (0:ℝ) < ell := lt_of_lt_of_le (by positivity) hl
  refine ⟨by exact_mod_cast he,?_⟩
  have H := Real.exp_le_exp.mpr (show -2*(ell:ℝ)*(g/4)^2 ≤ -Real.log 24 by nlinarith)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<24)] at H
  simpa only [one_div] using H

end CondGeoVerif

end CGSource34

-- CGProtocolSeparation
section CGSource35

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_mixture_event {U X Y : Type*}
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure U) (C : Measure Y) [SFinite C] (T : U → Measure X)
    (hT : AEMeasurable T ν) {A : Set (X × Y)} (hA : MeasurableSet A) :
    ((ν.bind T).prod C) A = ∫⁻ u, ((T u).prod C) A ∂ν := by
  simp_rw [Measure.prod_apply hA]
  exact Measure.lintegral_bind hT (measurable_measure_prodMk_left hA).aemeasurable

theorem cg_protocol_mixture_event_upper {U X Y : Type*}
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure U) (C : Measure Y) [IsProbabilityMeasure ν] [SFinite C]
    (T : U → Measure X) (hT : AEMeasurable T ν) {A : Set (X × Y)} (hA : MeasurableSet A)
    (r : ℝ≥0∞) (hr : ∀ᵐ u ∂ν, ((T u).prod C) A ≤ r) :
    ((ν.bind T).prod C) A ≤ r := by
  rw [cg_protocol_mixture_event ν C T hT hA]
  exact (lintegral_mono_ae hr).trans_eq (by simp)

theorem cg_protocol_tv_sep {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (C : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure C]
    {A : Set (X × Y)} (hA : MeasurableSet A)
    (hQ : ENNReal.ofReal (5/8) ≤ (Q.prod C) A)
    (hP : (P.prod C) A ≤ ENNReal.ofReal (3/8)) :
    1/4 ≤ MarkovChainCLT.tvDist P Q := by
  have H := cg_tv_event_prod_le P Q C hA
  have q := ENNReal.toReal_mono (measure_ne_top (Q.prod C) A) hQ
  have p := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
  rw [ENNReal.toReal_ofReal (by norm_num)] at q p
  linarith [(neg_le_abs (((P.prod C) A).toReal-((Q.prod C) A).toReal)).trans H]

end CondGeoVerif
end CGSource35

-- CGProtocolHoldoutReduction
section CGSource36

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace CondGeoVerif

theorem cg_protocol_sections_upper {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (M : Measure U) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    {A : Set (U × X)} (hA : MeasurableSet A) (δ : ℝ≥0∞)
    (h : ∀ u, P (Prod.mk u ⁻¹' A) ≤ δ) : (M.prod P) A ≤ δ := by
  rw [Measure.prod_apply hA]
  exact (lintegral_mono h).trans_eq (by simp)

theorem cg_protocol_real_to_measure_upper {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {A : Set X} {r : ℝ}
    (h : P.real A ≤ r) : P A ≤ ENNReal.ofReal r := by
  have H := ENNReal.ofReal_le_ofReal h
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top P A)] using H

set_option maxHeartbeats 850000 in
theorem cg_holdout_test_upper {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (M : Measure U) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    (ok : U → Bool) (ho : Measurable ok) (f : U → X → ℝ)
    (hf : Measurable (fun z : U × X => f z.1 z.2)) (h01 : ∀ u x, f u x ∈ Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) (t : ℝ) :
    let Q := Measure.pi (fun _ : Fin n => P)
    let A : Set (U × (Fin n → X)) := {p | ok p.1 = true ∧ t ≤ cg_holdoutMean (f p.1) p.2}
    let B : Set U := {u | ok u = true ∧ t-e < ∫ x, f u x ∂P}
    (M.prod Q) A ≤ M B + ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
  intro Q A B
  let W : Set (U × (Fin n → X)) :=
    {p | e ≤ cg_holdoutMean (f p.1) p.2 - ∫ x, f p.1 x ∂P}
  have hw : Measurable (fun p : U × (Fin n → X) => cg_holdoutMean (f p.1) p.2) := by
    unfold cg_holdoutMean
    refine (Finset.measurable_sum _ fun i _ => hf.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).div_const _
  have hm : Measurable (fun u => ∫ x, f u x ∂P) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hW : MeasurableSet W := measurableSet_le measurable_const (hw.sub (hm.comp measurable_fst))
  have hs : A ⊆ (B ×ˢ univ) ∪ W := by
    intro p hp
    by_cases h : t-e < ∫ x, f p.1 x ∂P
    · exact Or.inl ⟨⟨hp.1,h⟩,mem_univ _⟩
    · exact Or.inr (show e ≤ cg_holdoutMean (f p.1) p.2 - ∫ x, f p.1 x ∂P by
        linarith [hp.2,le_of_not_gt h])
  have HU : (M.prod Q) W ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
    apply cg_protocol_sections_upper M Q hW
    intro u
    apply cg_protocol_real_to_measure_upper
    exact cg_protocol_holdout_upper P (f u) (hf.comp (measurable_const.prodMk measurable_id)) (h01 u) hn he
  calc
    _ ≤ (M.prod Q) ((B ×ˢ univ) ∪ W) := measure_mono hs
    _ ≤ (M.prod Q) (B ×ˢ univ) + (M.prod Q) W := measure_union_le _ _
    _ ≤ _ := by
      rw [Measure.prod_prod,measure_univ,mul_one]
      exact add_le_add_right HU _

set_option maxHeartbeats 850000 in
theorem cg_holdout_test_lower {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (M : Measure U) (P : Measure X) [IsProbabilityMeasure M] [IsProbabilityMeasure P]
    (ok : U → Bool) (ho : Measurable ok) (f : U → X → ℝ)
    (hf : Measurable (fun z : U × X => f z.1 z.2)) (h01 : ∀ u x, f u x ∈ Icc (0:ℝ) 1)
    {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) (t : ℝ)
    (hfloor : ∀ u, t+e ≤ ∫ x, f u x ∂P) :
    let Q := Measure.pi (fun _ : Fin n => P)
    let A : Set (U × (Fin n → X)) := {p | ok p.1 = true ∧ t ≤ cg_holdoutMean (f p.1) p.2}
    M {u | ok u = true} ≤ (M.prod Q) A + ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
  intro Q A
  let B : Set U := {u | ok u = true}
  let W : Set (U × (Fin n → X)) :=
    {p | e ≤ (∫ x, f p.1 x ∂P) - cg_holdoutMean (f p.1) p.2}
  have hw : Measurable (fun p : U × (Fin n → X) => cg_holdoutMean (f p.1) p.2) := by
    unfold cg_holdoutMean
    refine (Finset.measurable_sum _ fun i _ => hf.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).div_const _
  have hm : Measurable (fun u => ∫ x, f u x ∂P) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hW : MeasurableSet W := measurableSet_le measurable_const ((hm.comp measurable_fst).sub hw)
  have hs : B ×ˢ univ ⊆ A ∪ W := by
    intro p hp
    by_cases h : t ≤ cg_holdoutMean (f p.1) p.2
    · exact Or.inl ⟨hp.1,h⟩
    · exact Or.inr (show e ≤ (∫ x, f p.1 x ∂P) - cg_holdoutMean (f p.1) p.2 by
        linarith [hfloor p.1,le_of_not_ge h])
  have HU : (M.prod Q) W ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*e^2)) := by
    apply cg_protocol_sections_upper M Q hW
    intro u
    apply cg_protocol_real_to_measure_upper
    exact cg_protocol_holdout_lower P (f u) (hf.comp (measurable_const.prodMk measurable_id)) (h01 u) hn he
  calc
    _ = (M.prod Q) (B ×ˢ univ) := by rw [Measure.prod_prod,measure_univ,mul_one]
    _ ≤ (M.prod Q) (A ∪ W) := measure_mono hs
    _ ≤ (M.prod Q) A + (M.prod Q) W := measure_union_le _ _
    _ ≤ _ := add_le_add_right HU _

end CondGeoVerif
end CGSource36

-- CGProtocolAcceptBounds
section CGSource37

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_sections_ok_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2))
    (u : U) : (hon u).IsMeasurable :=
  fun i => (hHon i).comp (measurable_const.prodMk measurable_id)

theorem cg_protocol_bad_prob {d : ℕ} (V : IVerifier d) (H : Set (Vec d → Bool))
    {ε δ : ℝ} (hsound : ISound V H ε δ) (P : ProbabilityMeasure (Vec d × Bool))
    (hP : GaussMarginal (P : Measure (Vec d × Bool))) {U : Type} [MeasurableSpace U]
    (C : Measure U) [IsProbabilityMeasure C] (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    let M := C.prod ((sampleLaw P V.m).prod (V.coins : Measure V.Ω))
    M {r | cg_protocol_accept V hon r = true ∧
      opt (P : Measure (Vec d × Bool)) H + ε < risk (P : Measure (Vec d × Bool)) (cg_protocol_pred V hon r)}
        ≤ ENNReal.ofReal δ := by
  intro M
  let B : Set (U × cgProtocolRuns V) := {r | cg_protocol_accept V hon r = true ∧
      opt (P : Measure (Vec d × Bool)) H + ε < risk (P : Measure (Vec d × Bool)) (cg_protocol_pred V hon r)}
  have hB : MeasurableSet B := by
    refine ((cg_protocol_accept_measurable V hon hHon) (measurableSet_singleton true)).inter ?_
    exact measurableSet_lt measurable_const (cg_predictor_risk_measurable _ _
      (cg_protocol_pred_measurable V hon hHon))
  change M B ≤ _
  letI : IsProbabilityMeasure (sampleLaw P V.m) := by unfold sampleLaw; infer_instance
  dsimp only [M]
  rw [Measure.prod_apply hB]
  calc
    _ ≤ ∫⁻ _ : U, ENNReal.ofReal δ ∂C := by
      apply lintegral_mono
      intro u
      have he : Prod.mk u ⁻¹' B =
        {sω | ∃ h, outcome V (hon u) sω.1 sω.2 = some h ∧
          risk (P : Measure (Vec d × Bool)) h > opt (P : Measure (Vec d × Bool)) H + ε} := by
        ext p
        constructor
        · intro hp
          exact ⟨cg_protocol_pred V hon (u,p),cg_outcome_eq_of_accept V hon (u,p) hp.1,hp.2⟩
        · rintro ⟨h,hh,hr⟩
          obtain ⟨ha,hp⟩ := cg_accept_pred_of_outcome V hon (u,p) h hh
          exact ⟨ha,hp.symm ▸ hr⟩
      change ((sampleLaw P V.m).prod (V.coins : Measure V.Ω)) (Prod.mk u ⁻¹' B) ≤ _
      rw [he]
      exact hsound P hP (hon u) (cg_protocol_sections_ok_measurable V hon hHon u)
    _ = _ := by simp

theorem cg_protocol_null_accept_prob {d : ℕ} (V : IVerifier d) (Q : ProbabilityMeasure (Vec d × Bool))
    (H : Set (Vec d → Bool)) {ε δ : ℝ} (h : ICompleteAt V Q H ε δ) :
    ∃ (mP : ℕ) (Ωp : Type) (_ : MeasurableSpace Ωp) (μp : ProbabilityMeasure Ωp)
      (hon : (Fin mP → Vec d × Bool) × Ωp → Strategy V),
      (∀ i : Fin V.R, Measurable (fun p : ((Fin mP → Vec d × Bool) × Ωp) ×
        (Fin ((i : ℕ) + 1) → V.Qs) => hon p.1 i p.2)) ∧
      ENNReal.ofReal (1-δ) ≤
        (((sampleLaw Q mP).prod (μp : Measure Ωp)).prod ((sampleLaw Q V.m).prod (V.coins : Measure V.Ω)))
          {p | cg_protocol_accept V hon p = true} := by
  obtain ⟨mP,Ωp,mΩp,μp,hon,hh,hp⟩ := h
  letI : MeasurableSpace Ωp := mΩp
  refine ⟨mP,Ωp,mΩp,μp,(fun p => hon p.1 p.2),hh,hp.trans (measure_mono ?_)⟩
  rintro p ⟨g,hg,hr⟩
  exact (cg_accept_pred_of_outcome V (fun p => hon p.1 p.2) p g hg).1

end CondGeoVerif
end CGSource37

-- CGProtocolEvent
section CGSource38

open MeasureTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_joint_loss_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2)) :
    Measurable (fun p : (U × cgProtocolRuns V) × (Vec d × Bool) =>
      cg_protocol_loss (cg_protocol_pred V hon p.1) p.2) := by
  have H : Measurable (fun p : (U × cgProtocolRuns V) × (Vec d × Bool) => cg_protocol_pred V hon p.1 p.2.1) := (cg_protocol_pred_measurable V hon hHon).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold cg_protocol_loss
  apply Measurable.ite (measurableSet_eq_fun H (measurable_snd.comp measurable_snd)).compl
    <;> exact measurable_const

theorem cg_protocol_threshold_event_measurable {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2))
    (n : ℕ) (t : ℝ) :
    MeasurableSet {p : (U × cgProtocolRuns V) × (Fin n → Vec d × Bool) |
      cg_protocol_accept V hon p.1 = true ∧
        t ≤ cg_holdoutMean (cg_protocol_loss (cg_protocol_pred V hon p.1)) p.2} := by
  have H1 : Measurable (fun p : (U × cgProtocolRuns V) × (Fin n → Vec d × Bool) =>
      cg_protocol_accept V hon p.1) := (cg_protocol_accept_measurable V hon hHon).comp measurable_fst
  have H2 : Measurable (fun p : (U × cgProtocolRuns V) × (Fin n → Vec d × Bool) =>
      cg_holdoutMean (cg_protocol_loss (cg_protocol_pred V hon p.1)) p.2) := by
    unfold cg_holdoutMean
    refine (Finset.measurable_sum _ fun i _ =>
      (cg_protocol_joint_loss_measurable V hon hHon).comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd))).div_const _
  exact (H1 (measurableSet_singleton true)).inter (measurableSet_le measurable_const H2)

theorem cg_protocol_lower_arithmetic {p a δ : ℝ≥0∞}
    (hδ : δ ≤ ENNReal.ofReal (1/24)) (h : ENNReal.ofReal (2/3) ≤ p) (hpa : p ≤ a+δ) :
    ENNReal.ofReal (5/8) ≤ a := by
  have H := h.trans (hpa.trans (add_le_add_right hδ a))
  have A : ENNReal.ofReal (2/3) = ENNReal.ofReal (5/8) + ENNReal.ofReal (1/24) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1
    norm_num
  rw [A] at H
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp H

theorem cg_protocol_upper_arithmetic {a p δ : ℝ≥0∞}
    (hδ : δ ≤ ENNReal.ofReal (1/24)) (h : p ≤ ENNReal.ofReal (1/3)) (hpa : a ≤ p+δ) :
    a ≤ ENNReal.ofReal (3/8) := by
  refine (hpa.trans (add_le_add h hδ)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  congr 1
  norm_num

end CondGeoVerif
end CGSource38

-- CGProtocolLabelLaw
section CGSource39

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

noncomputable def cg_buildLabelLaw {d : ℕ} (h : Vec d → Bool) (p : Vec d → ℝ) :
    Measure (Vec d × Bool) :=
  ((gauss d).withDensity (fun x => ENNReal.ofReal (p x))).map (cgWrongGraph h) +
    ((gauss d).withDensity (fun x => ENNReal.ofReal (1-p x))).map (cgRightGraph h)

theorem cg_buildLabelLaw_law {d : ℕ} (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    IsLabelLaw (cg_buildLabelLaw h p) h p := by
  obtain ⟨hl,hr⟩ := cg_graphs_measurable h hm
  let B := (gauss d).withDensity (fun x => ENNReal.ofReal (p x))
  let C := (gauss d).withDensity (fun x => ENNReal.ofReal (1-p x))
  have hs : B+C = gauss d := by
    change (gauss d).withDensity (fun x => ENNReal.ofReal (p x)) +
      (gauss d).withDensity (fun x => ENNReal.ofReal (1-p x)) = _
    have hp' : Measurable (fun x => ENNReal.ofReal (p x)) := ENNReal.measurable_ofReal.comp hp
    rw [← withDensity_add_left hp']
    have he : (fun x => ENNReal.ofReal (p x)) + (fun x => ENNReal.ofReal (1-p x)) = fun _ => 1 := by
      funext x
      change ENNReal.ofReal (p x) + ENNReal.ofReal (1-p x) = _
      rw [← ENNReal.ofReal_add (hb x).1 (sub_nonneg.mpr (hb x).2)]
      simp
    rw [he,show (fun _ : Vec d => (1:ℝ≥0∞)) = 1 from rfl,withDensity_one]
  constructor
  · change (B.map (cgWrongGraph h) + C.map (cgRightGraph h)).map Prod.fst = gauss d
    rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst hl,Measure.map_map measurable_fst hr]
    change B.map id + C.map id = _
    simpa using hs
  · intro S hS
    let E : Set (Vec d × Bool) := {q | q.1 ∈ S ∧ q.2 ≠ h q.1}
    have hE : MeasurableSet E := (measurable_fst hS).inter
      (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)).compl
    change (B.map (cgWrongGraph h) + C.map (cgRightGraph h)) E = _
    rw [Measure.add_apply, Measure.map_apply hl hE, Measure.map_apply hr hE]
    have hB : cgWrongGraph h ⁻¹' E = S := by
      ext x
      change (x ∈ S ∧ (!h x) ≠ h x) ↔ _
      cases h x <;> simp
    have hC : cgRightGraph h ⁻¹' E = ∅ := by
      ext x
      change (x ∈ S ∧ h x ≠ h x) ↔ _
      simp
    rw [hB,hC,measure_empty,add_zero]
    exact withDensity_apply _ hS

noncomputable def cg_labelProbability {d : ℕ} (h : Vec d → Bool) (hm : Measurable h)
    (p : Vec d → ℝ) (hp : Measurable p) (hb : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ProbabilityMeasure (Vec d × Bool) := by
  let μ := cg_buildLabelLaw h p
  have H := (cg_buildLabelLaw_law h hm p hp hb).1
  refine ⟨μ,⟨?_⟩⟩
  change μ.map Prod.fst = gauss d at H
  have H' := congrFun (congrArg DFunLike.coe H) (univ : Set (Vec d))
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,show gauss d univ = 1 from measure_univ] at H'
  exact H'

theorem cg_label_null_risk_floor {d : ℕ} (Q : ProbabilityMeasure (Vec d × Bool))
    (h f : Vec d → Bool) (hh : Measurable h) (hf : Measurable f) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1/2)
    (hQ : IsLabelLaw (Q : Measure (Vec d × Bool)) h (fun _ => η)) :
    η ≤ risk (Q : Measure (Vec d × Bool)) f := by
  have hη : η ≤ 1 := by linarith
  have H := cg_native_paired_loss (Q : Measure (Vec d × Bool)) h f hh hf (fun _ => η)
    hQ measurable_const (fun _ => ⟨h0,hη⟩)
  have he := cg_native_labelLaw_risk _ h (fun _ => η) hQ measurable_const (fun _ => ⟨h0,hη⟩)
  simp at he
  rw [he] at H
  have hnon := integral_nonpos (μ := (gauss d).restrict {x | h x ≠ f x})
    (f := fun _ => 2*η-1) (fun _ => by change 2*η-1 ≤ 0; linarith)
  linarith

end CondGeoVerif
end CGSource39

-- CGProtocolDataOrder
section CGSource40

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_reorder {X H U W : Type*}
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace U] [MeasurableSpace W]
    (M : Measure X) (L : Measure H) (C : Measure U) (D : Measure W)
    [IsProbabilityMeasure M] [IsProbabilityMeasure L]
    [IsProbabilityMeasure C] [IsProbabilityMeasure D] :
    MeasurePreserving (fun p : (X × H) × (U × W) => ((p.2.1,(p.1.1,p.2.2)),p.1.2))
      ((M.prod L).prod (C.prod D)) ((C.prod (M.prod D)).prod L) := by
  have H1 : MeasurePreserving (Prod.swap : (X × H) × (U × W) → (U × W) × (X × H))
      ((M.prod L).prod (C.prod D)) ((C.prod D).prod (M.prod L)) := Measure.measurePreserving_swap
  have H2 := measurePreserving_prodAssoc C D (M.prod L)
  have H3 := (MeasurePreserving.id C).prod ((measurePreserving_prodAssoc D M L).symm MeasurableEquiv.prodAssoc)
  have H4 := (MeasurePreserving.id C).prod
    ((show MeasurePreserving (Prod.swap : W × X → X × W) (D.prod M) (M.prod D) from
      Measure.measurePreserving_swap).prod (MeasurePreserving.id L))
  have H5 := (measurePreserving_prodAssoc C (M.prod D) L).symm MeasurableEquiv.prodAssoc
  exact H5.comp (H4.comp (H3.comp (H2.comp H1)))

theorem cg_protocol_sample_order {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    (P : Measure X) (C : Measure U) (D : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure C] [IsProbabilityMeasure D] (m n : ℕ) :
    MeasurePreserving
      ((fun p : ((Fin m → X) × (Fin n → X)) × (U × W) =>
        ((p.2.1,(p.1.1,p.2.2)),p.1.2)) ∘ Prod.map
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => X)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => X) finSumFinEquiv.symm)) id)
      ((Measure.pi (fun _ : Fin (m+n) => P)).prod (C.prod D))
      ((C.prod ((Measure.pi (fun _ : Fin m => P)).prod D)).prod (Measure.pi (fun _ : Fin n => P))) := by
  exact (cg_protocol_reorder (Measure.pi (fun _ : Fin m => P))
    (Measure.pi (fun _ : Fin n => P)) C D).comp
      ((cg_protocol_split_samples P m n).prod (MeasurePreserving.id (C.prod D)))

end CondGeoVerif
end CGSource40

-- CGProtocolThreshold
section CGSource41

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

noncomputable def cg_protocol_threshold_event {d : ℕ} (V : IVerifier d) {U : Type}
    (hon : U → Strategy V) (n : ℕ) (t : ℝ) :
    Set ((U × cgProtocolRuns V) × (Fin n → Vec d × Bool)) :=
  {p | cg_protocol_accept V hon p.1 = true ∧
        t ≤ cg_holdoutMean (cg_protocol_loss (cg_protocol_pred V hon p.1)) p.2}

theorem cg_protocol_threshold_null {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (C : Measure U) [IsProbabilityMeasure C] (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2))
    (Q : ProbabilityMeasure (Vec d × Bool)) (h : Vec d → Bool) (hh : Measurable h)
    {η g : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1/2) (hg : 0 < g)
    (hQ : IsLabelLaw (Q : Measure (Vec d × Bool)) h (fun _ => η))
    (hp : ENNReal.ofReal (2/3) ≤ (C.prod ((sampleLaw Q V.m).prod (V.coins : Measure V.Ω)))
      {p | cg_protocol_accept V hon p = true}) :
    let n : ℕ := ⌈128*Real.log 24/g^2⌉₊
    ENNReal.ofReal (5/8) ≤
      ((C.prod ((sampleLaw Q V.m).prod (V.coins : Measure V.Ω))).prod (sampleLaw Q n))
      (cg_protocol_threshold_event V hon n (η-g/2)) := by
  intro n
  let M := C.prod ((sampleLaw Q V.m).prod (V.coins : Measure V.Ω))
  letI : IsProbabilityMeasure (sampleLaw Q V.m) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  obtain ⟨hn,htail⟩ := cg_holdout_size_arithmetic g hg
  have H := cg_holdout_test_lower M (Q : Measure _) (cg_protocol_accept V hon)
    (cg_protocol_accept_measurable V hon hHon) (fun u => cg_protocol_loss (cg_protocol_pred V hon u))
    (cg_protocol_joint_loss_measurable V hon hHon)
    (fun p => cg_protocol_loss_bounded (cg_protocol_pred V hon p))
    (n := n) hn (e := g/4) (by positivity) (η-g/2) (by
      intro p
      have hf : Measurable (cg_protocol_pred V hon p) :=
        (cg_protocol_pred_measurable V hon hHon).comp (measurable_const.prodMk measurable_id)
      rw [cg_protocol_loss_risk _ _ hf]
      have h := cg_label_null_risk_floor Q h _ hh hf hη0 hη1 hQ
      linarith)
  exact cg_protocol_lower_arithmetic (ENNReal.ofReal_le_ofReal htail) hp H

theorem cg_protocol_threshold_alt {d : ℕ} (V : IVerifier d) {U : Type} [MeasurableSpace U]
    (C : Measure U) [IsProbabilityMeasure C] (hon : U → Strategy V)
    (hHon : ∀ i : Fin V.R, Measurable (fun p : U × (Fin ((i:ℕ)+1) → V.Qs) => hon p.1 i p.2))
    (P : ProbabilityMeasure (Vec d × Bool)) (hP : GaussMarginal (P : Measure (Vec d × Bool))) (H : Set (Vec d → Bool))
    {η g ε : ℝ} (hg : 0 < g) (he : ε ≤ g/4)
    (hopt : opt (P : Measure _) H ≤ η-g) (hs : ISound V H ε (1/3)) :
    let n : ℕ := ⌈128*Real.log 24/g^2⌉₊
    ((C.prod ((sampleLaw P V.m).prod (V.coins : Measure V.Ω))).prod (sampleLaw P n))
      (cg_protocol_threshold_event V hon n (η-g/2)) ≤ ENNReal.ofReal (3/8) := by
  intro n
  let M := C.prod ((sampleLaw P V.m).prod (V.coins : Measure V.Ω))
  letI : IsProbabilityMeasure (sampleLaw P V.m) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  obtain ⟨hn,htail⟩ := cg_holdout_size_arithmetic g hg
  have E := cg_holdout_test_upper M (P : Measure _) (cg_protocol_accept V hon)
    (cg_protocol_accept_measurable V hon hHon) (fun u => cg_protocol_loss (cg_protocol_pred V hon u))
    (cg_protocol_joint_loss_measurable V hon hHon)
    (fun p => cg_protocol_loss_bounded (cg_protocol_pred V hon p))
    (n := n) hn (e := g/4) (by positivity) (η-g/2)
  apply cg_protocol_upper_arithmetic (ENNReal.ofReal_le_ofReal htail) _ E
  refine (measure_mono ?_).trans (cg_protocol_bad_prob V H hs P hP C hon hHon)
  intro p hp
  have hf : Measurable (cg_protocol_pred V hon p) :=
    (cg_protocol_pred_measurable V hon hHon).comp (measurable_const.prodMk measurable_id)
  refine ⟨hp.1,?_⟩
  have h := hp.2
  rw [cg_protocol_loss_risk _ _ hf] at h
  linarith

end CondGeoVerif

end CGSource41

-- CGProtocolReduction
section CGSource42

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_reduction {d : ℕ} (V : IVerifier d)
    (Q : ProbabilityMeasure (Vec d × Bool)) (h : Vec d → Bool) (hh : Measurable h)
    {η g ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1/2) (hg : 0 < g) (he : ε ≤ g/4)
    (hQ : IsLabelLaw (Q : Measure (Vec d × Bool)) h (fun _ => η))
    (H : Set (Vec d → Bool)) (hc : ICompleteAt V Q H ε (1/3)) (hs : ISound V H ε (1/3))
    {I : Type*} [MeasurableSpace I] (ν : ProbabilityMeasure I)
    (P : I → ProbabilityMeasure (Vec d × Bool))
    (hG : ∀ᵐ i ∂(ν : Measure I), GaussMarginal (P i : Measure (Vec d × Bool)))
    (hOpt : ∀ᵐ i ∂(ν : Measure I), opt (P i : Measure (Vec d × Bool)) H ≤ η - g)
    (hLaw : ∀ n, Measurable (fun i => sampleLaw (P i) n)) :
    let ell : ℕ := ⌈128*Real.log 24/g^2⌉₊
    let N := V.m + ell
    1/4 ≤ MarkovChainCLT.tvDist ((ν : Measure I).bind (fun i => sampleLaw (P i) N)) (sampleLaw Q N) := by
  intro ell N
  obtain ⟨mP,Ωp,mΩp,μp,hon,hHon,hacc⟩ := cg_protocol_null_accept_prob V Q H hc
  letI : MeasurableSpace Ωp := mΩp
  let X := Vec d × Bool
  let U := (Fin mP → X) × Ωp
  let C : Measure U := (sampleLaw Q mP).prod (μp : Measure Ωp)
  let W : Measure V.Ω := V.coins
  let A := cg_protocol_threshold_event V hon ell (η-g/2)
  have hA : MeasurableSet A := cg_protocol_threshold_event_measurable V hon hHon ell (η-g/2)
  letI : IsProbabilityMeasure (sampleLaw Q mP) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure C := by dsimp [C]; infer_instance
  letI : IsProbabilityMeasure W := V.coins.prop
  let order : ((Fin N → X) × (U × V.Ω)) → ((U × cgProtocolRuns V) × (Fin ell → X)) :=
    ((fun p : ((Fin V.m → X) × (Fin ell → X)) × (U × V.Ω) =>
      ((p.2.1,(p.1.1,p.2.2)),p.1.2)) ∘ Prod.map
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin V.m ⊕ Fin ell => X)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin V.m ⊕ Fin ell => X) finSumFinEquiv.symm)) id)
  have horder (R : ProbabilityMeasure X) :
      MeasurePreserving order ((sampleLaw R N).prod (C.prod W))
        ((C.prod ((sampleLaw R V.m).prod W)).prod (sampleLaw R ell)) :=
    cg_protocol_sample_order (R : Measure X) C W V.m ell
  let B := order ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (horder Q).measurable
  have hnull : ENNReal.ofReal (5/8) ≤ ((sampleLaw Q N).prod (C.prod W)) B := by
    rw [(horder Q).measure_preimage hA.nullMeasurableSet]
    apply cg_protocol_threshold_null V C hon hHon Q h hh hη0 hη1 hg hQ
    convert hacc using 1 <;> norm_num
  have halt : ∀ᵐ i ∂(ν : Measure I),
      ((sampleLaw (P i) N).prod (C.prod W)) B ≤ ENNReal.ofReal (3/8) := by
    filter_upwards [hG,hOpt] with i hiG hiOpt
    rw [(horder (P i)).measure_preimage hA.nullMeasurableSet]
    exact cg_protocol_threshold_alt V C hon hHon (P i) hiG H hg he hiOpt hs
  have hmix := cg_protocol_mixture_event_upper (ν : Measure I) (C.prod W)
    (fun i => sampleLaw (P i) N) (hLaw N).aemeasurable hB (ENNReal.ofReal (3/8)) halt
  letI : IsProbabilityMeasure (sampleLaw Q N) := by unfold sampleLaw; infer_instance
  letI : IsProbabilityMeasure ((ν : Measure I).bind (fun i => sampleLaw (P i) N)) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (hLaw N).aemeasurable]
    have h1 (i) : sampleLaw (P i) N univ = 1 := by unfold sampleLaw; exact measure_univ
    simp [h1]
  exact cg_protocol_tv_sep _ _ (C.prod W) hB hnull hmix

end CondGeoVerif

end CGSource42

-- CGProtocolHiddenFamily
section CGSource43

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_protocol_hiddenErr_bounds {k D : ℕ} {η : ℝ} (j : Fin 2)
    (e : Vec k → Vec k → ℝ) (heE : ∀ u, e u ∈ errorAllocs j η k)
    (V : Matrix (Fin D) (Fin k) ℝ) (x : Vec (k+D)) :
    0 ≤ hiddenErr e V x ∧ hiddenErr e V x ≤ 1 :=
  (heE (splitU x)).2.1 _

noncomputable def cg_protocol_hiddenFamily {k D : ℕ} {η : ℝ} (j : Fin 2)
    (f : Vec k → Bool) (hf : Measurable f) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun z : Vec k × Vec k => e z.1 z.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (V : Matrix (Fin D) (Fin k) ℝ) :
    ProbabilityMeasure (Vec (k+D) × Bool) :=
  cg_labelProbability (fun x => f (splitU x)) (hf.comp cg_splitU_continuous.measurable)
    (hiddenErr e V) (cg_hiddenErr_measurable he V) (cg_protocol_hiddenErr_bounds j e heE V)

theorem cg_protocol_hiddenFamily_law {k D : ℕ} {η : ℝ} (j : Fin 2)
    (f : Vec k → Bool) (hf : Measurable f) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun z : Vec k × Vec k => e z.1 z.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (V : Matrix (Fin D) (Fin k) ℝ) :
    IsLabelLaw (cg_protocol_hiddenFamily j f hf e he heE V : Measure (Vec (k+D) × Bool))
      (fun x => f (splitU x)) (hiddenErr e V) :=
  cg_buildLabelLaw_law (fun x => f (splitU x)) (hf.comp cg_splitU_continuous.measurable)
    (hiddenErr e V) (cg_hiddenErr_measurable he V) (cg_protocol_hiddenErr_bounds j e heE V)

set_option maxHeartbeats 650000 in
theorem cg_protocol_hidden_sample_measurable {k D : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (j : Fin 2) (f : Vec k → Bool) (hf : Measurable f) (e : Vec k → Vec k → ℝ)
    (he : Measurable (fun z : Vec k × Vec k => e z.1 z.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k)
    (Q : ProbabilityMeasure (Vec (k+D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (n : ℕ) :
    Measurable (fun V : Matrix (Fin D) (Fin k) ℝ => sampleLaw (cg_protocol_hiddenFamily j f hf e he heE V) n) := by
  let U := Matrix (Fin D) (Fin k) ℝ
  let X := Vec (k+D) × Bool
  let q : Measure X := Q
  let h (x : Vec (k+D)) := f (splitU x)
  let g (z : U × X) := cgLabelRatio h η (hiddenErr e z.1) z.2
  let B : ℝ := 1/η + 1/(1-η)
  have hh : Measurable h := hf.comp cg_splitU_continuous.measurable
  have hm : Measurable g := cg_joint_labelRatio he h hh η
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (z : U × X) : 0 ≤ g z ∧ g z ≤ B :=
    ⟨cg_labelRatio_nonneg h0 h1 (cg_protocol_hiddenErr_bounds j e heE z.1) z.2,
      cg_labelRatio_le h0 h1 (cg_protocol_hiddenErr_bounds j e heE z.1) z.2⟩
  let qn := Measure.pi (fun _ : Fin n => q)
  let G (z : U × (Fin n → X)) := ENNReal.ofReal (cgSampleDensity g n z.1 z.2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (cgSampleDensity_measurable g hm n)
  have H (V : U) : sampleLaw (cg_protocol_hiddenFamily j f hf e he heE V) n =
      qn.withDensity (fun x => G (V,x)) := by
    let P := cg_protocol_hiddenFamily j f hf e he heE V
    have hP := cg_labelLaw_withDensity (Q : Measure X) (P : Measure X) h hh h0 h1 (hiddenErr e V)
      (cg_hiddenErr_measurable he V) (cg_protocol_hiddenErr_bounds j e heE V) hQ
      (cg_protocol_hiddenFamily_law j f hf e he heE V)
    exact cg_pi_withDensity_real (Q : Measure X) (P : Measure X) (fun x => g (V,x))
      (hm.comp (measurable_const.prodMk measurable_id)) hB (fun x => hb (V,x)) hP
  simp_rw [H]
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [withDensity_apply _ hS]
  exact hG.lintegral_prod_right' (ν := qn.restrict S)

end CondGeoVerif
end CGSource43

-- CGProtocolComparator
section CGSource44

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_comparator {k D : ℕ} {η : ℝ} (j : Fin 2)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsContraction A)
    (e : Vec k → Vec k → ℝ) (he : Measurable (fun z : Vec k × Vec k => e z.1 z.2))
    (heE : ∀ u, e u ∈ errorAllocs j η k) (F : Set (Vec k → Bool)) (hgF : g ∈ F)
    (V : Matrix (Fin D) (Fin k) ℝ) (hV : V ∈ stiefel D k) :
    opt (cg_protocol_hiddenFamily j f hf e he heE V : Measure (Vec (k+D) × Bool))
      (projClass F (k+D)) ≤ η - gainOf e f g A := by
  let P := cg_protocol_hiddenFamily j f hf e he heE V
  let b (x : Vec (k+D)) := f (splitU x)
  let c := hiddenComp g A V
  let Φ (x : Vec (k+D)) := (splitU x, matVec Vᵀ (splitZ x))
  let G := gauss (k+D)
  let G₂ := (gauss k).prod (gauss k)
  have hmΦ : Measurable Φ := cg_splitU_continuous.measurable.prodMk
    ((cg_matVec_continuous Vᵀ).measurable.comp cg_splitZ_continuous.measurable)
  have hmap : G.map Φ = G₂ := cg_hidden_coordinates_map hV
  have hb : Measurable b := hf.comp cg_splitU_continuous.measurable
  have hc : Measurable c := by
    have H : c = frameRule g (cgHiddenFrame A V) := funext (cg_hiddenFrame_prediction g A V)
    rw [H]
    exact hg.comp (cg_matVec_continuous (cgHiddenFrame A V)ᵀ).measurable
  have hP := cg_protocol_hiddenFamily_law j f hf e he heE V
  have hbnd := cg_protocol_hiddenErr_bounds j e heE V
  have hbR : risk (P : Measure (Vec (k+D) × Bool)) b = η := by
    rw [cg_native_labelLaw_risk _ b _ hP (cg_hiddenErr_measurable he V) hbnd]
    change (∫ x, e (Φ x).1 (Φ x).2 ∂G) = η
    rw [← integral_map (f := fun z : Vec k × Vec k => e z.1 z.2) hmΦ.aemeasurable (by rw [hmap]; exact he.aestronglyMeasurable),hmap]
    have hi : Integrable (fun z : Vec k × Vec k => e z.1 z.2) G₂ :=
      Integrable.of_mem_Icc 0 1 he.aemeasurable (Filter.Eventually.of_forall (fun z => (heE z.1).2.1 z.2))
    rw [integral_prod _ hi]
    have hm (u : Vec k) : (∫ z, e u z ∂(gauss k)) = η := (heE u).2.2.1
    simp_rw [hm]
    simp
  have hcR : risk (P : Measure (Vec (k+D) × Bool)) b -
      risk (P : Measure (Vec (k+D) × Bool)) c = gainOf e f g A := by
    rw [cg_native_paired_loss _ b c hb hc _ hP (cg_hiddenErr_measurable he V) hbnd]
    have hs : MeasurableSet {x | b x ≠ c x} := (measurableSet_eq_fun hb hc).compl
    rw [← integral_indicator hs]
    let w (p : Vec k × Vec k) := (2*e p.1 p.2-1)*ind (Dfga f g A p.1 p.2)
    have hw : Measurable w := ((he.const_mul 2).sub_const 1).mul
      (cg_ind_measurable.comp (cg_Dfga_joint f g hf hg A))
    have E (x) : ({x | b x ≠ c x} : Set (Vec (k+D))).indicator
        (fun x => 2 * hiddenErr e V x - 1) x = w (Φ x) := by
      by_cases h : b x ≠ c x
      · rw [indicator_of_mem h]
        have hD : Dfga f g A (Φ x).1 (Φ x).2 = true := by
          simpa [Dfga,Φ,b,c,hiddenComp] using Ne.symm h
        simp [w,hD,ind,hiddenErr,Φ]
      · rw [indicator_of_notMem h]
        have hD : Dfga f g A (Φ x).1 (Φ x).2 = false := by
          simpa [Dfga,Φ,b,c,hiddenComp] using Eq.symm (not_not.mp h)
        simp [w,hD,ind]
    simp_rw [E]
    change (∫ x, w (Φ x) ∂G) = _
    rw [← integral_map (f := w) hmΦ.aemeasurable (by rw [hmap]; exact hw.aestronglyMeasurable),hmap]
    rfl
  have hC := cg_hiddenComp_proper hgF hA hV
  have hle : opt (P : Measure (Vec (k+D) × Bool)) (projClass F (k+D)) ≤
      risk (P : Measure (Vec (k+D) × Bool)) c := by
    exact ciInf_le (show BddBelow (Set.range (fun p : projClass F (k+D) =>
      risk (P : Measure (Vec (k+D) × Bool)) p)) from
      ⟨0,fun _ ⟨p,hp⟩ => hp ▸ ENNReal.toReal_nonneg⟩) ⟨c,hC⟩
  change opt (P : Measure (Vec (k+D) × Bool)) (projClass F (k+D)) ≤ _
  linarith

end CondGeoVerif
end CGSource44

-- CGProtocolGain
section CGSource45

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_gain_from_local {k : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) (j : Fin 2)
    (e : Vec k → Vec k → ℝ)
    (hme : Measurable (fun p : Vec k × Vec k => e p.1 p.2))
    (halloc : ∀ u, e u ∈ errorAllocs j η k) (ξ : ℝ)
    (happrox : ∀ u, Mprog j η (Dfga f g A u) - ξ ≤ ∫ z,
      e u z * ind (Dfga f g A u z) ∂(gauss k))
    (hM : Measurable (fun u => Mprog j η (Dfga f g A u))) :
    Jprog j f g A η - 2*ξ ≤ gainOf e f g A := by
  let μ := gauss k
  let D (p : Vec k × Vec k) := ind (Dfga f g A p.1 p.2)
  let W (p : Vec k × Vec k) := e p.1 p.2 * D p
  let F (u : Vec k) := Mprog j η (Dfga f g A u)
  have hD : Measurable D := (Measurable.of_discrete : Measurable ind).comp (cg_Dfga_joint f g hf hg A)
  have hW : Measurable W := hme.mul hD
  have hbD (p : Vec k × Vec k) : 0 ≤ D p ∧ D p ≤ 1 := cg_ind_bounds _
  have hbW (p : Vec k × Vec k) : 0 ≤ W p ∧ W p ≤ 1 := by
    have H := (halloc p.1).2.1 p.2
    exact ⟨mul_nonneg H.1 (hbD p).1,
      (mul_le_mul H.2 (hbD p).2 (hbD p).1 zero_le_one).trans_eq (mul_one _)⟩
  have hbound (f : Vec k × Vec k → ℝ) (hm : Measurable f) (hb : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
      Integrable f (μ.prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs,abs_of_nonneg (hb p).1]
    exact (hb p).2
  have hDi : Integrable D (μ.prod μ) := hbound D hD hbD
  have hWi : Integrable W (μ.prod μ) := hbound W hW hbW
  have hFi : Integrable F μ := cg_bounded_alloc_integrable hM (fun u =>
    cg_Mprog_bounds j h0 h1 ((cg_Dfga_joint f g hf hg A).comp (measurable_const.prodMk measurable_id)))
  have hIn (u : Vec k) : (∫ z, D (u,z) ∂μ) = (μ {z | Dfga f g A u z = true}).toReal := by
    let B : Set (Vec k) := {z | Dfga f g A u z = true}
    have hB : MeasurableSet B :=
      ((cg_Dfga_joint f g hf hg A).comp (measurable_const.prodMk measurable_id))
        (measurableSet_singleton true)
    have H (z : Vec k) : D (u,z) = B.indicator (fun _ => (1:ℝ)) z := by
      by_cases hz : Dfga f g A u z = true
      · simp [D,B,ind,hz]
      · have hz' : Dfga f g A u z = false := Bool.eq_false_of_not_eq_true hz
        simp [D,B,ind,hz']
    simp_rw [H]
    rw [integral_indicator hB,setIntegral_const]
    simp [Measure.real,B]
  have hG : gainOf e f g A = ∫ p, 2 * W p - D p ∂(μ.prod μ) := by
    unfold gainOf
    apply integral_congr_ae
    filter_upwards [] with p
    dsimp [W,D]
    ring
  have hJ : Jprog j f g A η = ∫ u, 2*F u - (∫ z, D (u,z) ∂μ) ∂μ := by
    unfold Jprog
    simp_rw [hIn]
    rfl
  have hi : Integrable (fun p => 2 * W p - D p) (μ.prod μ) := (hWi.const_mul 2).sub hDi
  rw [hG,hJ,integral_prod _ hi]
  have hsection (u : Vec k) :
      (∫ z, 2*W (u,z)-D (u,z) ∂μ) = 2*(∫ z, W (u,z) ∂μ)-(∫ z,D (u,z) ∂μ) := by
    have di : Integrable (fun z => D (u,z)) μ :=
      cg_bounded_alloc_integrable (hD.comp (measurable_const.prodMk measurable_id)) (fun z => hbD (u,z))
    have wi : Integrable (fun z => W (u,z)) μ :=
      cg_bounded_alloc_integrable (hW.comp (measurable_const.prodMk measurable_id)) (fun z => hbW (u,z))
    rw [integral_sub (wi.const_mul 2) di,integral_const_mul]
  simp_rw [hsection]
  have integrableD := hDi.integral_prod_left
  have integrableW := hWi.integral_prod_left
  have L : Integrable (fun u => 2*F u - (∫ z, D (u,z) ∂μ)) μ := (hFi.const_mul 2).sub integrableD
  rw [← show (∫ _ : Vec k, (2*ξ) ∂μ) = 2*ξ by simp, ← integral_sub L (integrable_const _)]
  apply integral_mono (L.sub (integrable_const _)) ((integrableW.const_mul 2).sub integrableD)
  intro u
  change 2*F u - (∫ z, D (u,z) ∂μ) - 2*ξ ≤
    2*(∫ z, W (u,z) ∂μ) - (∫ z, D (u,z) ∂μ)
  exact by linarith [happrox u]

end CondGeoVerif
end CGSource45

-- CGProtocolAllocation
section CGSource46

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_obj_le_add_dist {k : ℕ} (D : Vec k → Bool) (hD : Measurable D)
    (e a : Vec k → ℝ) (he : Measurable e) (ha : Measurable a)
    (heB : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (haB : ∀ z, 0 ≤ a z ∧ a z ≤ 1) :
    cgObj D e ≤ cgObj D a +
      dist ((cg_bounded_alloc_integrable he heB).toL1 e)
        ((cg_bounded_alloc_integrable ha haB).toL1 a) := by
  let eL := (cg_bounded_alloc_integrable he heB).toL1 e
  let aL := (cg_bounded_alloc_integrable ha haB).toL1 a
  change cgObj D e ≤ cgObj D a + dist eL aL
  have H : dist eL aL = ∫ z, |e z - a z| ∂(gauss k) := by
    rw [dist_edist, show edist eL aL = ∫⁻ z, edist (e z) (a z) ∂(gauss k) from
      Integrable.edist_toL1_toL1 e a _ _]
    change (∫⁻ z, edist (e z) (a z) ∂(gauss k)).toReal = ∫ z, |(e-a) z| ∂(gauss k)
    simp_rw [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_enorm ((cg_bounded_alloc_integrable he heB).sub
      (cg_bounded_alloc_integrable ha haB)).aestronglyMeasurable]
    simp only [Pi.sub_apply, edist_eq_enorm_sub]
  rw [H]
  apply sub_le_iff_le_add'.mp
  unfold cgObj
  rw [← integral_sub (cg_bounded_obj_integrable he heB hD) (cg_bounded_obj_integrable ha haB hD)]
  apply integral_mono ((cg_bounded_obj_integrable he heB hD).sub (cg_bounded_obj_integrable ha haB hD))
    (((cg_bounded_alloc_integrable he heB).sub (cg_bounded_alloc_integrable ha haB)).abs)
  intro x
  change e x * ind (D x) - a x * ind (D x) ≤ |e x - a x|
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_abs_self (e x - a x)) (cg_ind_bounds _).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (cg_ind_bounds _).2)

set_option maxHeartbeats 850000 in
theorem cg_protocol_alloc_countable {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ a : ℕ → Vec k → ℝ, (∀ l, a l ∈ errorAllocs j η k) ∧
      ∀ (D : Vec k → Bool), Measurable D → Mprog j η D = ⨆ l, cgObj D (a l) := by
  classical
  let F := errorAllocs j η k
  let T (a : F) : Vec k →₁[gauss k] ℝ := (cg_bounded_alloc_integrable a.2.1 a.2.2.1).toL1 a.1
  let R := Set.range T
  let t₀ : F := ⟨fun _ => η, cg_const_alloc j h0 h1⟩
  letI : Nonempty R := ⟨⟨T t₀,⟨t₀,rfl⟩⟩⟩
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  letI : SecondCountableTopology (Vec k →₁[gauss k] ℝ) := Lp.SecondCountableTopology
  let p := denseSeq R
  let s (l : ℕ) : F := Classical.choose (p l).property
  have hs (l) : T (s l) = (p l).val := Classical.choose_spec (p l).property
  let a (l : ℕ) := (s l).val
  refine ⟨a,(fun l => (s l).property),?_⟩
  intro D hD
  have B : BddAbove (range (fun l => cgObj D (a l))) :=
    ⟨1,fun _ ⟨l,hl⟩ => hl ▸ (cg_obj_range (s l).2.1 (s l).2.2.1 hD).2⟩
  apply le_antisymm
  · have hNon : (cgObj D '' F).Nonempty := ⟨cgObj D t₀,⟨t₀,t₀.property,rfl⟩⟩
    change sSup (cgObj D '' F) ≤ _
    apply csSup_le hNon
    rintro _ ⟨v,hv,rfl⟩
    let x : F := ⟨v,hv⟩
    by_contra! h
    let y : R := ⟨T x,⟨x,rfl⟩⟩
    let r := cgObj D v - ⨆ l, cgObj D (a l)
    have hr : r > 0 := sub_pos.mpr h
    obtain ⟨l,hl⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq R) y r hr
    change dist (T x) (p l).val < r at hl
    rw [← hs l] at hl
    have H := cg_protocol_obj_le_add_dist D hD v (a l) hv.1 (s l).2.1 hv.2.1 (s l).2.2.1
    change cgObj D v ≤ cgObj D (a l) + dist (T x) (T (s l)) at H
    have H' := le_ciSup B l
    dsimp [r] at hl
    linarith
  · apply ciSup_le
    intro l
    exact le_csSup (cg_Mprog_bdd j η hD) ⟨a l,(s l).property,rfl⟩

set_option maxHeartbeats 850000 in
theorem cg_protocol_measurable_alloc {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Vec k → Vec k → Bool) (hD : Measurable (fun z : Vec k × Vec k => D z.1 z.2))
    (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : Vec k → Vec k → ℝ, Measurable (fun p : Vec k × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (D u) - ξ ≤ ∫ z, e u z * ind (D u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (D u)) := by
  classical
  obtain ⟨a,ha,haSup⟩ := cg_protocol_alloc_countable j h0 h1 (k := k)
  let score (l : ℕ) (u : Vec k) := cgObj (D u) (a l)
  have hp (l : ℕ) : Measurable (score l) := by
    have H : Measurable (fun p : Vec k × Vec k => a l p.2 * ind (D p.1 p.2)) :=
      ((ha l).1.comp measurable_snd).mul (cg_ind_measurable.comp hD)
    exact (H.stronglyMeasurable.integral_prod_right' (ν := gauss k)).measurable
  have hm (u : Vec k) : Mprog j η (D u) = ⨆ l, score l u :=
    haSup _ (hD.comp (measurable_const.prodMk measurable_id))
  have hm' : Measurable (fun u => Mprog j η (D u)) := by
    simp_rw [hm]
    exact Measurable.iSup hp
  let good (u : Vec k) (l : ℕ) : Prop := Mprog j η (D u) - ξ < score l u
  have hex (u : Vec k) : ∃ l, good u l := by
    dsimp [good]
    rw [hm]
    by_contra! H
    have h := ciSup_le H
    linarith
  let ix (u : Vec k) := Nat.find (hex u)
  have hix : Measurable ix :=
    measurable_find hex (fun l => measurableSet_lt (hm'.sub_const ξ) (hp l))
  let e (u z : Vec k) := a (ix u) z
  refine ⟨⟨e,?_,fun u => ⟨ha (ix u),(Nat.find_spec (hex u)).le⟩⟩,hm'⟩
  have hfun : Measurable (fun p : ℕ × Vec k => a p.1 p.2) :=
    measurable_from_prod_countable_right (fun l => (ha l).1)
  exact hfun.comp ((hix.comp measurable_fst).prodMk measurable_snd)

end CondGeoVerif
end CGSource46

-- CGProtocolHaarLaw
section CGSource47

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel TopologicalSpace
open scoped ENNReal Matrix

namespace CondGeoVerif

theorem cg_orthogonalGroup_compact (D : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin D) ℝ : Set (Matrix (Fin D) (Fin D) ℝ)) := by
  let G := (Matrix.orthogonalGroup (Fin D) ℝ : Set (Matrix (Fin D) (Fin D) ℝ))
  have hclosed : IsClosed G := by
    have H := isClosed_eq ((continuous_id.matrix_transpose).matrix_mul continuous_id :
      Continuous (fun X : Matrix (Fin D) (Fin D) ℝ => Xᵀ*X)) (continuous_const (y := (1 : Matrix (Fin D) (Fin D) ℝ)))
    convert H using 1
    ext X
    exact Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ
  let B : Set (Matrix (Fin D) (Fin D) ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Icc (-1 : ℝ) 1))
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  apply hB.of_isClosed_subset hclosed
  intro X hx
  intro i hi j hj
  have H (j : Fin D) : ∑ i, (X i j)^2 = 1 := by
    have hv := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).mp hx) j) j
    simpa [Matrix.mul_apply,pow_two] using hv
  have hii : (X i j)^2 ≤ 1 := H j ▸
    Finset.single_le_sum (f := fun i => (X i j)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  exact ⟨by nlinarith,by nlinarith⟩

set_option maxHeartbeats 850000 in
theorem cg_exists_rotInvStiefelLaw {D k : ℕ} (hkD : k ≤ D) :
    ∃ ν : ProbabilityMeasure (Matrix (Fin D) (Fin k) ℝ),
      IsRotInvStiefelLaw (ν : Measure (Matrix (Fin D) (Fin k) ℝ)) := by
  classical
  let G := Matrix.orthogonalGroup (Fin D) ℝ
  let X := Matrix (Fin D) (Fin k) ℝ
  letI : BorelSpace X := inferInstanceAs (BorelSpace (Fin D → Fin k → ℝ))
  letI : BorelSpace (Matrix (Fin k) (Fin k) ℝ) := inferInstanceAs (BorelSpace (Fin k → Fin k → ℝ))
  let U := coordFrame D k
  have hU : Uᵀ*U = 1 := cg_corr_coord_stiefel hkD
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : IsTopologicalGroup G := {
    continuous_mul := continuous_induced_rng.mpr
      ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd))
    continuous_inv := continuous_induced_rng.mpr
      continuous_subtype_val.matrix_transpose
  }
  letI : CompactSpace G := isCompact_iff_compactSpace.mp (cg_orthogonalGroup_compact D)
  let K : PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let m := Measure.haarMeasure K
  letI : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self⟩
  let F (O : G) : X := (O : Matrix (Fin D) (Fin D) ℝ) * U
  have hF : Measurable F := (continuous_subtype_val.matrix_mul continuous_const).measurable
  let ν : ProbabilityMeasure X := ⟨m.map F, Measure.isProbabilityMeasure_map hF.aemeasurable⟩
  refine ⟨ν,?_,?_⟩
  · have hs : MeasurableSet (stiefel D k) := by
      unfold stiefel
      exact (isClosed_eq
        ((continuous_id.matrix_transpose).matrix_mul continuous_id :
          Continuous (fun X : Matrix (Fin D) (Fin k) ℝ => Xᵀ*X)) continuous_const).measurableSet
    change m.map F (stiefel D k)ᶜ = 0
    rw [Measure.map_apply hF hs.compl]
    suffices F ⁻¹' (stiefel D k)ᶜ = ∅ by simp [this]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro O h
    apply h
    have hc := (Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).mp O.prop
    change ((O : Matrix (Fin D) (Fin D) ℝ)*U)ᵀ * ((O : Matrix (Fin D) (Fin D) ℝ)*U) = 1
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc ((O : Matrix (Fin D) (Fin D) ℝ)ᵀ),hc,Matrix.one_mul,hU]
  · intro O hO
    let o : G := ⟨O,hO⟩
    have hL : Measurable (fun V : X => O*V) := (continuous_const.matrix_mul continuous_id).measurable
    change (m.map F).map (fun V => O*V) = m.map F
    rw [Measure.map_map hL hF]
    have H : ((fun V : X => O*V) ∘ F) = F ∘ (fun q : G => o*q) := by
      funext q
      change O * ((q : Matrix (Fin D) (Fin D) ℝ)*U) =
        (O*(q : Matrix (Fin D) (Fin D) ℝ))*U
      rw [Matrix.mul_assoc]
    rw [H,← Measure.map_map hF (measurable_const_mul o),map_mul_left_eq_self m o]

end CondGeoVerif
end CGSource47

-- CGChaosNorm
section CGSource48

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_opNorm_eq_euclidean {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) :
    opNorm R = ‖R.toEuclideanLin.toContinuousLinearMap‖ := by
  let L : Vec n →L[ℝ] Vec m := R.toEuclideanLin.toContinuousLinearMap
  have H (x : Vec n) : L x = matVec R x := Matrix.toEuclideanLin_apply R x
  let I := {v : Vec n // ‖v‖ ≤ 1}
  have hb : ∀ v : I, ‖matVec R v.val‖ ≤ ‖L‖ := by
    intro v
    rw [← H]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) v.2)
  have hbd : BddAbove (Set.range fun v : I => ‖matVec R v.val‖) :=
    ⟨‖L‖,by rintro _ ⟨v,rfl⟩; exact hb v⟩
  letI : Nonempty I := ⟨⟨0,by simp⟩⟩
  have hc (v : I) : ‖L v.val‖ ≤ opNorm R := by rw [H]; exact le_ciSup hbd v
  apply le_antisymm (ciSup_le hb)
  refine L.opNorm_le_bound ((norm_nonneg (L 0)).trans (hc ⟨0,by simp⟩)) ?_
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    dsimp [y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_cancel₀ hnorm.ne']
  have hh := hc ⟨y,hy⟩
  change ‖L (‖x‖⁻¹ • x)‖ ≤ opNorm R at hh
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnorm.le),
    ← div_eq_inv_mul] at hh
  exact (div_le_iff₀ hnorm).mp hh

end CondGeoVerif
end CGSource48

-- CGChaosGenerating
section CGSource49

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace CondGeoVerif

theorem cg_gauss_inner_law {k : ℕ} (a : Vec k) :
    (gauss k).map (fun x => ⟪a,x⟫) = gaussianReal 0 (‖a‖^2).toNNReal := by
  let L : StrongDual ℝ (Vec k) := innerSL ℝ a
  change (stdGaussian (Vec k)).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  dsimp [L]
  rw [innerSL_apply_norm]

theorem cg_gauss_inner_exp {k : ℕ} (a : Vec k) :
    (∫ x, Real.exp ⟪a,x⟫ ∂(gauss k)) = Real.exp (‖a‖^2/2) := by
  have H := mgf_gaussianReal (cg_gauss_inner_law a) 1
  simpa [mgf, Real.coe_toNNReal _ (sq_nonneg _), mul_comm, div_eq_mul_inv] using H

theorem cg_gauss_corr_mgf {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (a b : Vec k) :
    (∫ p, Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫) ∂(corrPair R)) =
      Real.exp ((‖a‖^2+‖b‖^2)/2 + ⟪a,matVec R b⟫) := by
  let B := sqrtGram R
  let T (p : Vec k × Vec k) := (p.1, matVec Rᵀ p.1 + matVec B p.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous B).measurable.comp measurable_snd))
  have hF : Measurable (fun p : Vec k × Vec k => Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫)) := by fun_prop
  change (∫ p, Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫) ∂(((gauss k).prod (gauss k)).map T)) = _
  rw [integral_map hT.aemeasurable hF.aestronglyMeasurable]
  have hpoint (p : Vec k × Vec k) :
      Real.exp (⟪a,(T p).1⟫ + ⟪b,(T p).2⟫) =
        Real.exp ⟪a + matVec R b,p.1⟫ * Real.exp ⟪matVec B b,p.2⟫ := by
    change Real.exp (⟪a,p.1⟫ + ⟪b,matVec Rᵀ p.1 + matVec B p.2⟫) = _
    have h1 : ⟪b,matVec Rᵀ p.1⟫ = ⟪matVec R b,p.1⟫ :=
      (cg_matVec_adjoint R b p.1).symm
    have h2 : ⟪b,matVec B p.2⟫ = ⟪matVec B b,p.2⟫ := by
      have hs : Bᵀ = B := cg_sqrtGram_symm R
      rw [cg_matVec_adjoint,hs]
    rw [← Real.exp_add, inner_add_left, inner_add_right, h1,h2]
    congr 1
    ring
  simp_rw [hpoint]
  have hprod :
      (∫ p : Vec k × Vec k, Real.exp ⟪a + matVec R b,p.1⟫ *
        Real.exp ⟪matVec B b,p.2⟫ ∂((gauss k).prod (gauss k))) =
        (∫ x, Real.exp ⟪a+matVec R b,x⟫ ∂(gauss k)) *
         (∫ x, Real.exp ⟪matVec B b,x⟫ ∂(gauss k)) :=
    integral_prod_mul (fun x : Vec k => Real.exp ⟪a+matVec R b,x⟫)
      (fun x : Vec k => Real.exp ⟪matVec B b,x⟫)
  rw [hprod,cg_gauss_inner_exp,cg_gauss_inner_exp,← Real.exp_add]
  congr 1
  have hbs : B * B = 1 - Rᵀ*R :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hR)
  have hRnorm : ‖matVec R b‖^2 = ⟪b,matVec (Rᵀ*R) b⟫ := by
    rw [← real_inner_self_eq_norm_sq,cg_matVec_adjoint,cg_matVec_mul]
  have hBnorm : ‖matVec B b‖^2 = ⟪b,matVec (1-Rᵀ*R) b⟫ := by
    rw [← real_inner_self_eq_norm_sq,cg_matVec_adjoint]
    change ⟪b,matVec Bᵀ (matVec B b)⟫ = _
    have ht : Bᵀ = B := cg_sqrtGram_symm R
    rw [ht,cg_matVec_mul,hbs]
  have hnorm : ‖matVec R b‖^2 + ‖matVec B b‖^2 = ‖b‖^2 := by
    rw [hRnorm,hBnorm,← inner_add_right,← real_inner_self_eq_norm_sq]
    congr 1
    have H : matVec (1 : Matrix (Fin k) (Fin k) ℝ) b = b := by simp [matVec]
    conv_rhs => rw [← H]
    ext i
    change (∑ j, (Rᵀ*R) i j * b j) + (∑ j, (1-Rᵀ*R) i j * b j) =
      ∑ j, (1 : Matrix (Fin k) (Fin k) ℝ) i j * b j
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← add_mul, Matrix.sub_apply]
    ring
  rw [norm_add_sq_real]
  linarith

/-- Normalized exponential vector for the Gaussian Hermite generating function. -/
noncomputable def cgExpVector {k : ℕ} (a x : Vec k) :=
  Real.exp (⟪a,x⟫ - ‖a‖^2/2)

theorem cg_gauss_expVector_mean {k : ℕ} (a : Vec k) :
    (∫ x, cgExpVector a x ∂(gauss k)) = 1 := by
  unfold cgExpVector
  simp_rw [Real.exp_sub]
  rw [integral_div,cg_gauss_inner_exp,div_self (Real.exp_ne_zero _)]

theorem cg_corr_expVector_inner {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (a b : Vec k) :
    (∫ p, cgExpVector a p.1 * cgExpVector b p.2 ∂(corrPair R)) =
       Real.exp ⟪a,matVec R b⟫ := by
  have H (p : Vec k × Vec k) : cgExpVector a p.1 * cgExpVector b p.2 =
      Real.exp (⟪a,p.1⟫ + ⟪b,p.2⟫) / Real.exp ((‖a‖^2+‖b‖^2)/2) := by
    unfold cgExpVector
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  simp_rw [H]
  rw [integral_div,cg_gauss_corr_mgf R hR,Real.exp_add]
  field_simp [Real.exp_ne_zero]

theorem cg_expVector_gauss_inner {k : ℕ} (a b : Vec k) :
    (∫ x, cgExpVector a x * cgExpVector b x ∂(gauss k)) = Real.exp ⟪a,b⟫ := by
  have H (x : Vec k) : cgExpVector a x * cgExpVector b x =
      Real.exp ⟪a+b,x⟫ / Real.exp ((‖a‖^2+‖b‖^2)/2) := by
    unfold cgExpVector
    rw [← Real.exp_add, ← Real.exp_sub, inner_add_left]
    congr 1
    ring
  simp_rw [H]
  rw [integral_div,cg_gauss_inner_exp, norm_add_sq_real]
  have hh : (‖a‖^2 + 2 * ⟪a,b⟫ + ‖b‖^2)/2 = (‖a‖^2+‖b‖^2)/2 + ⟪a,b⟫ := by ring
  rw [hh, Real.exp_add]
  field_simp [Real.exp_ne_zero]

end CondGeoVerif

end CGSource49

-- CGChaosConditionalGenerating
section CGSource50

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace CondGeoVerif

theorem cg_sqrtGram_norm_identity {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (b : Vec k) :
    ‖matVec R b‖^2 + ‖matVec (sqrtGram R) b‖^2 = ‖b‖^2 := by
  let B := sqrtGram R
  change ‖matVec R b‖^2 + ‖matVec B b‖^2 = ‖b‖^2
  have hbs : B * B = 1 - Rᵀ*R :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hR)
  have hRnorm : ‖matVec R b‖^2 = ⟪b,matVec (Rᵀ*R) b⟫ := by
    rw [← real_inner_self_eq_norm_sq,cg_matVec_adjoint,cg_matVec_mul]
  have hBnorm : ‖matVec B b‖^2 = ⟪b,matVec (1-Rᵀ*R) b⟫ := by
    rw [← real_inner_self_eq_norm_sq,cg_matVec_adjoint]
    have ht : Bᵀ = B := cg_sqrtGram_symm R
    rw [ht,cg_matVec_mul,hbs]
  rw [hRnorm,hBnorm,← inner_add_right,← real_inner_self_eq_norm_sq]
  congr 1
  have H : matVec (1 : Matrix (Fin k) (Fin k) ℝ) b = b := by simp [matVec]
  conv_rhs => rw [← H]
  ext i
  change (∑ j, (Rᵀ*R) i j * b j) + (∑ j, (1-Rᵀ*R) i j * b j) =
    ∑ j, (1 : Matrix (Fin k) (Fin k) ℝ) i j * b j
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← add_mul, Matrix.sub_apply]
  ring

theorem cg_gauss_conditional_expVector {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (b x : Vec k) :
    (∫ y, cgExpVector b (matVec Rᵀ x + matVec (sqrtGram R) y) ∂(gauss k)) =
      cgExpVector (matVec R b) x := by
  let B := sqrtGram R
  have hB : Bᵀ = B := cg_sqrtGram_symm R
  have he (y : Vec k) : cgExpVector b (matVec Rᵀ x + matVec B y) =
      Real.exp (⟪matVec R b,x⟫ - ‖b‖^2/2) * Real.exp ⟪matVec B b,y⟫ := by
    unfold cgExpVector
    rw [← Real.exp_add,inner_add_right, ← cg_matVec_adjoint,
      ← show ⟪matVec B b,y⟫ = ⟪b,matVec B y⟫ by rw [cg_matVec_adjoint,hB]]
    congr 1
    ring
  change (∫ y, cgExpVector b (matVec Rᵀ x + matVec B y) ∂(gauss k)) = _
  simp_rw [he]
  rw [integral_const_mul,cg_gauss_inner_exp,← Real.exp_add]
  unfold cgExpVector
  congr 1
  linarith [cg_sqrtGram_norm_identity R hR b]

end CondGeoVerif
end CGSource50

-- CGChaosNormalize
section CGSource51

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace CondGeoVerif

theorem cg_unit_opNorm_of_contraction {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) : opNorm R ≤ 1 := by
  rw [cg_opNorm_eq_euclidean]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro b
  change ‖matVec R b‖ ≤ 1*‖b‖
  rw [one_mul]
  have H := cg_sqrtGram_norm_identity R hR b
  nlinarith [sq_nonneg ‖matVec (sqrtGram R) b‖,norm_nonneg (matVec R b),norm_nonneg b]

theorem cg_contraction_of_unit_opNorm {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : opNorm R ≤ 1) : IsContraction R := by
  unfold IsContraction
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isHermitian_one).sub (Matrix.isHermitian_conjTranspose_mul_self R)
  · intro z
    let x : Vec k := WithLp.toLp 2 z
    have H := ContinuousLinearMap.le_of_opNorm_le _ ((cg_opNorm_eq_euclidean R).symm ▸ hR) x
    change ‖matVec R x‖ ≤ 1 * ‖x‖ at H
    rw [one_mul] at H
    have hV : matVec (1-Rᵀ*R) x = x - matVec Rᵀ (matVec R x) := by
      rw [cg_matVec_mul]
      ext i
      change ((1-Rᵀ*R) *ᵥ z) i = z i - ((Rᵀ*R) *ᵥ z) i
      simp [Matrix.sub_mulVec]
    have hnorm : 0 ≤ ⟪x,matVec (1-Rᵀ*R) x⟫ := by
      rw [hV,inner_sub_right,← cg_matVec_adjoint,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) H 2)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hnorm
    simpa [x,matVec,dotProduct_comm] using hnorm

theorem cg_opNorm_smul {k : ℕ} (a : ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    opNorm (a • R) = |a| * opNorm R := by
  simp_rw [cg_opNorm_eq_euclidean]
  have H : (a • R).toEuclideanLin.toContinuousLinearMap = a • R.toEuclideanLin.toContinuousLinearMap := by
    ext x i
    change (∑ j, (a * R i j) * x j) = a * (∑ j, R i j * x j)
    simp_rw [mul_assoc,Finset.mul_sum]
  rw [H,norm_smul,Real.norm_eq_abs]

theorem cg_gauss_normalize_cross {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (h0 : 0 < opNorm R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ S : Matrix (Fin k) (Fin k) ℝ,
      IsContraction S ∧ opNorm S = 1 ∧ r • S = R ∧ r = opNorm R := by
  let r := opNorm R
  let S := r⁻¹ • R
  have hS : opNorm S = 1 := by
    change opNorm (r⁻¹ • R) = _
    rw [cg_opNorm_smul, abs_of_nonneg (inv_nonneg.mpr h0.le)]
    exact inv_mul_cancel₀ h0.ne'
  refine ⟨r,h0,cg_unit_opNorm_of_contraction R hR,S,
    cg_contraction_of_unit_opNorm S hS.le,hS,?_,rfl⟩
  dsimp [S]
  rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]

end CondGeoVerif

end CGSource51

-- CGChaosSymmetric
section CGSource52

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_corrPair_swap {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) : (corrPair R).map Prod.swap = corrPair Rᵀ := by
  let U := coordFrame (k+k) k
  let W := cgHiddenFrame R (1 : Matrix (Fin k) (Fin k) ℝ)
  have hU : U ∈ stiefel (k+k) k := cg_corr_coord_stiefel (Nat.le_add_right k k)
  have hI : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ stiefel k k := by
    change (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1
    simp
  have hW : W ∈ stiefel (k+k) k := cg_hiddenFrame_stiefel hR hI
  have h1 : Uᵀ * W = R := cg_canonical_frame_cross R
  have h2 : Wᵀ * U = Rᵀ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using congrArg Matrix.transpose h1
  have hc := cg_frame_pair_map U W hU hW
  rw [h1] at hc
  rw [← hc, Measure.map_map measurable_swap
    ((cg_matVec_continuous Uᵀ).measurable.prodMk (cg_matVec_continuous Wᵀ).measurable)]
  change (gauss (k+k)).map (fun z => (matVec Wᵀ z,matVec Uᵀ z)) = corrPair Rᵀ
  rw [cg_frame_pair_map W U hW hU,h2]

theorem cg_corrPair_integral_swap {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (hS : Rᵀ = R) (f g : Vec k → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    (∫ p, f p.1 * g p.2 ∂(corrPair R)) = ∫ p, f p.2 * g p.1 ∂(corrPair R) := by
  have h := cg_corrPair_swap R hR
  rw [hS] at h
  have hme : Measurable (fun p : Vec k × Vec k => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫ p, f p.1 * g p.2 ∂(Measure.map Prod.swap (corrPair R)) := by rw [h]
    _ = _ := integral_map measurable_swap.aemeasurable hme.aestronglyMeasurable

end CondGeoVerif
end CGSource52

-- CGChaosHermiteBasis
section CGSource53

open Polynomial Submodule Set

namespace CondGeoVerif

noncomputable def cgHermiteSequence : Polynomial.Sequence ℝ where
  elems' n := (Polynomial.hermite n).map (Int.castRingHom ℝ)
  degree_eq' n := by
    rw [(Polynomial.hermite_monic n).degree_map,Polynomial.degree_hermite]

theorem cg_hermite_sequence_monic (n : ℕ) : (cgHermiteSequence n).Monic :=
  (Polynomial.hermite_monic n).map _

theorem cg_hermite_sequence_unit (n : ℕ) : IsUnit (cgHermiteSequence n).leadingCoeff := by
  have H := cg_hermite_sequence_monic n
  unfold Polynomial.Monic at H
  rw [H]
  exact isUnit_one

theorem cg_hermite_span_by_degree (m : ℕ) :
    span ℝ (cgHermiteSequence '' Iic m) = Polynomial.degreeLE ℝ m :=
  cgHermiteSequence.span_degreeLE (fun i _ => cg_hermite_sequence_unit i)

noncomputable def cgHermiteBasis : Module.Basis ℕ ℝ (Polynomial ℝ) :=
  cgHermiteSequence.basis cg_hermite_sequence_unit

theorem cg_hermiteBasis_value (n : ℕ) (x : ℝ) :
    (cgHermiteBasis n).eval x = aeval x (Polynomial.hermite n) := by
  simp [cgHermiteBasis, cgHermiteSequence, Polynomial.eval_map, Polynomial.aeval_def]

end CondGeoVerif
end CGSource53

-- CGChaosHermiteDerivative
section CGSource54

open Polynomial

namespace CondGeoVerif

theorem cg_hermite_from_generator (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (t*x - t^2/2)) 0 = aeval x (Polynomial.hermite n) := by
  let G (y : ℝ) := Real.exp (-(y^2/2))
  have H : (fun t : ℝ => Real.exp (t*x - t^2/2)) =
      (fun t : ℝ => Real.exp (x^2/2) * G (x-t)) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [H,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_sub n G x]
  simp only [sub_zero, smul_eq_mul, iteratedDeriv_eq_iterate, G]
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  have h : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  have he : Real.exp (x^2/2) * Real.exp (-(x^2/2)) = 1 := by simp [← Real.exp_add]
  linear_combination aeval x (Polynomial.hermite n) * Real.exp (x^2/2) *
    Real.exp (-(x^2/2)) * h + aeval x (Polynomial.hermite n) * he

end CondGeoVerif
end CGSource54

-- CGChaosHermiteExpectation
section CGSource55

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped ENNReal

namespace CondGeoVerif

theorem cg_hermite_generator_deriv_coeff (n : ℕ) (x : ℝ) :
    aeval x (Polynomial.hermite n) = ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => Real.exp (-(t^2/2))) 0 * x^(n-i) := by
  let G (t : ℝ) := Real.exp (-(t^2/2))
  have hG : ContDiffAt ℝ n G 0 := by dsimp [G]; fun_prop
  have he : ContDiffAt ℝ n (fun t : ℝ => Real.exp (x*t)) 0 := by fun_prop
  have H : (fun t : ℝ => Real.exp (t*x - t^2/2)) = (fun t => G t * Real.exp (x*t)) := by
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← cg_hermite_from_generator, H, iteratedDeriv_fun_mul hG he]
  simp [G]

set_option maxHeartbeats 600000 in
theorem cg_hermite_expectation_eq_normalized_mgf_deriv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    (∫ x, aeval (X x) (Polynomial.hermite n) ∂μ) =
      iteratedDeriv n (fun t : ℝ => Real.exp (-(t^2/2)) * mgf X μ t) 0 := by
  let G (t : ℝ) := Real.exp (-(t^2/2))
  have hG : ContDiffAt ℝ n G 0 := by dsimp [G]; fun_prop
  have hM : ContDiffAt ℝ n (mgf X μ) 0 := (analyticAt_mgf hX).contDiffAt
  change _ = iteratedDeriv n (fun t => G t * mgf X μ t) 0
  rw [iteratedDeriv_fun_mul hG hM]
  simp_rw [cg_hermite_generator_deriv_coeff]
  have hi (i : ℕ) :
      Integrable (fun x => (n.choose i : ℝ) * iteratedDeriv i G 0 * X x^(n-i)) μ :=
    (integrable_pow_of_mem_interior_integrableExpSet hX (n-i)).const_mul _
  have HE :
      (∫ x, ∑ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * iteratedDeriv i G 0 * X x^(n-i) ∂μ) =
      ∑ i ∈ Finset.range (n+1), ∫ x,
        (n.choose i : ℝ) * iteratedDeriv i G 0 * X x^(n-i) ∂μ :=
    integral_finset_sum _ (fun i _ => hi i)
  change (∫ x, ∑ i ∈ Finset.range (n+1),
    (n.choose i : ℝ) * iteratedDeriv i G 0 * X x^(n-i) ∂μ) = _
  rw [HE]
  simp_rw [iteratedDeriv_mgf_zero hX, integral_const_mul, Pi.pow_apply]

theorem cg_hermite_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    Integrable (fun x => aeval (X x) (Polynomial.hermite n)) μ := by
  simp_rw [cg_hermite_generator_deriv_coeff]
  exact integrable_finset_sum _ (fun i _ =>
    (integrable_pow_of_mem_interior_integrableExpSet hX (n-i)).const_mul _)

theorem cg_hermite_scalar_channel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {r : ℝ} (hr : r^2 ≤ 1) (x : ℝ)
    (hX : μ.map X = gaussianReal (r*x) (1-r^2).toNNReal)
    (n : ℕ) :
    (∫ y, aeval (X y) (Polynomial.hermite n) ∂μ) =
      r^n * aeval x (Polynomial.hermite n) := by
  have hD : ∀ t : ℝ, Integrable (fun y => Real.exp (t*X y)) μ := by
    intro t
    have H := mgf_gaussianReal hX t
    have hpos : 0 < mgf X μ t := H.symm ▸ Real.exp_pos _
    have hne : μ ≠ 0 := fun h => by simp [h] at hpos
    letI : NeZero μ := ⟨hne⟩
    exact mgf_pos_iff.mp hpos
  have hdom : integrableExpSet X μ = univ := eq_univ_of_forall hD
  rw [cg_hermite_expectation_eq_normalized_mgf_deriv (by simp [hdom]), ← cg_hermite_from_generator]
  let F (t : ℝ) := Real.exp (t*x-t^2/2)
  have he : ContDiff ℝ n F := by dsimp [F]; fun_prop
  have hm : (fun t : ℝ => Real.exp (-(t^2/2)) * mgf X μ t) = fun t => F (r*t) := by
    funext t
    rw [mgf_gaussianReal hX,← Real.exp_add]
    dsimp [F]
    rw [max_eq_left (sub_nonneg.mpr hr)]
    congr 1
    ring
  change iteratedDeriv n (fun t : ℝ => Real.exp (-(t^2/2)) * mgf X μ t) 0 =
    r^n * iteratedDeriv n F 0
  rw [hm, iteratedDeriv_comp_const_mul he]
  simp

end CondGeoVerif
end CGSource55

-- CGChaosTensorEigen
section CGSource56

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace CondGeoVerif

abbrev cgScalarCorr (k : ℕ) (r : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  r • 1

theorem cg_matVec_scalarCorr (k : ℕ) (r : ℝ) (x : Vec k) :
    matVec (cgScalarCorr k r) x = r • x := by
  ext i
  classical
  change (∑ j, (r * (1 : Matrix (Fin k) (Fin k) ℝ) i j) * x j) = r*x i
  simp [Matrix.one_apply,mul_ite,ite_mul]

theorem cg_scalarCorr_symm (k : ℕ) (r : ℝ) :
    (cgScalarCorr k r)ᵀ = cgScalarCorr k r := by
  simp

theorem cg_scalarCorr_sub_gram (k : ℕ) (r : ℝ) :
    1 - (cgScalarCorr k r)ᵀ * cgScalarCorr k r = cgScalarCorr k (1-r^2) := by
  rw [cg_scalarCorr_symm]
  change 1 - (r • (1 : Matrix (Fin k) (Fin k) ℝ)) * (r • 1) = (1-r^2) • 1
  rw [Matrix.smul_mul,Matrix.mul_smul,mul_one,smul_smul,← one_smul ℝ (1 : Matrix (Fin k) (Fin k) ℝ)]
  simp [sub_smul,pow_two]

theorem cg_pos_scalarCorr (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (0 : Matrix (Fin k) (Fin k) ℝ) ≤ cgScalarCorr k r := by
  exact smul_nonneg hr zero_le_one

theorem cg_scalarCorr_contraction (k : ℕ) {r : ℝ} (hr : r^2 ≤ 1) :
    IsContraction (cgScalarCorr k r) := by
  unfold IsContraction
  rw [cg_scalarCorr_sub_gram]
  exact Matrix.nonneg_iff_posSemidef.mp (cg_pos_scalarCorr k (sub_nonneg.mpr hr))

theorem cg_scalarCorr_sqrtGram (k : ℕ) {r : ℝ} (hr : r^2 ≤ 1) :
    sqrtGram (cgScalarCorr k r) = cgScalarCorr k (Real.sqrt (1-r^2)) := by
  unfold sqrtGram
  rw [cg_scalarCorr_sub_gram]
  apply CFC.sqrt_unique _ (cg_pos_scalarCorr k (Real.sqrt_nonneg _))
  change ((Real.sqrt (1-r^2)) • (1 : Matrix (Fin k) (Fin k) ℝ)) *
    ((Real.sqrt (1-r^2)) • (1 : Matrix (Fin k) (Fin k) ℝ)) = (1-r^2) • 1
  rw [Matrix.smul_mul,Matrix.mul_smul,mul_one,smul_smul,← pow_two,Real.sq_sqrt (sub_nonneg.mpr hr)]

noncomputable def cgHermite (n : ℕ) (x : ℝ) : ℝ :=
  aeval x (Polynomial.hermite n)

noncomputable def cgTensorHermite {k : ℕ} (a : Fin k → ℕ) (x : Vec k) : ℝ :=
  ∏ i, cgHermite (a i) (x i)

theorem cg_hermite_measurable (n : ℕ) : Measurable (cgHermite n) :=
  (Polynomial.continuous_aeval _).measurable

theorem cg_tensorHermite_measurable {k : ℕ} (a : Fin k → ℕ) : Measurable (cgTensorHermite a) := by
  unfold cgTensorHermite
  exact Finset.measurable_prod _ fun i _ =>
    (cg_hermite_measurable _).comp (PiLp.continuous_apply 2 (fun _:Fin k => ℝ) i).measurable

theorem cg_affine_standardGaussian (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal 0 1).map (fun y => m + Real.sqrt v * y) = gaussianReal m v.toNNReal := by
  have H := Measure.map_map
    (by fun_prop : Measurable (fun z : ℝ => m+z))
    (by fun_prop : Measurable (fun y : ℝ => Real.sqrt v*y))
    (μ := gaussianReal 0 1)
  change (gaussianReal 0 1).map ((fun z : ℝ => m+z) ∘ (fun y : ℝ => Real.sqrt v*y)) =
    gaussianReal m v.toNNReal
  rw [← H,gaussianReal_map_const_mul,gaussianReal_map_const_add]
  simp [Real.sq_sqrt hv, Real.toNNReal_of_nonneg hv]

theorem cg_scalarHermite_mean {r : ℝ} (hr : r^2 ≤ 1) (n : ℕ) (x : ℝ) :
    (∫ y, cgHermite n (r*x + Real.sqrt (1-r^2)*y) ∂(gaussianReal 0 1)) =
      r^n * cgHermite n x :=
  cg_hermite_scalar_channel hr x (cg_affine_standardGaussian (r*x) (sub_nonneg.mpr hr)) n

set_option maxHeartbeats 650000 in
theorem cg_tensorHermite_eigen {k : ℕ} {r : ℝ} (hr : r^2 ≤ 1)
    (a : Fin k → ℕ) (x : Vec k) :
    (∫ y, cgTensorHermite a (matVec (cgScalarCorr k r)ᵀ x +
      matVec (sqrtGram (cgScalarCorr k r)) y) ∂(gauss k)) =
      r^(∑ i, a i) * cgTensorHermite a x := by
  rw [cg_scalarCorr_symm,cg_scalarCorr_sqrtGram k hr]
  simp_rw [cg_matVec_scalarCorr]
  let F (i : Fin k) (z : ℝ) := cgHermite (a i) (r*x i+Real.sqrt (1-r^2)*z)
  have he (y : Vec k) : cgTensorHermite a (r • x + Real.sqrt (1-r^2) • y) = ∏ i, F i (y i) := rfl
  simp_rw [he]
  have hme : Measurable (fun y : Vec k => ∏ i, F i (y i)) := by
    refine Finset.measurable_prod _ fun i _ => (cg_hermite_measurable _).comp ?_
    dsimp [F]
    fun_prop
  change (∫ y : Vec k, ∏ i, F i (y i) ∂(stdGaussian (Vec k))) = _
  rw [← map_pi_eq_stdGaussian, integral_map
    (PiLp.continuous_toLp 2 (fun _:Fin k => ℝ)).measurable.aemeasurable hme.aestronglyMeasurable]
  change (∫ y : Fin k → ℝ, ∏ i, F i (y i) ∂Measure.pi (fun _ : Fin k => gaussianReal 0 1)) = _
  rw [integral_fintype_prod_eq_prod]
  simp_rw [F, cg_scalarHermite_mean hr,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rfl

end CondGeoVerif
end CGSource56

-- CGChaosTransformUnique
section CGSource57

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_charFun_inner_projection {k : ℕ} (μ : Measure (Vec k)) (a : Vec k) :
    charFun (μ.map (fun x => ⟪a,x⟫)) (1:ℝ) = charFun μ a := by
  rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp [real_inner_comm a]

/-- Finite measures with all exponential moments are determined by their
real exponential transform on the ambient Euclidean space. -/
theorem cg_measure_ext_gauss_transform {k : ℕ} {μ ν : Measure (Vec k)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ a : Vec k, Integrable (fun x => Real.exp ⟪a,x⟫) μ)
    (hEq : ∀ a : Vec k, (∫ x, Real.exp ⟪a,x⟫ ∂μ) = ∫ x, Real.exp ⟪a,x⟫ ∂ν) :
    μ = ν := by
  have hm : μ.real univ = ν.real univ := by simpa [Measure.real] using hEq 0
  have hz : μ = 0 ↔ ν = 0 := by
    have H := congrArg ENNReal.ofReal hm
    simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_toReal (measure_ne_top ν _)] at H
    simpa only [← Measure.measure_univ_eq_zero] using H.congr_left
  apply Measure.ext_of_charFun
  funext a
  let X (x : Vec k) := ⟪a,x⟫
  have hmX : Measurable X := by dsimp [X]; fun_prop
  have hscale (t : ℝ) (x : Vec k) : t * X x = ⟪t • a,x⟫ := by
    simp [X,real_inner_smul_left]
  have hmg : mgf X μ = mgf X ν := by
    funext t
    unfold mgf
    simp_rw [hscale]
    exact hEq _
  have hs : integrableExpSet X μ = univ := by
    ext t
    constructor
    · simp
    · intro _
      change Integrable (fun x => Real.exp (t * X x)) μ
      simpa only [hscale] using hμ (t • a)
  have hc := eqOn_complexMGF_of_mgf' hmg hz (x := Complex.I) (by
    simp [hs] : Complex.I ∈ {z | z.re ∈ interior (integrableExpSet X μ)})
  have hchar := (complexMGF_mul_I hmX.aemeasurable (1:ℝ) (μ := μ)).symm.trans
    ((by simpa using hc : complexMGF X μ ((1:ℝ) * Complex.I) =
      complexMGF X ν ((1:ℝ) * Complex.I)).trans (complexMGF_mul_I hmX.aemeasurable 1))
  simpa only [X,cg_charFun_inner_projection] using hchar

end CondGeoVerif
end CGSource57

-- CGChaosTotality
section CGSource58

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif
set_option maxHeartbeats 950000

theorem cg_gauss_inner_exp_integrable {k : ℕ} (a : Vec k) :
    Integrable (fun x => Real.exp ⟪a,x⟫) (gauss k) := by
  have H := mgf_gaussianReal (cg_gauss_inner_law a) 1
  have hh : 0 < mgf (fun x => ⟪a,x⟫) (gauss k) 1 := H.symm ▸ Real.exp_pos _
  simpa only [one_mul] using (mgf_pos_iff.mp hh)

theorem cg_gauss_inner_exp_memLp {k : ℕ} (a : Vec k) :
    MemLp (fun x => Real.exp ⟪a,x⟫) 2 (gauss k) := by
  apply (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
  convert cg_gauss_inner_exp_integrable ((2:ℝ) • a) using 1
  ext x
  rw [real_inner_smul_left, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Gaussian exponential vectors have trivial annihilator among scalar
square-integrable functions. This supplies the density step for Hermite expansions. -/
theorem cg_gauss_expVector_total {k : ℕ} (f : Vec k → ℝ) (hf : Measurable f)
    (hL : MemLp f 2 (gauss k)) (h : ∀ a : Vec k, (∫ x, f x * cgExpVector a x ∂(gauss k)) = 0) :
    f =ᵐ[gauss k] 0 := by
  let Q := gauss k
  let d (x : Vec k) := max (f x) 0
  let e (x : Vec k) := max (-f x) 0
  let μ := Q.withDensity (fun x => ENNReal.ofReal (d x))
  let ν := Q.withDensity (fun x => ENNReal.ofReal (e x))
  have hd : Measurable d := hf.max measurable_const
  have he : Measurable e := hf.neg.max measurable_const
  have hd0 (x : Vec k) : 0 ≤ d x := le_max_right _ _
  have he0 (x : Vec k) : 0 ≤ e x := le_max_right _ _
  have hp (x : Vec k) : d x - e x = f x := by
    by_cases H : 0 ≤ f x
    · simp [d,e,max_eq_left H,max_eq_right (neg_nonpos.mpr H)]
    · have h' := (lt_of_not_ge H).le
      simp [d,e,max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
  have hdf : Measurable (fun x => ENNReal.ofReal (d x)) := ENNReal.measurable_ofReal.comp hd
  have hef : Measurable (fun x => ENNReal.ofReal (e x)) := ENNReal.measurable_ofReal.comp he
  have hl (x : Vec k) : ENNReal.ofReal (d x) < ⊤ := ENNReal.ofReal_lt_top
  have hr (x : Vec k) : ENNReal.ofReal (e x) < ⊤ := ENNReal.ofReal_lt_top
  have hdl : MemLp d 2 Q := hL.pos_part
  have hel : MemLp e 2 Q := hL.neg_part
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (hdl.integrable one_le_two).2
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (hel.integrable one_le_two).2
  have H (a : Vec k) : (∫ x, f x * Real.exp ⟪a,x⟫ ∂Q) = 0 := by
    have H := h a
    unfold cgExpVector at H
    simp_rw [Real.exp_sub,← mul_div_assoc] at H
    rw [integral_div,div_eq_zero_iff] at H
    exact H.resolve_right (Real.exp_ne_zero _)
  have heq : μ = ν := by
    apply cg_measure_ext_gauss_transform
    · intro a
      rw [integrable_withDensity_iff_integrable_smul' hdf (Filter.Eventually.of_forall hl)]
      simp_rw [ENNReal.toReal_ofReal (hd0 _),smul_eq_mul]
      exact hdl.integrable_mul (cg_gauss_inner_exp_memLp a)
    · intro a
      rw [integral_withDensity_eq_integral_toReal_smul hdf (Filter.Eventually.of_forall hl),
        integral_withDensity_eq_integral_toReal_smul hef (Filter.Eventually.of_forall hr)]
      simp_rw [ENNReal.toReal_ofReal (hd0 _),ENNReal.toReal_ofReal (he0 _),smul_eq_mul]
      apply sub_eq_zero.mp
      have hp' : Integrable (fun x => d x * Real.exp ⟪a,x⟫) Q :=
        hdl.integrable_mul (cg_gauss_inner_exp_memLp a)
      have hn' : Integrable (fun x => e x * Real.exp ⟪a,x⟫) Q :=
        hel.integrable_mul (cg_gauss_inner_exp_memLp a)
      rw [← integral_sub hp' hn']
      calc
        _ = ∫ x, f x * Real.exp ⟪a,x⟫ ∂Q := by
          apply integral_congr_ae
          filter_upwards [] with x
          change d x * Real.exp ⟪a,x⟫ - e x * Real.exp ⟪a,x⟫ = _
          rw [← sub_mul,hp]
        _ = _ := H a
  have hRd : μ.rnDeriv Q =ᵐ[Q] (fun x => ENNReal.ofReal (d x)) :=
    Measure.rnDeriv_withDensity Q hdf
  have hRe : ν.rnDeriv Q =ᵐ[Q] (fun x => ENNReal.ofReal (e x)) :=
    Measure.rnDeriv_withDensity Q hef
  rw [heq] at hRd
  filter_upwards [hRd.symm.trans hRe] with x hx
  have H := (ENNReal.ofReal_eq_ofReal_iff (hd0 x) (he0 x)).mp hx
  change f x = 0
  rw [← hp x,H,sub_self]

end CondGeoVerif
end CGSource58

-- CGChaosMoments
section CGSource59

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_mgf_eq_of_all_moments {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {f : X → ℝ}
    (hμ : ∀ t : ℝ, Integrable (fun x => Real.exp (t * f x)) μ)
    (hν : ∀ t : ℝ, Integrable (fun x => Real.exp (t * f x)) ν)
    (h : ∀ n : ℕ, (∫ x, f x^n ∂μ) = ∫ x, f x^n ∂ν) :
    mgf f μ = mgf f ν := by
  have hm : integrableExpSet f μ = univ := eq_univ_of_forall hμ
  have hn : integrableExpSet f ν = univ := eq_univ_of_forall hν
  have h0m : 0 ∈ interior (integrableExpSet f μ) := by simp [hm]
  have h0n : 0 ∈ interior (integrableExpSet f ν) := by simp [hn]
  have Hm := hasFPowerSeriesAt_mgf h0m
  have Hn := hasFPowerSeriesAt_mgf h0n
  simp only [zero_mul,Real.exp_zero,mul_one] at Hm Hn
  simp_rw [h] at Hm
  have hloc : mgf f μ =ᶠ[nhds 0] mgf f ν := by
    obtain ⟨rm, Hm⟩ := Hm
    obtain ⟨rn, Hn⟩ := Hn
    filter_upwards [Metric.eball_mem_nhds 0 Hm.r_pos, Metric.eball_mem_nhds 0 Hn.r_pos]
      with x hx hy
    exact (Hm.hasSum_sub hx).unique (Hn.hasSum_sub hy)
  have hAm : AnalyticOnNhd ℝ (mgf f μ) univ := by simpa [hm] using analyticOnNhd_mgf (μ := μ) (X := f)
  have hAn : AnalyticOnNhd ℝ (mgf f ν) univ := by simpa [hn] using analyticOnNhd_mgf (μ := ν) (X := f)
  apply funext
  intro t
  exact hAm.eqOn_of_preconnected_of_eventuallyEq hAn isPreconnected_univ (mem_univ 0) hloc (mem_univ t)

theorem cg_gauss_inner_pow_memLp {k : ℕ} (a : Vec k) (n : ℕ) :
    MemLp (fun x => ⟪a,x⟫^n) 2 (gauss k) := by
  apply (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
  let L : StrongDual ℝ (Vec k) := innerSL ℝ a
  have H := (IsGaussian.memLp_dual (gauss k) L (↑(n*2)) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  have H' : Integrable (fun x : Vec k => ‖⟪a,x⟫‖^(n*2)) (gauss k) := H
  refine H'.congr (Filter.Eventually.of_forall fun x => ?_)
  change ‖⟪a,x⟫‖^(n*2) = (⟪a,x⟫^n)^2
  rw [pow_mul, Real.norm_eq_abs, ← abs_pow, sq_abs]

set_option maxHeartbeats 850000 in
theorem cg_gauss_directional_moments_total {k : ℕ} (f : Vec k → ℝ) (hf : Measurable f)
    (hL : MemLp f 2 (gauss k))
    (h : ∀ (a : Vec k) (n : ℕ), (∫ x, f x * ⟪a,x⟫^n ∂(gauss k)) = 0) :
    f =ᵐ[gauss k] 0 := by
  apply cg_gauss_expVector_total f hf hL
  intro a
  let Q := gauss k
  let d (x : Vec k) := max (f x) 0
  let e (x : Vec k) := max (-f x) 0
  let μ := Q.withDensity (fun x => ENNReal.ofReal (d x))
  let ν := Q.withDensity (fun x => ENNReal.ofReal (e x))
  have hd0 (x : Vec k) : 0 ≤ d x := le_max_right _ _
  have he0 (x : Vec k) : 0 ≤ e x := le_max_right _ _
  have hdf : Measurable (fun x => ENNReal.ofReal (d x)) :=
    ENNReal.measurable_ofReal.comp (hf.max measurable_const)
  have hef : Measurable (fun x => ENNReal.ofReal (e x)) :=
    ENNReal.measurable_ofReal.comp (hf.neg.max measurable_const)
  have hl (x : Vec k) : ENNReal.ofReal (d x) < ⊤ := ENNReal.ofReal_lt_top
  have hr (x : Vec k) : ENNReal.ofReal (e x) < ⊤ := ENNReal.ofReal_lt_top
  have hdl : MemLp d 2 Q := hL.pos_part
  have hel : MemLp e 2 Q := hL.neg_part
  have hp (x : Vec k) : d x - e x = f x := by
    by_cases H : 0 ≤ f x
    · simp [d,e,max_eq_left H,max_eq_right (neg_nonpos.mpr H)]
    · have h' := (lt_of_not_ge H).le
      simp [d,e,max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
  have hDiff (g : Vec k → ℝ) (hg : MemLp g 2 Q) :
      (∫ x, g x ∂μ) - (∫ x, g x ∂ν) = ∫ x, f x * g x ∂Q := by
    rw [integral_withDensity_eq_integral_toReal_smul hdf (Filter.Eventually.of_forall hl),
      integral_withDensity_eq_integral_toReal_smul hef (Filter.Eventually.of_forall hr)]
    simp_rw [ENNReal.toReal_ofReal (hd0 _),ENNReal.toReal_ofReal (he0 _),smul_eq_mul]
    have hpos : Integrable (fun x => d x*g x) Q := hdl.integrable_mul hg
    have hneg : Integrable (fun x => e x*g x) Q := hel.integrable_mul hg
    rw [← integral_sub hpos hneg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      change d x*g x - e x*g x = f x*g x
      rw [← sub_mul,hp])
  let X (x : Vec k) := ⟪a,x⟫
  have hExp (t : ℝ) : MemLp (fun x => Real.exp (t * X x)) 2 Q := by
    simpa only [X,real_inner_smul_left] using cg_gauss_inner_exp_memLp (t • a)
  have hm (t : ℝ) : Integrable (fun x => Real.exp (t * X x)) μ := by
    rw [integrable_withDensity_iff_integrable_smul' hdf (Filter.Eventually.of_forall hl)]
    simp_rw [ENNReal.toReal_ofReal (hd0 _),smul_eq_mul]
    exact hdl.integrable_mul (hExp t)
  have hn (t : ℝ) : Integrable (fun x => Real.exp (t * X x)) ν := by
    rw [integrable_withDensity_iff_integrable_smul' hef (Filter.Eventually.of_forall hr)]
    simp_rw [ENNReal.toReal_ofReal (he0 _),smul_eq_mul]
    exact hel.integrable_mul (hExp t)
  have hg := cg_mgf_eq_of_all_moments hm hn (fun n => sub_eq_zero.mp <|
    (hDiff (fun x => X x ^ n) (cg_gauss_inner_pow_memLp a n)).trans (h a n))
  have Hg := congrFun hg 1
  unfold mgf at Hg
  simp only [one_mul] at Hg
  have H := hDiff (fun x => Real.exp (X x)) (by simpa only [one_mul] using hExp 1)
  rw [Hg,sub_self] at H
  unfold cgExpVector
  simp_rw [Real.exp_sub,← mul_div_assoc]
  rw [integral_div,H.symm,zero_div]

theorem cg_gauss_polynomial_total {k : ℕ} (f : Vec k → ℝ) (hf : Measurable f)
    (hL : MemLp f 2 (gauss k))
    (h : ∀ q : MvPolynomial (Fin k) ℝ,
      (∫ x, f x * MvPolynomial.eval (fun i => x i) q ∂(gauss k)) = 0) :
    f =ᵐ[gauss k] 0 := by
  apply cg_gauss_directional_moments_total f hf hL
  intro a n
  let q : MvPolynomial (Fin k) ℝ :=
    ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
  have H (x : Vec k) : MvPolynomial.eval (fun i => x i) q = ⟪a,x⟫ := by
    simp [q, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simpa only [map_pow,H] using h (q^n)

end CondGeoVerif


end CGSource59

-- CGChaosPolynomialDense
section CGSource60

open MeasureTheory ProbabilityTheory Set Submodule
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_gauss_polynomial_memLp {k : ℕ} (q : MvPolynomial (Fin k) ℝ) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun x : Vec k => MvPolynomial.eval (fun i => x i) q) p (gauss k) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    intro p hp
    simpa using (memLp_const (μ := gauss k) (p := p) a)
  | add q r hq hr =>
    intro p hp
    have H := (hq p hp).add (hr p hp)
    apply (memLp_congr_ae (Filter.Eventually.of_forall fun x => ?_)).mp H
    change _ = MvPolynomial.eval (fun i => x i) (q+r)
    exact (map_add _ _ _).symm
  | mul_X q i hq =>
    intro p hp
    have hp' : p*2 ≠ ∞ := ENNReal.mul_ne_top hp (by simp)
    let L : StrongDual ℝ (Vec k) := EuclideanSpace.proj i
    have hX : MemLp (fun x : Vec k => x i) (p*2) (gauss k) :=
      IsGaussian.memLp_dual (gauss k) L (p*2) hp'
    letI : ENNReal.HolderTriple (p*2) (p*2) p := by
      constructor
      rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl hp), ← div_eq_mul_inv]
      exact ENNReal.add_halves _
    simpa only [map_mul,MvPolynomial.eval_X] using hX.mul' (hq (p*2) hp')

noncomputable def cgGaussLpPolynomial {k : ℕ} (q : MvPolynomial (Fin k) ℝ) :
    Lp ℝ 2 (gauss k) :=
  (cg_gauss_polynomial_memLp q 2 (by simp)).toLp (fun x => MvPolynomial.eval (fun i => x i) q)

theorem cg_gauss_polynomial_dense (k : ℕ) :
    (span ℝ (range (cgGaussLpPolynomial (k := k)))).topologicalClosure = ⊤ := by
  let S := span ℝ (range (cgGaussLpPolynomial (k := k)))
  change S.topologicalClosure = ⊤
  rw [← S.orthogonal_orthogonal_eq_closure]
  suffices H : Sᗮ = ⊥ by simp [H]
  apply (Submodule.eq_bot_iff Sᗮ).mpr
  intro F hF
  have H (q : MvPolynomial (Fin k) ℝ) : ∫ x, F x * MvPolynomial.eval (fun i => x i) q ∂(gauss k) = 0 := by
    have hq : cgGaussLpPolynomial q ∈ S := subset_span (mem_range_self q)
    have hInner : ⟪F,cgGaussLpPolynomial q⟫ = 0 := inner_left_of_mem_orthogonal hq hF
    rw [MeasureTheory.L2.inner_def] at hInner
    calc
      _ = ∫ x, ⟪F x,cgGaussLpPolynomial q x⟫ ∂(gauss k) := by
        apply integral_congr_ae
        filter_upwards [(cg_gauss_polynomial_memLp q 2 (by simp)).coeFn_toLp] with x hx
        have hq' : cgGaussLpPolynomial q x = MvPolynomial.eval (fun i => x i) q := hx
        simp [hq',mul_comm]
      _ = _ := hInner
  have hf := cg_gauss_polynomial_total F (Lp.stronglyMeasurable F).measurable (Lp.memLp F) H
  exact Lp.ext (hf.trans (Lp.coeFn_zero _ _ _).symm)

end CondGeoVerif
end CGSource60

-- CGChaosTensorSpan
section CGSource61

open MeasureTheory Polynomial Set Submodule
open scoped BigOperators

namespace CondGeoVerif

noncomputable def cgPolyAt {k : ℕ} (i : Fin k) (p : Polynomial ℝ) :
    MvPolynomial (Fin k) ℝ :=
  aeval (MvPolynomial.X i) p

noncomputable def cgTensorPoly {k : ℕ} (a : Fin k → ℕ) :
    MvPolynomial (Fin k) ℝ :=
  ∏ i, cgPolyAt i (cgHermiteSequence (a i))

theorem cg_poly_eval_at {k : ℕ} (i : Fin k) (p : Polynomial ℝ) (x : Vec k) :
    MvPolynomial.eval (fun j => x j) (cgPolyAt i p) = p.eval (x i) := by
  unfold cgPolyAt
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n c => simp [Polynomial.aeval_monomial,Polynomial.eval_monomial]

theorem cg_tensorPoly_eval {k : ℕ} (a : Fin k → ℕ) (x : Vec k) :
    MvPolynomial.eval (fun i => x i) (cgTensorPoly a) = cgTensorHermite a x := by
  unfold cgTensorPoly cgTensorHermite cgHermite
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [cg_poly_eval_at]
  simpa only [cgHermiteBasis, Polynomial.Sequence.basis_eq_self] using cg_hermiteBasis_value (a i) (x i)

set_option maxHeartbeats 850000 in
theorem cg_tensorPoly_span (k : ℕ) : span ℝ (range (@cgTensorPoly k)) = ⊤ := by
  classical
  let S := span ℝ (range (@cgTensorPoly k))
  let Mix (s : Finset (Fin k)) (q : Fin k → Polynomial ℝ) (a : Fin k → ℕ) :=
    ∏ j, cgPolyAt j (if j ∈ s then q j else cgHermiteSequence (a j))
  have hm (s : Finset (Fin k)) : ∀ q a, Mix s q a ∈ S := by
    induction s using Finset.induction_on with
    | empty =>
      intro q a
      have H : cgTensorPoly a ∈ S := subset_span (mem_range_self a)
      simpa only [Mix, Finset.notMem_empty, if_false, cgTensorPoly] using H
    | insert i s hi ih =>
      intro q a
      let v := ∏ j ∈ Finset.univ.erase i, cgPolyAt j (if j ∈ s then q j else cgHermiteSequence (a j))
      let L : Polynomial ℝ →ₗ[ℝ] MvPolynomial (Fin k) ℝ :=
        (LinearMap.mulRight ℝ v).comp ((aeval (MvPolynomial.X i)).toLinearMap)
      have hLv (p : Polynomial ℝ) : L p = cgPolyAt i p * v := rfl
      have hh (p : Polynomial ℝ) : Mix (insert i s) (Function.update q i p) a = L p := by
        unfold Mix
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hLv]
        simp only [Finset.mem_insert_self, if_true, Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp [hji,Function.update_of_ne,v]
      have hseq (m : ℕ) : L (cgHermiteSequence m) =
          Mix s q (Function.update a i m) := by
        unfold Mix
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hLv]
        simp only [hi,if_false,Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp [hji,Function.update_of_ne,v]
      have hle : span ℝ (range cgHermiteSequence) ≤ S.comap L := by
        apply span_le.mpr
        rintro _ ⟨m,rfl⟩
        change L (cgHermiteSequence m) ∈ S
        rw [hseq]
        exact ih q (Function.update a i m)
      have htop : span ℝ (range cgHermiteSequence) = ⊤ :=
        cgHermiteSequence.span cg_hermite_sequence_unit
      rw [htop] at hle
      have H : L (q i) ∈ S := hle (show q i ∈ (⊤ : Submodule ℝ (Polynomial ℝ)) from trivial)
      have Hq : Function.update q i (q i) = q := Function.update_eq_self _ _
      rw [← hh (q i),Hq] at H
      exact H
  apply eq_top_iff'.mpr
  intro p
  change p ∈ S
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact S.add_mem hp hq
  | monomial n c =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    have H := hm Finset.univ (fun i => Polynomial.X ^ n i) (fun _ => 0)
    have hprod : (∏ i : Fin k, MvPolynomial.X i ^ n i) ∈ S := by
      simpa [Mix,cgPolyAt] using H
    simpa [Algebra.smul_def] using S.smul_mem c hprod

end CondGeoVerif
end CGSource61

-- CGChaosL2Operator
section CGSource62

open MeasureTheory ProbabilityTheory InnerProductSpace Set Submodule
open scoped Matrix ENNReal RealInnerProductSpace

namespace CondGeoVerif

noncomputable abbrev cgL2 (k : ℕ) := Lp ℝ 2 (gauss k)

theorem cg_gauss_Lp_fst {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (f : cgL2 k) :
    MemLp (fun p : Vec k × Vec k => f p.1) 2 (corrPair R) :=
  (Lp.memLp f).comp_measurePreserving ⟨measurable_fst,cg_corrPair_fst R⟩

theorem cg_gauss_Lp_snd {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (hR : IsContraction R) (f : cgL2 k) :
    MemLp (fun p : Vec k × Vec k => f p.2) 2 (corrPair R) :=
  (Lp.memLp f).comp_measurePreserving ⟨measurable_snd,cg_corrPair_snd R hR⟩

noncomputable def cgPairing {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (f g : cgL2 k) : ℝ :=
  ∫ p, f p.1 * g p.2 ∂(corrPair R)

set_option maxHeartbeats 850000 in
noncomputable def cgPairingLinear {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) : cgL2 k →ₗ[ℝ] cgL2 k →ₗ[ℝ] ℝ where
  toFun g :=
    { toFun := fun f => cgPairing R f g
      map_add' := by
        intro f f'
        have ht (w : cgL2 k) : Integrable (fun p => w p.1 * g p.2) (corrPair R) :=
          (cg_gauss_Lp_fst R w).integrable_mul (cg_gauss_Lp_snd R hR g)
        unfold cgPairing
        rw [← integral_add (ht f) (ht f')]
        apply integral_congr_ae
        have hmp : MeasurePreserving Prod.fst (corrPair R) (gauss k) :=
          ⟨measurable_fst,cg_corrPair_fst R⟩
        filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_add f f')] with p hp
        change (f+f') p.1 * g p.2 = f p.1 * g p.2 + f' p.1 * g p.2
        rw [hp]
        exact add_mul _ _ _
      map_smul' := by
        intro c f
        unfold cgPairing
        change _ = c * _
        rw [← integral_const_mul]
        apply integral_congr_ae
        have hmp : MeasurePreserving Prod.fst (corrPair R) (gauss k) :=
          ⟨measurable_fst,cg_corrPair_fst R⟩
        filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with p hp
        change (c • f) p.1 * g p.2 = _
        rw [hp]
        simp [mul_assoc] }
  map_add' := by
    intro g g'
    ext f
    change cgPairing R f (g+g') = cgPairing R f g + cgPairing R f g'
    have ht (w : cgL2 k) : Integrable (fun p => f p.1 * w p.2) (corrPair R) :=
      (cg_gauss_Lp_fst R f).integrable_mul (cg_gauss_Lp_snd R hR w)
    unfold cgPairing
    rw [← integral_add (ht g) (ht g')]
    apply integral_congr_ae
    have hmp : MeasurePreserving Prod.snd (corrPair R) (gauss k) :=
      ⟨measurable_snd,cg_corrPair_snd R hR⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_add g g')] with p hp
    change f p.1 * (g+g') p.2 = f p.1 * g p.2 + f p.1 * g' p.2
    rw [hp]
    exact mul_add _ _ _
  map_smul' := by
    intro c g
    ext f
    change cgPairing R f (c • g) = c * cgPairing R f g
    unfold cgPairing
    rw [← integral_const_mul]
    apply integral_congr_ae
    have hmp : MeasurePreserving Prod.snd (corrPair R) (gauss k) :=
      ⟨measurable_snd,cg_corrPair_snd R hR⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c g)] with p hp
    change f p.1 * (c • g) p.2 = _
    rw [hp]
    simp [mul_left_comm]

theorem cg_gauss_realL2_norm {k : ℕ} (f : cgL2 k) :
    Real.sqrt (∫ x, f x^2 ∂(gauss k)) = ‖f‖ := by
  have H := (real_inner_self_eq_norm_sq f).symm
  rw [MeasureTheory.L2.inner_def] at H
  simp only [RCLike.inner_apply,conj_trivial,← pow_two] at H
  rw [← H,Real.sqrt_sq (norm_nonneg _)]

theorem cg_pairing_abs_le {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (f g : cgL2 k) :
    |cgPairing R f g| ≤ ‖f‖ * ‖g‖ := by
  unfold cgPairing
  simpa only [cg_gauss_realL2_norm] using
    cg_corrPair_cauchy R hR (fun x => f x) (fun x => g x) (Lp.memLp f) (Lp.memLp g)

noncomputable def cgPairingCLM {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) : cgL2 k →L[ℝ] cgL2 k →L[ℝ] ℝ :=
  (cgPairingLinear R hR).mkContinuous₂ 1 (fun g f => by
    change ‖cgPairing R f g‖ ≤ 1 * ‖g‖ * ‖f‖
    simpa [Real.norm_eq_abs,mul_comm] using cg_pairing_abs_le R hR f g)

noncomputable def cgRieszReal (k : ℕ) : StrongDual ℝ (cgL2 k) →L[ℝ] cgL2 k where
  toFun := (toDual ℝ (cgL2 k)).symm
  map_add' := (toDual ℝ (cgL2 k)).symm.map_add
  map_smul' c w := by simpa using (toDual ℝ (cgL2 k)).symm.map_smulₛₗ c w
  cont := (toDual ℝ (cgL2 k)).symm.continuous

noncomputable def cgGaussOperator {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) : cgL2 k →L[ℝ] cgL2 k :=
  (cgRieszReal k).comp (cgPairingCLM R hR)

theorem cg_gaussOperator_inner {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (f g : cgL2 k) :
    ⟪cgGaussOperator R hR g,f⟫ = cgPairing R f g := by
  change ⟪(toDual ℝ (cgL2 k)).symm (cgPairingCLM R hR g),f⟫ = _
  rw [toDual_symm_apply]
  rfl

theorem cg_gaussOperator_le {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (g : cgL2 k) :
    ‖cgGaussOperator R hR g‖ ≤ ‖g‖ := by
  have h := cg_pairing_abs_le R hR (cgGaussOperator R hR g) g
  rw [← cg_gaussOperator_inner,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  by_cases hg : ‖cgGaussOperator R hR g‖ = 0
  · rw [hg]
    exact norm_nonneg _
  · have hpos : 0 < ‖cgGaussOperator R hR g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
    exact le_of_mul_le_mul_left (by simpa only [pow_two] using h) hpos

theorem cg_gaussOperator_symmetric {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (hS : Rᵀ = R) (f g : cgL2 k) :
    ⟪cgGaussOperator R hR g,f⟫ = ⟪g,cgGaussOperator R hR f⟫ := by
  rw [real_inner_comm (cgGaussOperator R hR f) g,cg_gaussOperator_inner,cg_gaussOperator_inner]
  unfold cgPairing
  rw [cg_corrPair_integral_swap R hR hS _ _ (Lp.stronglyMeasurable f).measurable
    (Lp.stronglyMeasurable g).measurable]
  simp only [mul_comm]

end CondGeoVerif

end CGSource62

-- CGChaosOperatorComposition
section CGSource63

open MeasureTheory ProbabilityTheory InnerProductSpace Set Submodule
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_pairing_congr_rep {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (hR : IsContraction R)
    {f g : Vec k → ℝ} (hf : MemLp f 2 (gauss k)) (hg : MemLp g 2 (gauss k)) :
    cgPairing R (hf.toLp f) (hg.toLp g) = ∫ p, f p.1 * g p.2 ∂(corrPair R) := by
  let L := corrPair R
  have hfst : MeasurePreserving Prod.fst L (gauss k) := ⟨measurable_fst,cg_corrPair_fst R⟩
  have hsnd : MeasurePreserving Prod.snd L (gauss k) := ⟨measurable_snd,cg_corrPair_snd R hR⟩
  unfold cgPairing
  apply integral_congr_ae
  filter_upwards [hfst.quasiMeasurePreserving.ae hf.coeFn_toLp,
    hsnd.quasiMeasurePreserving.ae hg.coeFn_toLp] with p hp hq
  rw [hp,hq]

set_option maxHeartbeats 850000 in
theorem cg_operator_eq_of_conditional {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) (hR : IsContraction R)
    {g h : Vec k → ℝ} (hg : MemLp g 2 (gauss k)) (hm : Measurable g)
    (hh : MemLp h 2 (gauss k))
    (hcond : ∀ x : Vec k, (∫ y, g (matVec Rᵀ x + matVec (sqrtGram R) y) ∂(gauss k)) = h x) :
    cgGaussOperator R hR (hg.toLp g) = hh.toLp h := by
  apply ext_inner_right (𝕜 := ℝ)
  intro f
  rw [cg_gaussOperator_inner, MeasureTheory.L2.inner_def]
  let T (p : Vec k × Vec k) := (p.1, matVec Rᵀ p.1 + matVec (sqrtGram R) p.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((cg_matVec_continuous Rᵀ).measurable.comp measurable_fst).add
      ((cg_matVec_continuous (sqrtGram R)).measurable.comp measurable_snd))
  let G (p : Vec k × Vec k) := f p.1 * g p.2
  have hG : Measurable G :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul (hm.comp measurable_snd)
  have hn : MemLp (fun p : Vec k × Vec k => g p.2) 2 (corrPair R) :=
    hg.comp_measurePreserving ⟨measurable_snd,cg_corrPair_snd R hR⟩
  have hGi : Integrable G (corrPair R) := (cg_gauss_Lp_fst R f).integrable_mul hn
  have hd : Integrable (G ∘ T) ((gauss k).prod (gauss k)) :=
    (show MeasurePreserving T ((gauss k).prod (gauss k)) (corrPair R) from ⟨hT,rfl⟩).integrable_comp_of_integrable hGi
  have h1 : cgPairing R f (hg.toLp g) = ∫ p, G p ∂(corrPair R) := by
    unfold cgPairing
    apply integral_congr_ae
    have H : MeasurePreserving Prod.snd (corrPair R) (gauss k) :=
      ⟨measurable_snd,cg_corrPair_snd R hR⟩
    filter_upwards [H.quasiMeasurePreserving.ae hg.coeFn_toLp] with p hp
    change _ = f p.1 * g p.2
    rw [hp]
  rw [h1]
  change (∫ p, G p ∂(((gauss k).prod (gauss k)).map T)) = _
  rw [integral_map hT.aemeasurable hG.aestronglyMeasurable]
  change (∫ p, (G ∘ T) p ∂((gauss k).prod (gauss k))) = _
  rw [integral_prod _ hd]
  have h2 (x : Vec k) : (∫ y, (G ∘ T) (x,y) ∂(gauss k)) = f x*h x := by
    change (∫ y, f x * g (matVec Rᵀ x + matVec (sqrtGram R) y) ∂(gauss k)) = _
    rw [integral_const_mul, hcond]
  simp_rw [h2]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx
  have H : (hh.toLp h) x = h x := hx
  simp [H,mul_comm]

theorem cg_expVector_measurable {k : ℕ} (a : Vec k) : Measurable (cgExpVector a) := by
  unfold cgExpVector
  fun_prop

theorem cg_expVector_memLp {k : ℕ} (a : Vec k) : MemLp (cgExpVector a) 2 (gauss k) := by
  have h := (cg_gauss_inner_exp_memLp a).const_mul ((Real.exp (‖a‖^2/2))⁻¹)
  change MemLp (fun x => (Real.exp (‖a‖^2/2))⁻¹ * Real.exp ⟪a,x⟫) 2 (gauss k) at h
  have H (x : Vec k) : (Real.exp (‖a‖^2/2))⁻¹ * Real.exp ⟪a,x⟫ = cgExpVector a x := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (Real.exp_sub _ _).symm
  simpa only [H] using h

noncomputable def cgL2Exp {k : ℕ} (a : Vec k) : cgL2 k :=
  (cg_expVector_memLp a).toLp (cgExpVector a)

theorem cg_gaussOperator_exp {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (a : Vec k) :
    cgGaussOperator R hR (cgL2Exp a) = cgL2Exp (matVec R a) :=
  cg_operator_eq_of_conditional R hR (cg_expVector_memLp a) (cg_expVector_measurable a)
    (cg_expVector_memLp (matVec R a)) (cg_gauss_conditional_expVector R hR a)

theorem cg_gauss_L2Exp_dense (k : ℕ) :
    (span ℝ (range (@cgL2Exp k))).topologicalClosure = ⊤ := by
  let S := span ℝ (range (@cgL2Exp k))
  change S.topologicalClosure = ⊤
  rw [← S.orthogonal_orthogonal_eq_closure]
  suffices H : Sᗮ = ⊥ by simp [H]
  apply (Submodule.eq_bot_iff Sᗮ).mpr
  intro F hF
  have H (a : Vec k) : ∫ x, F x * cgExpVector a x ∂(gauss k) = 0 := by
    have ha : cgL2Exp a ∈ S := subset_span (mem_range_self a)
    have hInner : ⟪F,cgL2Exp a⟫ = 0 := inner_left_of_mem_orthogonal ha hF
    rw [MeasureTheory.L2.inner_def] at hInner
    calc
      _ = ∫ x, ⟪F x,cgL2Exp a x⟫ ∂(gauss k) := by
        apply integral_congr_ae
        filter_upwards [(cg_expVector_memLp a).coeFn_toLp] with x hx
        have h' : cgL2Exp a x = cgExpVector a x := hx
        simp [h',mul_comm]
      _ = _ := hInner
  have hf := cg_gauss_expVector_total F (Lp.stronglyMeasurable F).measurable (Lp.memLp F) H
  exact Lp.ext (hf.trans (Lp.coeFn_zero _ _ _).symm)

theorem cg_gaussOperator_comp {k : ℕ} (R S : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (hS : IsContraction S) (hRS : IsContraction (R*S)) :
    (cgGaussOperator R hR).comp (cgGaussOperator S hS) = cgGaussOperator (R*S) hRS := by
  let A := (cgGaussOperator R hR).comp (cgGaussOperator S hS)
  let B := cgGaussOperator (R*S) hRS
  change A = B
  have hgen : range (@cgL2Exp k) ⊆ LinearMap.ker (A - B).toLinearMap := by
    rintro _ ⟨a,rfl⟩
    change A (cgL2Exp a) - B (cgL2Exp a) = 0
    simp only [A,B,ContinuousLinearMap.comp_apply,cg_gaussOperator_exp,cg_matVec_mul,sub_self]
  have H := (span_le.mpr hgen)
  have H' := Submodule.topologicalClosure_minimal _ H (ContinuousLinearMap.isClosed_ker (A-B))
  rw [cg_gauss_L2Exp_dense] at H'
  apply ContinuousLinearMap.ext
  intro g
  have hg := H' (show g ∈ (⊤ : Submodule ℝ (cgL2 k)) from trivial)
  change A g - B g = 0 at hg
  exact sub_eq_zero.mp hg

end CondGeoVerif
end CGSource63

-- CGChaosTensorL2
section CGSource64

open MeasureTheory ProbabilityTheory InnerProductSpace Set Submodule
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_tensorHermite_memLp {k : ℕ} (a : Fin k → ℕ) :
    MemLp (cgTensorHermite a) 2 (gauss k) := by
  apply (memLp_congr_ae (Filter.Eventually.of_forall (cg_tensorPoly_eval a))).mp
  exact cg_gauss_polynomial_memLp (cgTensorPoly a) 2 (by simp)

noncomputable def cgL2Hermite {k : ℕ} (a : Fin k → ℕ) : cgL2 k :=
  (cg_tensorHermite_memLp a).toLp (cgTensorHermite a)

theorem cg_L2Hermite_poly {k : ℕ} (a : Fin k → ℕ) :
    cgL2Hermite a = cgGaussLpPolynomial (cgTensorPoly a) := by
  unfold cgL2Hermite cgGaussLpPolynomial
  apply Lp.ext
  filter_upwards [(cg_tensorHermite_memLp a).coeFn_toLp,
      (cg_gauss_polynomial_memLp (cgTensorPoly a) 2 (by simp)).coeFn_toLp] with x hx hy
  exact hx.trans ((cg_tensorPoly_eval a x).symm.trans hy.symm)

noncomputable def cgGaussLpPolynomialLinear (k : ℕ) :
    MvPolynomial (Fin k) ℝ →ₗ[ℝ] cgL2 k where
  toFun := cgGaussLpPolynomial
  map_add' := by
    intro p q
    apply Lp.ext
    filter_upwards [(cg_gauss_polynomial_memLp (p+q) 2 (by simp)).coeFn_toLp,
      (cg_gauss_polynomial_memLp p 2 (by simp)).coeFn_toLp,
      (cg_gauss_polynomial_memLp q 2 (by simp)).coeFn_toLp,
      Lp.coeFn_add (cgGaussLpPolynomial p) (cgGaussLpPolynomial q)] with x hpq hp hq hsum
    change cgGaussLpPolynomial (p+q) x = (cgGaussLpPolynomial p + cgGaussLpPolynomial q) x
    change cgGaussLpPolynomial (p+q) x = _ at hpq
    change cgGaussLpPolynomial p x = _ at hp
    change cgGaussLpPolynomial q x = _ at hq
    rw [hpq,hsum,Pi.add_apply,hp,hq]
    simp
  map_smul' := by
    intro c p
    apply Lp.ext
    filter_upwards [(cg_gauss_polynomial_memLp (c • p) 2 (by simp)).coeFn_toLp,
      (cg_gauss_polynomial_memLp p 2 (by simp)).coeFn_toLp,
      Lp.coeFn_smul c (cgGaussLpPolynomial p)] with x hcp hp hsc
    change cgGaussLpPolynomial (c • p) x = (c • cgGaussLpPolynomial p) x
    change cgGaussLpPolynomial (c • p) x = _ at hcp
    change cgGaussLpPolynomial p x = _ at hp
    rw [hcp,hsc,Pi.smul_apply,hp]
    simp [Algebra.smul_def]

theorem cg_L2Hermite_dense (k : ℕ) :
    (span ℝ (range (@cgL2Hermite k))).topologicalClosure = ⊤ := by
  let S := span ℝ (range (@cgL2Hermite k))
  have hs : range (@cgTensorPoly k) ⊆ S.comap (cgGaussLpPolynomialLinear k) := by
    rintro _ ⟨a,rfl⟩
    change cgGaussLpPolynomial (cgTensorPoly a) ∈ S
    rw [← cg_L2Hermite_poly]
    exact subset_span (mem_range_self a)
  have he := span_le.mpr hs
  rw [cg_tensorPoly_span] at he
  have H : span ℝ (range (cgGaussLpPolynomial (k := k))) ≤ S :=
    span_le.mpr (by rintro _ ⟨q,rfl⟩; exact he (show q ∈ (⊤ : Submodule ℝ _) from trivial))
  have H' := Submodule.topologicalClosure_mono H
  rw [cg_gauss_polynomial_dense] at H'
  exact eq_top_iff.mpr H'

theorem cg_gaussOperator_tensorHermite {k : ℕ} {r : ℝ} (hr : r^2 ≤ 1) (a : Fin k → ℕ) :
    cgGaussOperator (cgScalarCorr k r) (cg_scalarCorr_contraction k hr) (cgL2Hermite a) =
      r^(∑ i, a i) • cgL2Hermite a := by
  let c := r^(∑ i, a i)
  have hL := cg_tensorHermite_memLp a
  change _ = c • hL.toLp (cgTensorHermite a)
  have H := cg_operator_eq_of_conditional (cgScalarCorr k r) (cg_scalarCorr_contraction k hr)
    hL (cg_tensorHermite_measurable a) (hL.const_smul c) (cg_tensorHermite_eigen hr a)
  exact H.trans (hL.toLp_const_smul c)

theorem cg_L2Hermite_orthog_degree {k : ℕ} (a b : Fin k → ℕ)
    (hdeg : (∑ i, a i) ≠ ∑ i, b i) : ⟪cgL2Hermite a,cgL2Hermite b⟫ = 0 := by
  have hhalf : (1/2 : ℝ)^2 ≤ 1 := by norm_num
  have H := cg_gaussOperator_symmetric (cgScalarCorr k (1/2)) (cg_scalarCorr_contraction k hhalf)
    (cg_scalarCorr_symm k (1/2)) (cgL2Hermite b) (cgL2Hermite a)
  rw [cg_gaussOperator_tensorHermite hhalf,cg_gaussOperator_tensorHermite hhalf,
    real_inner_smul_left, real_inner_smul_right] at H
  have hp : (1/2 : ℝ)^(∑ i, a i) ≠ (1/2 : ℝ)^(∑ i, b i) := by
    exact fun h => hdeg ((pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).injective h)
  by_contra hn
  exact hp (mul_right_cancel₀ hn H)

end CondGeoVerif
end CGSource64

-- CGChaosDegreeBound
section CGSource65

open MeasureTheory ProbabilityTheory InnerProductSpace Set Submodule
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

abbrev cgDegree {k : ℕ} (a : Fin k → ℕ) := ∑ i, a i

noncomputable def cgDegreeSpace (k n : ℕ) : Submodule ℝ (cgL2 k) :=
  span ℝ (cgL2Hermite '' {a : Fin k → ℕ | cgDegree a = n})

theorem cg_tensor_mem_degree {k : ℕ} (a : Fin k → ℕ) :
    cgL2Hermite a ∈ cgDegreeSpace k (cgDegree a) :=
  subset_span ⟨a,rfl,rfl⟩

theorem cg_operator_eq_degree {k n : ℕ} {r : ℝ} (hr : r^2 ≤ 1) {v : cgL2 k}
    (hv : v ∈ cgDegreeSpace k n) :
    cgGaussOperator (cgScalarCorr k r) (cg_scalarCorr_contraction k hr) v = r^n • v := by
  let L := (cgGaussOperator (cgScalarCorr k r) (cg_scalarCorr_contraction k hr)).toLinearMap
  let M : cgL2 k →ₗ[ℝ] cgL2 k := L - (r^n) • LinearMap.id
  have H : cgDegreeSpace k n ≤ LinearMap.ker M := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change (∑ i, a i) = n at ha
    apply LinearMap.mem_ker.mpr
    change cgGaussOperator (cgScalarCorr k r) (cg_scalarCorr_contraction k hr) (cgL2Hermite a) -
      (r^n) • cgL2Hermite a = 0
    rw [cg_gaussOperator_tensorHermite hr,ha,sub_self]
  have hh := LinearMap.mem_ker.mp (H hv)
  change cgGaussOperator (cgScalarCorr k r) (cg_scalarCorr_contraction k hr) v - (r^n) • v = 0 at hh
  exact sub_eq_zero.mp hh

theorem cg_degreeSpace_ortho {k i j : ℕ} (hij : i ≠ j) :
    cgDegreeSpace k i ≤ (cgDegreeSpace k j)ᗮ := by
  intro u hu
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  have hhalf : (1/2 : ℝ)^2 ≤ 1 := by norm_num
  have H := cg_gaussOperator_symmetric (cgScalarCorr k (1/2)) (cg_scalarCorr_contraction k hhalf)
    (cg_scalarCorr_symm k (1/2)) v u
  rw [cg_operator_eq_degree hhalf hu,cg_operator_eq_degree hhalf hv,
    real_inner_smul_left, real_inner_smul_right] at H
  have hp : (1/2 : ℝ)^i ≠ (1/2 : ℝ)^j := by
    exact fun h => hij ((pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).injective h)
  by_contra hn
  exact hp (mul_right_cancel₀ hn H)

theorem cg_degreeSpace_family (k : ℕ) :
    OrthogonalFamily ℝ (fun n => cgDegreeSpace k n) (fun n => (cgDegreeSpace k n).subtypeₗᵢ) := by
  intro i j hij u v
  exact inner_left_of_mem_orthogonal v.prop (cg_degreeSpace_ortho hij u.prop)

noncomputable def cgLowSpace (k s : ℕ) :=
  ⨆ n : {n : ℕ // n < s}, cgDegreeSpace k n

noncomputable def cgHighSpace (k s : ℕ) :=
  ⨆ n : {n : ℕ // s ≤ n}, cgDegreeSpace k n

theorem cg_high_orthogonal_low (k s : ℕ) : cgHighSpace k s ≤ (cgLowSpace k s)ᗮ := by
  unfold cgHighSpace cgLowSpace
  rw [← Submodule.iInf_orthogonal]
  refine iSup_le (fun i => le_iInf (fun j => ?_))
  exact cg_degreeSpace_ortho (by omega : (i:ℕ) ≠ (j:ℕ))

theorem cg_low_sup_high_dense (k s : ℕ) :
    (cgLowSpace k s ⊔ cgHighSpace k s).topologicalClosure = ⊤ := by
  have H : span ℝ (range (@cgL2Hermite k)) ≤ cgLowSpace k s ⊔ cgHighSpace k s := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    by_cases h : cgDegree a < s
    · exact Submodule.mem_sup_left ((le_iSup (fun n : {n : ℕ // n < s} => cgDegreeSpace k n) ⟨_,h⟩)
        (cg_tensor_mem_degree a))
    · exact Submodule.mem_sup_right ((le_iSup (fun n : {n : ℕ // s ≤ n} => cgDegreeSpace k n) ⟨_,le_of_not_gt h⟩)
        (cg_tensor_mem_degree a))
  have HH := Submodule.topologicalClosure_mono H
  rw [cg_L2Hermite_dense] at HH
  exact eq_top_iff.mpr HH

theorem cg_high_closure_eq_orthogonal_low (k s : ℕ) :
    (cgHighSpace k s).topologicalClosure = (cgLowSpace k s)ᗮ := by
  let H := cgHighSpace k s
  let L := cgLowSpace k s
  change H.topologicalClosure = Lᗮ
  have hle : H.topologicalClosure ≤ Lᗮ :=
    Submodule.topologicalClosure_minimal _ (cg_high_orthogonal_low k s) L.isClosed_orthogonal
  have hinf : H.topologicalClosureᗮ ⊓ Lᗮ = ⊥ := by
    rw [Submodule.orthogonal_closure,Submodule.inf_orthogonal, sup_comm]
    rw [← Submodule.orthogonal_closure]
    change (cgLowSpace k s ⊔ cgHighSpace k s).topologicalClosureᗮ = ⊥
    rw [cg_low_sup_high_dense,Submodule.top_orthogonal_eq_bot]
  have hsum := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  simpa only [hinf,sup_bot_eq] using hsum

set_option maxHeartbeats 850000 in
theorem cg_scalarOperator_bound_high {k s : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : r^2 ≤ 1) {v : cgL2 k} (hv : v ∈ (cgLowSpace k s)ᗮ) :
    ‖cgGaussOperator (cgScalarCorr k r) (cg_scalarCorr_contraction k hr) v‖ ≤ r^s * ‖v‖ := by
  let T := cgGaussOperator (cgScalarCorr k r) (cg_scalarCorr_contraction k hr)
  change ‖T v‖ ≤ r^s*‖v‖
  rw [← cg_high_closure_eq_orthogonal_low] at hv
  have hclosed : IsClosed {u : cgL2 k | ‖T u‖ ≤ r^s * ‖u‖} := by
    apply isClosed_le
    · exact T.continuous.norm
    · exact continuous_const.mul continuous_norm
  refine closure_minimal ?_ hclosed hv
  intro u hu
  change u ∈ ⨆ n : {n : ℕ // s ≤ n}, cgDegreeSpace k n at hu
  obtain ⟨f,hf,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hu
  classical
  let ι := {n : ℕ // s ≤ n}
  let l (i : ι) : cgDegreeSpace k i := ⟨f i,hf i⟩
  let w (i : ι) : cgDegreeSpace k i := r^(i:ℕ) • l i
  have hFam := (cg_degreeSpace_family k).comp (f := fun i : ι => (i:ℕ)) Subtype.val_injective
  have hl := hFam.norm_sum l f.support
  have hw := hFam.norm_sum w f.support
  change ‖(∑ i ∈ f.support, f i)‖^2 = ∑ i ∈ f.support, ‖l i‖^2 at hl
  change ‖(∑ i ∈ f.support, r^(i:ℕ) • f i)‖^2 = ∑ i ∈ f.support, ‖w i‖^2 at hw
  change ‖T (f.sum fun _ z => z)‖ ≤ r^s * ‖f.sum fun _ z => z‖
  simp only [Finsupp.sum,map_sum]
  have he (i : ι) : T (f i) = r^(i:ℕ) • f i := cg_operator_eq_degree hr (hf i)
  simp_rw [he]
  have hn : 0 ≤ r^s * ‖∑ i ∈ f.support, f i‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hn).mp
  rw [hw,mul_pow,hl,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  unfold w
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr0 _),mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hr0 _) (pow_le_pow_of_le_one hr0 hr1 i.prop) 2)
    (sq_nonneg _)

end CondGeoVerif
end CGSource65

-- CGChaosFullContraction
section CGSource66

open MeasureTheory ProbabilityTheory InnerProductSpace Set Submodule
open scoped ENNReal Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_polyAt_degree_le {k : ℕ} (i : Fin k) (p : Polynomial ℝ) :
    (cgPolyAt i p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  unfold cgPolyAt
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  simp only [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simp only [MvPolynomial.totalDegree_C,zero_add,MvPolynomial.totalDegree_X_pow]
    exact Polynomial.le_natDegree_of_mem_supp n hn)

theorem cg_tensorPoly_degree_le {k : ℕ} (a : Fin k → ℕ) :
    (cgTensorPoly a).totalDegree ≤ cgDegree a := by
  unfold cgTensorPoly cgDegree
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  exact (cg_polyAt_degree_le i (cgHermiteSequence (a i))).trans_eq
    (cgHermiteSequence.natDegree_eq (a i))

theorem cg_orthogonal_low_of_polynomial_orthogonality {k s : ℕ}
    (b : Vec k → ℝ) (hb : MemLp b 2 (gauss k))
    (horth : ∀ q : MvPolynomial (Fin k) ℝ, q.totalDegree < s →
        ∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k) = 0) :
    hb.toLp b ∈ (cgLowSpace k s)ᗮ := by
  unfold cgLowSpace
  rw [← Submodule.iInf_orthogonal]
  rw [Submodule.mem_iInf]
  intro n
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  have H : cgDegreeSpace k n ≤ (innerSL ℝ (hb.toLp b)).toLinearMap.ker := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change cgDegree a = (n:ℕ) at ha
    change ⟪hb.toLp b,cgL2Hermite a⟫ = 0
    rw [MeasureTheory.L2.inner_def]
    have hev : (∫ x, ⟪(hb.toLp b) x,cgL2Hermite a x⟫ ∂(gauss k)) =
        ∫ x, b x * MvPolynomial.eval (fun i => x i) (cgTensorPoly a) ∂(gauss k) := by
      apply integral_congr_ae
      filter_upwards [hb.coeFn_toLp,(cg_tensorHermite_memLp a).coeFn_toLp] with x hx hy
      have hy' : cgL2Hermite a x = cgTensorHermite a x := hy
      simp [hx,hy',cg_tensorPoly_eval,mul_comm]
    rw [hev]
    exact horth _ ((cg_tensorPoly_degree_le a).trans_lt (ha ▸ n.prop))
  have HH := H hu
  change ⟪hb.toLp b,u⟫ = 0 at HH
  rwa [real_inner_comm]

theorem cg_L2_toLp_norm {k : ℕ} {f : Vec k → ℝ} (hf : MemLp f 2 (gauss k)) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, f x^2 ∂(gauss k)) := by
  rw [← cg_gauss_realL2_norm]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem cg_zero_of_zero_opNorm {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (h0 : opNorm R = 0) : R = 0 := by
  have hL : R.toEuclideanLin.toContinuousLinearMap = 0 :=
    norm_eq_zero.mp ((cg_opNorm_eq_euclidean R).symm ▸ h0)
  have he : R.toEuclideanLin = 0 := by
    apply LinearMap.ext
    intro x
    exact congrFun (congrArg DFunLike.coe hL) x
  exact Matrix.toEuclideanLin.injective (by simpa using he)

set_option maxHeartbeats 850000 in
theorem cg_gauss_full_contraction {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (hR : IsContraction R) (s : ℕ) (b c : Vec k → ℝ)
    (hb : MemLp b 2 (gauss k)) (hc : MemLp c 2 (gauss k))
    (horth : ∀ q : MvPolynomial (Fin k) ℝ, q.totalDegree < s →
        ∫ z, b z * MvPolynomial.eval (fun i => z i) q ∂(gauss k) = 0) :
    |∫ p, b p.1 * c p.2 ∂(corrPair R)| ≤
      opNorm R ^ s * Real.sqrt (∫ z, b z^2 ∂(gauss k)) * Real.sqrt (∫ z, c z^2 ∂(gauss k)) := by
  by_cases hs : s = 0
  · simpa [hs] using cg_corrPair_cauchy R hR b c hb hc
  by_cases h0 : opNorm R = 0
  · have hmean : (∫ z, b z ∂(gauss k)) = 0 := by
      simpa using horth 1 (by simpa using Nat.pos_of_ne_zero hs)
    have H := cg_corrPair_centered_independent b c (hb.integrable one_le_two) (hc.integrable one_le_two) hmean
    rw [cg_zero_of_zero_opNorm R h0]
    rw [H,abs_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (cg_opNorm_nonneg _) _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hpos : 0 < opNorm R := lt_of_le_of_ne (cg_opNorm_nonneg R) (Ne.symm h0)
  obtain ⟨r,hr0,hr1,S,hS,hn,hsR,hrR⟩ := cg_gauss_normalize_cross R hR hpos
  have hr : r^2 ≤ 1 := by nlinarith
  let A := cgScalarCorr k r
  let ha : IsContraction A := cg_scalarCorr_contraction k hr
  have hRS : A*S = R := by
    dsimp [A,cgScalarCorr]
    simpa [Matrix.smul_mul] using hsR
  let hAS : IsContraction (A*S) := hRS.symm ▸ hR
  have hcomp := cg_gaussOperator_comp A S ha hS hAS
  have hop : (cgGaussOperator A ha).comp (cgGaussOperator S hS) = cgGaussOperator R hR := by
    rw [hcomp]
    cases hRS
    rfl
  let f := hb.toLp b
  let g := hc.toLp c
  have hl : f ∈ (cgLowSpace k s)ᗮ := cg_orthogonal_low_of_polynomial_orthogonality b hb horth
  have H : ‖cgGaussOperator A ha f‖ ≤ r^s * ‖f‖ := cg_scalarOperator_bound_high hr0.le hr1 hr hl
  have H' := cg_gaussOperator_le S hS g
  have hsA : Aᵀ = A := cg_scalarCorr_symm k r
  rw [← cg_pairing_congr_rep R hR hb hc,← cg_gaussOperator_inner R hR (hb.toLp b) (hc.toLp c),← hop,
    ContinuousLinearMap.comp_apply, cg_gaussOperator_symmetric A ha hsA,
    ← cg_L2_toLp_norm hb,← cg_L2_toLp_norm hc,← hrR]
  change |⟪cgGaussOperator S hS g,cgGaussOperator A ha f⟫| ≤ r^s * ‖f‖ * ‖g‖
  calc
    _ ≤ ‖cgGaussOperator S hS g‖ * ‖cgGaussOperator A ha f‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖g‖ * (r^s * ‖f‖) := mul_le_mul H' H (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem cg_lowChaos_proved : cgLowChaosEstimate := by
  intro k R hR j b hb horth
  have H := cg_gauss_full_contraction R hR ((j:ℕ)+1) b b hb hb horth
  convert H using 1
  rw [mul_assoc, ← pow_two, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

end CondGeoVerif
end CGSource66

-- CGProtocolLowerWrapper
section CGSource67

open MeasureTheory ProbabilityTheory Set ProjLikeRetr.Stiefel
open scoped ENNReal Matrix

namespace CondGeoVerif

def cgAllocationTheorem : Prop :=
  ∀ {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g) (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : IsContraction A) (j : Fin 2) (ξ : ℝ) (hξ : 0 < ξ),
    (∃ e : Vec k → Vec k → ℝ, Measurable (fun p : Vec k × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (Dfga f g A u) - ξ ≤ ∫ z, e u z * ind (Dfga f g A u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (Dfga f g A u))

theorem cg_protocol_allocation_proved : cgAllocationTheorem := by
  intro k hk η hη0 hη1 f g hf hg A hA j ξ hξ
  exact cg_protocol_measurable_alloc j hη0.le (by linarith) (Dfga f g A)
    (cg_Dfga_joint f g hf hg A) ξ hξ

set_option maxHeartbeats 850000 in
theorem cg_protocol_lower_family_dim (alloc : cgAllocationTheorem)
    {k D : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D) (F : Set (Vec k → Bool))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (f g : Vec k → Bool) (hf : Measurable f)
    (hg : Measurable g) (hgF : g ∈ F) (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsContraction A)
    (j : Fin 2) (Γ : ℝ) (hΓ : Jprog j f g A η = Γ) (hΓ0 : 0 < Γ)
    (ε : ℝ) (hε : ε ≤ Γ / 8) (Q : ProbabilityMeasure (Vec (k+D) × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (fun _ => η))
    (V : IVerifier (k+D)) (hcomp : ICompleteAt V Q (projClass F (k+D)) ε (1 / 3))
    (hsound : ISound V (projClass F (k+D)) ε (1 / 3)) :
    let ell : ℕ := ⌈128 * Real.log 24 / (Γ / 2) ^ 2⌉₊
    (j = 0 → Real.sqrt (D : ℝ) / (100 * k) < (V.m : ℝ) + ell) ∧
    (j = 1 → (D : ℝ) / (100 * k ^ 2) < (V.m : ℝ) + ell) := by
  intro ell
  have ha := alloc hk hη0 hη1 f g hf hg A hA j (Γ/4) (by positivity)
  obtain ⟨⟨e,he,hE⟩,hm⟩ := ha
  have heE := fun u => (hE u).1
  have hgain0 := cg_protocol_gain_from_local hη0.le (by linarith) f g hf hg A j e he heE (Γ/4)
    (fun u => (hE u).2) hm
  have hgain : Γ/2 ≤ gainOf e f g A := by rw [hΓ] at hgain0; linarith
  obtain ⟨ν,hν⟩ := cg_exists_rotInvStiefelLaw hkD
  let PV := cg_protocol_hiddenFamily (D := D) j f hf e he heE
  have hPV (a : Matrix (Fin D) (Fin k) ℝ) :
      IsLabelLaw (PV a : Measure (Vec (k+D) × Bool)) (fun x => f (splitU x)) (hiddenErr e a) :=
    cg_protocol_hiddenFamily_law j f hf e he heE a
  have hv : ∀ᵐ a ∂(ν : Measure (Matrix (Fin D) (Fin k) ℝ)), a ∈ stiefel D k := ae_iff.mpr hν.1
  have hG : ∀ᵐ a ∂(ν : Measure (Matrix (Fin D) (Fin k) ℝ)),
      GaussMarginal (PV a : Measure (Vec (k+D) × Bool)) :=
    Filter.Eventually.of_forall (fun a => (hPV a).1)
  have ho : ∀ᵐ a ∂(ν : Measure (Matrix (Fin D) (Fin k) ℝ)),
      opt (PV a : Measure (Vec (k+D) × Bool)) (projClass F (k+D)) ≤ η - Γ/2 := by
    filter_upwards [hv] with a ha
    exact (cg_protocol_comparator j f g hf hg A hA e he heE F hgF a ha).trans
      (sub_le_sub_left hgain η)
  have hw (n : ℕ) : Measurable (fun a => sampleLaw (PV a) n) :=
    cg_protocol_hidden_sample_measurable hη0 (by linarith) j f hf e he heE Q hQ n
  have t := cg_protocol_reduction V Q (fun x => f (splitU x))
    (hf.comp cg_splitU_continuous.measurable) hη0.le hη1.le (g := Γ/2)
    (by positivity) (by linarith) hQ (projClass F (k+D)) hcomp hsound ν PV hG ho hw
  let n := V.m + ell
  change 1/4 ≤ MarkovChainCLT.tvDist
    (frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ)) (fun a => (PV a : Measure _)) n)
    (sampleLaw Q n) at t
  have hn : (n : ℝ) = (V.m : ℝ) + ell := by dsimp [n]; push_cast; rfl
  have contra (hn0 : j = 0 → (n : ℝ) ≤ Real.sqrt D / (100 * k))
      (hn1 : j = 1 → (n : ℝ) ≤ D / (100 * k ^ 2)) : False := by
    have H := cg_eq_B_5_of_lowChaos cg_lowChaos_proved hk hkD hη0 hη1 f hf j e he heE Q hQ PV
      (fun a _ => hPV a) ν hν n hn0 hn1
    have hlt : MarkovChainCLT.tvDist
        (frameMixture (ν : Measure (Matrix (Fin D) (Fin k) ℝ)) (fun a => (PV a : Measure _)) n)
        (sampleLaw Q n) < 1/6 := H.2.1.trans_lt H.2.2
    exact (not_lt_of_ge t) (hlt.trans (by norm_num))
  constructor
  · intro j0
    by_contra! h
    exact contra (fun _ => hn.trans_le h) (fun j1 => False.elim ((by decide : (0 : Fin 2) ≠ 1) (j0.symm.trans j1)))
  · intro j1
    by_contra! h
    exact contra (fun j0 => False.elim ((by decide : (0 : Fin 2) ≠ 1) (j0.symm.trans j1))) (fun _ => hn.trans_le h)

set_option maxHeartbeats 850000 in
theorem cg_protocol_lower_family (alloc : cgAllocationTheorem)
    {k d : ℕ} (hk : 1 ≤ k) (hd : 2*k ≤ d) (F : Set (Vec k → Bool))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (f g : Vec k → Bool) (hf : Measurable f)
    (hg : Measurable g) (hgF : g ∈ F) (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsContraction A)
    (j : Fin 2) (Γ : ℝ) (hΓ : Jprog j f g A η = Γ) (hΓ0 : 0 < Γ)
    (ε : ℝ) (hε : ε ≤ Γ / 8) (Q : ProbabilityMeasure (Vec d × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec d × Bool)) (frameRule f (coordFrame d k)) (fun _ => η))
    (V : IVerifier d) (hcomp : ICompleteAt V Q (projClass F d) ε (1 / 3))
    (hsound : ISound V (projClass F d) ε (1 / 3)) :
    let ell : ℕ := ⌈128 * Real.log 24 / (Γ / 2) ^ 2⌉₊
    (j = 0 → Real.sqrt ((d : ℝ) - k) / (100 * k) < (V.m : ℝ) + ell) ∧
    (j = 1 → ((d : ℝ) - k) / (100 * k ^ 2) < (V.m : ℝ) + ell) := by
  let D := d-k
  have hD : k+D=d := by dsimp [D]; omega
  have hkD : k ≤ D := by dsimp [D]; omega
  clear_value D
  subst d
  have HD : (((k+D : ℕ) : ℝ)-k) = D := by push_cast; ring
  simpa only [HD] using cg_protocol_lower_family_dim alloc hk hkD F hη0 hη1 f g hf hg hgF A
    hA j Γ hΓ hΓ0 ε hε Q hQ V hcomp hsound

end CondGeoVerif
end CGSource67
open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel CondGeoVerif
open scoped Matrix ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000 in
theorem solution {K d : ℕ} (hK : 1 ≤ K) (hd : 2 * K ≤ d) (F : Set (Vec K → Bool))
    (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) (hFtb : GaussTotallyBounded F)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (f g : Vec K → Bool) (hfF : f ∈ F) (hgF : g ∈ F)
    (A : Matrix (Fin K) (Fin K) ℝ) (hA : IsContraction A) (j : Fin 2) (Γ : ℝ)
    (hΓ : Jprog j f g A η = Γ) (hΓ0 : 0 < Γ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Γ / 8)
    (Q : ProbabilityMeasure (Vec d × Bool))
    (hQ : IsLabelLaw (Q : Measure (Vec d × Bool)) (frameRule f (coordFrame d K)) (fun _ => η))
    (V : IVerifier d) (hcomp : ICompleteAt V Q (projClass F d) ε (1 / 3))
    (hsound : ISound V (projClass F d) ε (1 / 3)) :
    let ℓ : ℕ := ⌈128 * Real.log 24 / (Γ / 2) ^ 2⌉₊
    (j = 0 → Real.sqrt ((d : ℝ) - K) / (100 * K) < (V.m : ℝ) + ℓ) ∧
    (j = 1 → ((d : ℝ) - K) / (100 * K ^ 2) < (V.m : ℝ) + ℓ) := by
  exact cg_protocol_lower_family cg_protocol_allocation_proved hK hd F hη0 hη1 f g (hFm f hfF)
    (hFm g hgF) hgF A hA j Γ hΓ hΓ0 ε hε Q hQ V hcomp hsound
#print axioms solution
