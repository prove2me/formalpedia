-- Prove2me | solution 1 for WassVarReg.Boundary.theorem_1_III
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:00:16.871215+00:00
-- url     : https://prove2.me/submissions/709a2650-1adb-4903-a527-53ea553f7dd8

import Mathlib
import Definitions.hex_50.hex_ed.Def_WassVarReg_Boundary_Setting

open MeasureTheory Filter Topology
open scoped ENNReal

namespace E4Aux

theorem rk_mcd_mgf {Ω : Type*} [MeasurableSpace Ω] (B t : ℝ) : ∀ (m : ℕ)
    (μ : Fin m → Measure Ω), (∀ i, IsProbabilityMeasure (μ i)) → ∀ (c : Fin m → ℝ)
    (f : (Fin m → Ω) → ℝ), Measurable f → (∀ x, |f x| ≤ B) →
    (∀ x i z, |f x - f (Function.update x i z)| ≤ c i) →
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂(Measure.pi μ))) ∂(Measure.pi μ)
      ≤ Real.exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  intro m
  induction m with
  | zero =>
    intro μ hμ c f hf hB hbd
    have hcst : ∀ x, f x = f (fun i => i.elim0) := fun x => congrArg f (Subsingleton.elim _ _)
    simp [hcst]
  | succ m ih =>
    intro μ hμ c f hf hB hbd
    set πm : Measure (Fin m → Ω) := Measure.pi fun j => μ j.succ with hπm
    haveI : IsProbabilityMeasure πm := by rw [hπm]; infer_instance
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Ω) 0 with he
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod πm) := by
      have := measurePreserving_piFinSuccAbove μ 0
      have h2 : (fun j : Fin m => μ (Fin.succAbove 0 j)) = fun j => μ j.succ := by
        funext j; simp
      rw [h2] at this
      exact this
    have hes : ∀ p : Ω × (Fin m → Ω), e.symm p = Fin.cons p.1 p.2 := by
      intro p
      simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
    have hint : ∀ φ : (Fin (m+1) → Ω) → ℝ, ∫ x, φ x ∂(Measure.pi μ)
        = ∫ p, φ (Fin.cons p.1 p.2) ∂((μ 0).prod πm) := by
      intro φ
      rw [← hmp.symm.integral_comp' (g := φ)]
      simp only [hes]
    obtain ⟨a0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure (μ 0)
    have hc : 0 ≤ c 0 := (abs_nonneg _).trans (hbd (fun _ => a0) 0 a0)
    have hgm : Measurable (fun p : Ω × (Fin m → Ω) => f (Fin.cons p.1 p.2)) := by
      have : (fun p : Ω × (Fin m → Ω) => f (Fin.cons p.1 p.2)) = f ∘ e.symm := by
        funext p; simp [hes]
      rw [this]; exact hf.comp e.symm.measurable
    have hgint : Integrable (fun p : Ω × (Fin m → Ω) => f (Fin.cons p.1 p.2)) ((μ 0).prod πm) :=
      Integrable.mono' (integrable_const B) hgm.aestronglyMeasurable
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hB _)
    set h : Ω → ℝ := fun a => ∫ y, f (Fin.cons a y) ∂πm with hh
    have hhm : Measurable h := by
      have := StronglyMeasurable.integral_prod_right (ν := πm)
        (f := fun a y => f (Fin.cons a y)) hgm.stronglyMeasurable
      exact this.measurable
    have hhB : ∀ a, |h a| ≤ B := by
      intro a
      have : ‖h a‖ ≤ B := by
        refine (norm_integral_le_of_norm_le_const (C := B) ?_).trans (by simp)
        exact ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hB _
      simpa [Real.norm_eq_abs] using this
    have hslice : ∀ a, Integrable (fun y => f (Fin.cons a y)) πm := by
      intro a
      exact Integrable.mono' (integrable_const B)
        (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hB _)
    have hhd : ∀ a a', h a - h a' ≤ c 0 := by
      intro a a'
      simp only [hh]
      rw [← integral_sub (hslice a) (hslice a')]
      have : ∫ y, (f (Fin.cons a y) - f (Fin.cons a' y)) ∂πm ≤ ∫ _y, c 0 ∂πm := by
        refine integral_mono (by exact (hslice a).sub (hslice a')) (integrable_const (c 0)) ?_
        intro y
        have := hbd (Fin.cons a y) 0 a'
        rw [Fin.update_cons_zero] at this
        exact (le_abs_self _).trans this
      simpa using this
    set E := ∫ y, f y ∂(Measure.pi μ) with hE
    have hE' : E = ∫ a, h a ∂(μ 0) := by
      rw [hE, hint f]
      exact integral_prod _ hgint
    have hK : ∀ a, ∫ y, Real.exp (t * (f (Fin.cons a y) - h a)) ∂πm
        ≤ Real.exp (t ^ 2 * (∑ j : Fin m, c j.succ ^ 2) / 8) := by
      intro a
      refine ih (fun j => μ j.succ) (fun j => hμ _) (fun j => c j.succ)
        (fun y => f (Fin.cons a y)) (hgm.comp (measurable_const.prodMk measurable_id))
        (fun y => hB _) ?_
      intro x i z
      rw [Fin.cons_update]
      exact hbd _ _ _
    set K := Real.exp (t ^ 2 * (∑ j : Fin m, c j.succ ^ 2) / 8) with hKdef
    set lo := sInf (Set.range h) with hlo
    have hbdd : BddBelow (Set.range h) := ⟨-B, by
      rintro _ ⟨a, rfl⟩; have := hhB a; exact (abs_le.mp this).1⟩
    have hIcc : ∀ a, h a - E ∈ Set.Icc (lo - E) (lo + c 0 - E) := by
      intro a
      constructor
      · have : lo ≤ h a := csInf_le hbdd ⟨a, rfl⟩
        linarith
      · have : h a - c 0 ≤ lo := le_csInf ⟨h a0, a0, rfl⟩ (by
          rintro _ ⟨a', rfl⟩; have := hhd a a'; linarith)
        linarith
    have hX0 : ∫ a, (h a - E) ∂(μ 0) = 0 := by
      rw [integral_sub, hE']
      · simp
      · exact Integrable.mono' (integrable_const B) hhm.aestronglyMeasurable
          (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hhB a)
      · exact integrable_const _
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hhm.sub measurable_const).aemeasurable (ae_of_all _ hIcc) hX0
    have hmgf := hsg.mgf_le t
    have hcc : (((‖lo + c 0 - E - (lo - E)‖₊ / 2) ^ 2 : NNReal) : ℝ) = c 0 ^ 2 / 4 := by
      have : lo + c 0 - E - (lo - E) = c 0 := by ring
      rw [this]
      push_cast
      rw [Real.norm_eq_abs, abs_of_nonneg hc]; ring
    rw [hcc] at hmgf
    unfold ProbabilityTheory.mgf at hmgf
    rw [hint]
    have hexpint : Integrable (fun p : Ω × (Fin m → Ω) =>
        Real.exp (t * (f (Fin.cons p.1 p.2) - E))) ((μ 0).prod πm) := by
      refine Integrable.mono' (integrable_const (Real.exp (|t| * (B + |E|)))) ?_ ?_
      · exact (Real.measurable_exp.comp ((hgm.sub measurable_const).const_mul t)).aestronglyMeasurable
      · refine ae_of_all _ fun p => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have h1 := hB (Fin.cons p.1 p.2)
        calc t * (f (Fin.cons p.1 p.2) - E) ≤ |t * (f (Fin.cons p.1 p.2) - E)| := le_abs_self _
          _ = |t| * |f (Fin.cons p.1 p.2) - E| := abs_mul _ _
          _ ≤ |t| * (B + |E|) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact (abs_sub _ _).trans (by linarith)
    rw [integral_prod _ hexpint]
    have hhint : Integrable (fun a => Real.exp (t * (h a - E))) (μ 0) := by
      refine Integrable.mono' (integrable_const (Real.exp (|t| * (B + |E|)))) ?_ ?_
      · exact (Real.measurable_exp.comp ((hhm.sub measurable_const).const_mul t)).aestronglyMeasurable
      · refine ae_of_all _ fun a => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have h1 := hhB a
        calc t * (h a - E) ≤ |t * (h a - E)| := le_abs_self _
          _ = |t| * |h a - E| := abs_mul _ _
          _ ≤ |t| * (B + |E|) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact (abs_sub _ _).trans (by linarith)
    calc ∫ a, ∫ y, Real.exp (t * (f (Fin.cons (a, y).1 (a, y).2) - E)) ∂πm ∂(μ 0)
        ≤ ∫ a, Real.exp (t * (h a - E)) * K ∂(μ 0) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun a => integral_nonneg fun y =>
            (Real.exp_pos _).le) (hhint.mul_const K) (ae_of_all _ fun a => ?_)
          have heq : ∀ y, Real.exp (t * (f (Fin.cons (a, y).1 (a, y).2) - E))
              = Real.exp (t * (h a - E)) * Real.exp (t * (f (Fin.cons a y) - h a)) := by
            intro y; rw [← Real.exp_add]; ring_nf
          simp only [heq]
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hK a) (Real.exp_pos _).le
      _ = (∫ a, Real.exp (t * (h a - E)) ∂(μ 0)) * K := integral_mul_const _ _
      _ ≤ Real.exp (c 0 ^ 2 / 4 * t ^ 2 / 2) * K :=
          mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
          rw [hKdef, ← Real.exp_add, Fin.sum_univ_succ]; ring_nf

theorem rk_bdd_diff {Ω : Type*} {m : ℕ} (c : Fin m → ℝ) (f : (Fin m → Ω) → ℝ)
    (hbd : ∀ x i z, |f x - f (Function.update x i z)| ≤ c i) (x y : Fin m → Ω) :
    |f x - f y| ≤ ∑ i, c i := by
  classical
  have key : ∀ s : Finset (Fin m), |f x - f (s.piecewise y x)| ≤ ∑ i ∈ s, c i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert hi]
      have := hbd (s.piecewise y x) i (y i)
      calc |f x - f (Function.update (s.piecewise y x) i (y i))|
          ≤ |f x - f (s.piecewise y x)| + |f (s.piecewise y x) - f (Function.update (s.piecewise y x) i (y i))| :=
            abs_sub_le _ _ _
        _ ≤ _ := by linarith
  simpa using key Finset.univ

theorem mcdiarmid_core {A : Type*} [MeasurableSpace A] (n : ℕ)
    (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin n → A) → ℝ) (hf : Measurable f) (c : Fin n → ℝ)
    (hc : ∀ (i : Fin n) (x : Fin n → A) (a : A), |f x - f (Function.update x i a)| ≤ c i)
    (t : ℝ) (ht : 0 < t) :
    Measure.pi μ {x | t ≤ f x - ∫ y, f y ∂(Measure.pi μ)} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  set πn := Measure.pi μ with hπn
  set S := ∑ i, c i ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [div_zero, Real.exp_zero, ENNReal.ofReal_one]; exact prob_le_one
  obtain ⟨x0⟩ : Nonempty (Fin n → A) := ⟨fun i => (nonempty_of_isProbabilityMeasure (μ i)).some⟩
  set B := |f x0| + ∑ i, c i with hB
  have hBd : ∀ x, |f x| ≤ B := by
    intro x
    have := rk_bdd_diff c f (fun x i z => hc i x z) x x0
    have := abs_sub_abs_le_abs_sub (f x) (f x0)
    linarith
  set E := ∫ y, f y ∂πn with hE
  set s : ℝ := 4 * t / S with hs
  have hs0 : 0 ≤ s := by positivity
  have hmgf := rk_mcd_mgf B s n μ (fun i => inferInstance) c f hf hBd (fun x i z => hc i x z)
  have hint : Integrable (fun x => Real.exp (s * (f x - E))) πn := by
    refine Integrable.mono' (integrable_const (Real.exp (|s| * (B + |E|)))) ?_ ?_
    · exact (Real.measurable_exp.comp ((hf.sub measurable_const).const_mul s)).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have h1 := hBd x
      calc s * (f x - E) ≤ |s * (f x - E)| := le_abs_self _
        _ = |s| * |f x - E| := abs_mul _ _
        _ ≤ |s| * (B + |E|) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (abs_sub _ _).trans (by linarith)
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := πn)
    (X := fun x => f x - E) t hs0 hint
  unfold ProbabilityTheory.mgf at hch
  have hfin : Real.exp (-s * t) * Real.exp (s ^ 2 * S / 8) = Real.exp (-2 * t ^ 2 / S) := by
    rw [← Real.exp_add]; congr 1
    rw [hs]; field_simp; ring
  have hreal : πn.real {x | t ≤ f x - E} ≤ Real.exp (-2 * t ^ 2 / S) := by
    refine hch.trans ?_
    rw [← hfin]
    exact mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal



noncomputable def wAvg {Z : Type*} {n : ℕ} (S : Fin n → Z) (h : Z → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, h (S i)

theorem wAvg_bd {Z : Type*} {n : ℕ} (S : Fin n → Z) (h : Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, 0 ≤ h z ∧ h z ≤ M) : 0 ≤ wAvg S h ∧ wAvg S h ≤ M := by
  unfold wAvg
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [hM]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hb _).1)
  · have : ∑ i, h (S i) ≤ n * M := by
      calc ∑ i, h (S i) ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => (hb _).2
        _ = n * M := by simp
    calc 1 / (n:ℝ) * ∑ i, h (S i) ≤ 1 / n * (n * M) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = M := by field_simp

theorem wAvg_update {Z : Type*} {n : ℕ} (S : Fin n → Z) (i : Fin n) (z : Z) (h : Z → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ z, 0 ≤ h z ∧ h z ≤ M) :
    |wAvg S h - wAvg (Function.update S i z) h| ≤ M / n := by
  unfold wAvg
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [Function.update_self]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / n)]
    have : |h (S i) - h z| ≤ M := by
      have := hb (S i); have := hb z
      rw [abs_le]; constructor <;> linarith
    calc 1 / (n:ℝ) * |h (S i) - h z| ≤ 1 / n * M := mul_le_mul_of_nonneg_left this (by positivity)
      _ = M / n := by ring
  · intro j _ hj; rw [Function.update_of_ne hj]; ring
  · simp

theorem int_bd {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (h : Z → ℝ) (M : ℝ) (hb : ∀ z, 0 ≤ h z ∧ h z ≤ M) : 0 ≤ ∫ z, h z ∂P ∧ ∫ z, h z ∂P ≤ M := by
  constructor
  · exact integral_nonneg fun z => (hb z).1
  · have := integral_mono_of_nonneg (μ := P) (f := h) (g := fun _ => M)
      (ae_of_all _ fun z => (hb z).1) (integrable_const M) (ae_of_all _ fun z => (hb z).2)
    simpa using this

theorem iSup_diff {ι : Type*} (g g' : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : BddAbove (Set.range g)) (hg' : BddAbove (Set.range g'))
    (h : ∀ i, |g i - g' i| ≤ c) : |(⨆ i, g i) - ⨆ i, g' i| ≤ c := by
  rcases isEmpty_or_nonempty ι with hE | hne
  · simp [Real.iSup_of_isEmpty, hc]
  have key : ∀ (a b : ι → ℝ), BddAbove (Set.range b) → (∀ i, a i - b i ≤ c) →
      (⨆ i, a i) - (⨆ i, b i) ≤ c := by
    intro a b hb hab
    have : (⨆ i, a i) ≤ (⨆ i, b i) + c :=
      ciSup_le fun i => by have := le_ciSup hb i; have := hab i; linarith
    linarith
  rw [abs_le]
  constructor
  · have := key g' g hg (fun i => by have := (abs_le.mp (h i)).1; linarith)
    linarith
  · exact key g g' hg' (fun i => (abs_le.mp (h i)).2)


open WassVarReg.Boundary

theorem ud_term_bd {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z) {n : ℕ}
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (ω : Fin n → Z) (h : H) :
    |wAvg ω (h : Z → ℝ) - ∫ z, (h : Z → ℝ) z ∂(P : Measure Z)| ≤ M := by
  have h1 := wAvg_bd ω (h : Z → ℝ) M hM (hH h h.2).2
  have h2 := int_bd (P : Measure Z) (h : Z → ℝ) M (hH h h.2).2
  rw [abs_le]; constructor <;> linarith

theorem ud_bdd {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z) {n : ℕ}
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (ω : Fin n → Z) :
    BddAbove (Set.range fun h : H => wAvg ω (h : Z → ℝ) - ∫ z, (h : Z → ℝ) z ∂(P : Measure Z)) :=
  ⟨M, by rintro _ ⟨h, rfl⟩; exact (abs_le.mp (ud_term_bd P H M hM hH ω h)).2⟩

theorem ud_diff {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z) {n : ℕ}
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (ω : Fin n → Z) (i : Fin n) (z : Z) :
    |uniformDeviation P H ω - uniformDeviation P H (Function.update ω i z)| ≤ M / n := by
  unfold uniformDeviation
  refine iSup_diff _ _ _ (by positivity) (ud_bdd P H M hM hH ω)
    (ud_bdd P H M hM hH (Function.update ω i z)) fun h => ?_
  have := wAvg_update ω i z (h : Z → ℝ) M hM (hH h h.2).2
  simpa [wAvg] using this

theorem mcd_ud {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z) (n : ℕ) (hn : 0 < n)
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 < M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M)
    (hm : Measurable (uniformDeviation (n := n) P H)) (t : ℝ) (ht : 0 < t) :
    MinimaxWass.DataDep.sampleLaw n P
      {ω | M * Real.sqrt (t / (2 * n)) ≤ uniformDeviation P H ω -
        ∫ ω', uniformDeviation P H ω' ∂(MinimaxWass.DataDep.sampleLaw n P)}
      ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hε : 0 < M * Real.sqrt (t / (2 * n)) := by positivity
  have := mcdiarmid_core n (fun _ => (P : Measure Z)) (uniformDeviation P H) hm
    (fun _ => M / n) (fun i ω z => ud_diff P H M hM.le hH ω i z) _ hε
  unfold MinimaxWass.DataDep.sampleLaw
  refine this.trans (le_of_eq ?_)
  congr 2
  have hsum : (∑ _i : Fin n, (M / (n:ℝ)) ^ 2 : ℝ) = M ^ 2 / n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [hsum, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp


theorem abs_iSup' {ι : Type*} (g : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i, |g i| ≤ C) :
    |⨆ i, g i| ≤ C := by
  rcases isEmpty_or_nonempty ι with hE | hne
  · simp [Real.iSup_of_isEmpty, hC]
  have hbdd : BddAbove (Set.range g) := ⟨C, by rintro _ ⟨i, rfl⟩; exact (abs_le.mp (hb i)).2⟩
  have i0 : ι := hne.some
  rw [abs_le]; constructor
  · have := le_ciSup hbdd i0; have := (abs_le.mp (hb i0)).1; linarith
  · exact ciSup_le fun i => (abs_le.mp (hb i)).2

theorem bdd_integrable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (g : Z → ℝ) (hg : Measurable g) (C : ℝ) (hb : ∀ z, |g z| ≤ C) : Integrable g μ :=
  Integrable.mono' (integrable_const C) hg.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hb z)

theorem wAvg_meas {Z : Type*} [MeasurableSpace Z] (n : ℕ) (g : Z → ℝ) (hg : Measurable g) :
    Measurable (fun S : Fin n → Z => wAvg S g) := by
  unfold wAvg
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)

theorem int_wAvg {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (g : Z → ℝ) (hg : Measurable g) (C : ℝ) (hb : ∀ z, |g z| ≤ C) :
    ∫ S, wAvg S g ∂(Measure.pi fun _ : Fin n => P) = ∫ z, g z ∂P := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold wAvg
  rw [integral_const_mul, integral_finset_sum]
  · have : ∀ i : Fin n, ∫ S, g (S i) ∂(Measure.pi fun _ : Fin n => P) = ∫ z, g z ∂P := by
      intro i
      have h1 := integral_map (μ := Measure.pi fun _ : Fin n => P) (φ := Function.eval i)
        (measurable_pi_apply i).aemeasurable (f := g)
        (by rw [(measurePreserving_eval (fun _ : Fin n => P) i).map_eq]
            exact hg.aestronglyMeasurable)
      rw [(measurePreserving_eval (fun _ : Fin n => P) i).map_eq] at h1
      exact h1.symm
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i _
    exact bdd_integrable _ _ (hg.comp (measurable_pi_apply i)) C (fun S => hb _)

def rkSw {Z : Type*} {n : ℕ} (σ : Fin n → Bool) (p : (Fin n → Z) × (Fin n → Z)) :
    (Fin n → Z) × (Fin n → Z) :=
  (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)

theorem rk_sw_mp {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (σ : Fin n → Bool) :
    MeasurePreserving (rkSw σ) ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)) := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) (fun _ => μ) (fun _ => μ)
  have hmid : MeasurePreserving (fun (q : Fin n → Z × Z) i => (if σ i then q i else (q i).swap))
      (Measure.pi fun _ => μ.prod μ) (Measure.pi fun _ => μ.prod μ) := by
    refine measurePreserving_pi (fun _ : Fin n => μ.prod μ) (fun _ => μ.prod μ)
      (f := fun i (z : Z × Z) => if σ i then z else z.swap) fun i => ?_
    by_cases h : σ i = true
    · simp only [h, if_true]; exact MeasurePreserving.id _
    · simp only [h]; exact Measure.measurePreserving_swap
  have := he.comp (hmid.comp he.symm)
  convert this using 1
  funext p
  simp only [Function.comp, rkSw]
  ext i <;> by_cases h : σ i = true <;> simp [h, MeasurableEquiv.arrowProdEquivProdArrow,
    Equiv.arrowProdEquivProdArrow]

/-- the Rademacher summand -/
noncomputable def radTerm {Z : Type*} {n : ℕ} (H : Set (Z → ℝ)) (σ : Fin n → Bool) (ω : Fin n → Z) : ℝ :=
  ⨆ h : H, (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (ω i)

theorem empRad_eq {Z : Type*} {n : ℕ} (H : Set (Z → ℝ)) (ω : Fin n → Z) :
    empRademacher H ω = (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, radTerm H σ ω := rfl

theorem rad_term_abs {Z : Type*} [MeasurableSpace Z] {n : ℕ} (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (σ : Fin n → Bool) (ω : Fin n → Z)
    (h : H) :
    |(1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (ω i)| ≤ M := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [hM]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / n)]
  have : |∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (ω i)| ≤ n * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |(if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (ω i)|
        ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => by
          have := (hH h h.2).2 (ω i)
          rw [abs_mul]; split_ifs <;> simp <;> rw [abs_of_nonneg this.1] <;> linarith [this.2]
      _ = n * M := by simp
  calc 1 / (n:ℝ) * _ ≤ 1 / n * (n * M) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = M := by field_simp

theorem radTerm_abs {Z : Type*} [MeasurableSpace Z] {n : ℕ} (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (σ : Fin n → Bool) (ω : Fin n → Z) :
    |radTerm H σ ω| ≤ M :=
  abs_iSup' _ M hM fun h => rad_term_abs H M hM hH σ ω h

theorem empRad_abs {Z : Type*} [MeasurableSpace Z] {n : ℕ} (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (ω : Fin n → Z) :
    |empRademacher H ω| ≤ M := by
  rw [empRad_eq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ n)]
  have : |∑ σ : Fin n → Bool, radTerm H σ ω| ≤ 2 ^ n * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Fin n → Bool, |radTerm H σ ω| ≤ ∑ _σ : Fin n → Bool, M :=
          Finset.sum_le_sum fun σ _ => radTerm_abs H M hM hH σ ω
      _ = 2 ^ n * M := by simp
  calc 1 / (2:ℝ) ^ n * _ ≤ 1 / 2 ^ n * (2 ^ n * M) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = M := by field_simp

theorem flip_sum {n : ℕ} (F : (Fin n → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, F (fun i => !σ i) = ∑ σ : Fin n → Bool, F σ := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.boolNot
  exact Equiv.sum_comp e F


theorem sw_term {Z : Type*} {n : ℕ} (σ : Fin n → Bool) (p : (Fin n → Z) × (Fin n → Z))
    (h : Z → ℝ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (h ((rkSw σ p).1 i) - h ((rkSw σ p).2 i))
      = (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (h (p.1 i) - h (p.2 i)) := by
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hσ : σ i = true <;> simp [rkSw, hσ]

theorem ghost_sw_le {Z : Type*} [MeasurableSpace Z] {n : ℕ} (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (σ : Fin n → Bool)
    (p : (Fin n → Z) × (Fin n → Z)) :
    ghostDeviation H (rkSw σ p) ≤ radTerm H σ p.1 + radTerm H (fun i => !σ i) p.2 := by
  rcases isEmpty_or_nonempty H with hE | hne
  · simp [ghostDeviation, radTerm, Real.iSup_of_isEmpty]
  unfold ghostDeviation
  refine ciSup_le fun h => ?_
  rw [sw_term σ p (h : Z → ℝ)]
  have e : (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * ((h : Z → ℝ) (p.1 i) - (h : Z → ℝ) (p.2 i))
      = (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (p.1 i)
        + (1 / (n : ℝ)) * ∑ i : Fin n, (if (!σ i) then (1 : ℝ) else -1) * (h : Z → ℝ) (p.2 i) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hσ : σ i = true <;> simp [hσ] <;> ring
  rw [e]
  have b1 : BddAbove (Set.range fun h : H => (1 / (n : ℝ)) * ∑ i : Fin n,
      (if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (p.1 i)) :=
    ⟨M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (rad_term_abs H M hM hH σ p.1 k)).2⟩
  have b2 : BddAbove (Set.range fun h : H => (1 / (n : ℝ)) * ∑ i : Fin n,
      (if (!σ i) then (1 : ℝ) else -1) * (h : Z → ℝ) (p.2 i)) :=
    ⟨M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (rad_term_abs H M hM hH (fun i => !σ i) p.2 k)).2⟩
  exact add_le_add (le_ciSup b1 h) (le_ciSup b2 h)


theorem sym_main {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z) (n : ℕ) (hn : 0 < n)
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M)
    (hmeas : RademacherMeasurable n P H) :
    ∫ ω, uniformDeviation P H ω ∂(MinimaxWass.DataDep.sampleLaw n P) ≤ 2 * rademacher n P H := by
  obtain ⟨hsup, hrad, hdbl⟩ := hmeas
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold MinimaxWass.DataDep.sampleLaw rademacher
  set π := Measure.pi fun _ : Fin n => (P : Measure Z) with hπ
  haveI : IsProbabilityMeasure π := by rw [hπ]; infer_instance
  set ρ := π.prod π with hρ
  set D := fun p : (Fin n → Z) × (Fin n → Z) => ghostDeviation H p with hDdef
  have hdterm : ∀ (h : H) (S S' : Fin n → Z), |wAvg S (h : Z → ℝ) - wAvg S' (h : Z → ℝ)| ≤ M := by
    intro h S S'
    have h1 := wAvg_bd S (h : Z → ℝ) M hM (hH h h.2).2
    have h2 := wAvg_bd S' (h : Z → ℝ) M hM (hH h h.2).2
    rw [abs_le]; constructor <;> linarith
  have hdterm2 : ∀ (h : H) (S S' : Fin n → Z),
      |(1 / (n : ℝ)) * ∑ i : Fin n, ((h : Z → ℝ) (S i) - (h : Z → ℝ) (S' i))| ≤ M := by
    intro h S S'
    have := hdterm h S S'
    unfold wAvg at this
    rwa [← mul_sub, ← Finset.sum_sub_distrib] at this
  have hDb : ∀ p, |D p| ≤ M := fun p => abs_iSup' _ M hM fun h => hdterm2 h p.1 p.2
  have hSb : ∀ S : Fin n → Z, |uniformDeviation P H S| ≤ M := fun S =>
    abs_iSup' _ M hM fun h => ud_term_bd P H M hM hH S h
  have hDint : Integrable D ρ := bdd_integrable ρ D hdbl M hDb
  have hsec : ∀ S, Integrable (fun S' => D (S, S')) π := fun S =>
    bdd_integrable π _ (hdbl.comp (measurable_const.prodMk measurable_id)) M (fun S' => hDb _)
  -- step 1
  have step1 : ∫ S, uniformDeviation P H S ∂π ≤ ∫ p, D p ∂ρ := by
    rw [integral_prod D hDint]
    refine integral_mono (bdd_integrable π _ hsup M hSb) hDint.integral_prod_left ?_
    intro S
    rcases isEmpty_or_nonempty H with hE | hne
    · have h0 : uniformDeviation P H S = 0 := by unfold uniformDeviation; simp [Real.iSup_of_isEmpty]
      have h1 : ∀ S', D (S, S') = 0 := by intro S'; simp [hDdef, ghostDeviation, Real.iSup_of_isEmpty]
      simp only [h0, h1, integral_zero, le_refl]
    · unfold uniformDeviation
      refine ciSup_le fun h => ?_
      have hhm := (hH h h.2).1
      have hhb := (hH h h.2).2
      have hint : Integrable (fun S' => wAvg S' (h : Z → ℝ)) π :=
        bdd_integrable π _ (wAvg_meas n _ hhm) M (fun S' => by
          have := wAvg_bd S' (h : Z → ℝ) M hM hhb
          rw [abs_le]; constructor <;> linarith [this.1, this.2])
      have hE : wAvg S (h : Z → ℝ) - ∫ w, (h : Z → ℝ) w ∂(P : Measure Z)
          = ∫ S', (wAvg S (h : Z → ℝ) - wAvg S' (h : Z → ℝ)) ∂π := by
        rw [integral_sub (integrable_const _) hint,
          int_wAvg (P : Measure Z) n hn _ hhm M (fun z => by
            have := hhb z; rw [abs_le]; constructor <;> linarith [this.1, this.2])]
        simp
      show wAvg S (h : Z → ℝ) - ∫ w, (h : Z → ℝ) w ∂(P : Measure Z) ≤ _
      rw [hE]
      refine integral_mono ((integrable_const _).sub hint) (hsec S) ?_
      intro S'
      have hbdd : BddAbove (Set.range fun h : H => (1 / (n : ℝ)) * ∑ i : Fin n,
          ((h : Z → ℝ) (S i) - (h : Z → ℝ) (S' i))) :=
        ⟨M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hdterm2 k S S')).2⟩
      have e : wAvg S (h : Z → ℝ) - wAvg S' (h : Z → ℝ) =
          (1 / (n : ℝ)) * ∑ i : Fin n, ((h : Z → ℝ) (S i) - (h : Z → ℝ) (S' i)) := by
        unfold wAvg; rw [← mul_sub, ← Finset.sum_sub_distrib]
      show wAvg S (h : Z → ℝ) - wAvg S' (h : Z → ℝ) ≤ ghostDeviation H (S, S')
      rw [e]
      exact le_ciSup hbdd h
  -- step 2
  have hswm : ∀ σ : Fin n → Bool, Measurable (fun p => D (rkSw σ p)) := fun σ =>
    hdbl.comp (rk_sw_mp (P : Measure Z) σ).measurable
  have hsw : ∀ σ : Fin n → Bool, ∫ p, D (rkSw σ p) ∂ρ = ∫ p, D p ∂ρ := by
    intro σ
    have hmp := rk_sw_mp (P : Measure Z) (n := n) σ
    have h1 := integral_map (μ := ρ) (φ := rkSw σ) hmp.measurable.aemeasurable (f := D)
      (by rw [hmp.map_eq]; exact hdbl.aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    exact h1.symm
  set W := fun p => ((2:ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, D (rkSw σ p) with hW
  have hWint : ∀ σ : Fin n → Bool, Integrable (fun p => D (rkSw σ p)) ρ := fun σ =>
    bdd_integrable ρ _ (hswm σ) M (fun p => hDb _)
  have step2 : ∫ p, D p ∂ρ = ∫ p, W p ∂ρ := by
    rw [hW, integral_const_mul, integral_finset_sum]
    · simp only [hsw, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    · intro σ _; exact hWint σ
  -- step 3 : pointwise
  have step3 : ∀ p, W p ≤ empRademacher H p.1 + empRademacher H p.2 := by
    intro p
    rw [hW]; dsimp only
    rw [empRad_eq, empRad_eq]
    have hle : ∑ σ : Fin n → Bool, D (rkSw σ p) ≤
        ∑ σ : Fin n → Bool, (radTerm H σ p.1 + radTerm H (fun i => !σ i) p.2) :=
      Finset.sum_le_sum fun σ _ => ghost_sw_le H M hM hH σ p
    rw [Finset.sum_add_distrib, flip_sum (fun σ => radTerm H σ p.2)] at hle
    have : ((2:ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool, D (rkSw σ p) ≤
        ((2:ℝ) ^ n)⁻¹ * (∑ σ : Fin n → Bool, radTerm H σ p.1 + ∑ σ : Fin n → Bool, radTerm H σ p.2) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [one_div, mul_add]
  -- step 4
  have hm1 : Measurable fun p : (Fin n → Z) × (Fin n → Z) => empRademacher H p.1 :=
    hrad.comp measurable_fst
  have hm2 : Measurable fun p : (Fin n → Z) × (Fin n → Z) => empRademacher H p.2 :=
    hrad.comp measurable_snd
  have hi1 : Integrable (fun p : (Fin n → Z) × (Fin n → Z) => empRademacher H p.1) ρ :=
    bdd_integrable ρ _ hm1 M (fun p => empRad_abs H M hM hH _)
  have hi2 : Integrable (fun p : (Fin n → Z) × (Fin n → Z) => empRademacher H p.2) ρ :=
    bdd_integrable ρ _ hm2 M (fun p => empRad_abs H M hM hH _)
  have hWi : Integrable W ρ := by
    rw [hW]; exact (integrable_finset_sum _ fun σ _ => hWint σ).const_mul _
  have hR1 : ∫ p, empRademacher H p.1 ∂ρ = ∫ ω, empRademacher H ω ∂π := by
    rw [hρ, integral_prod _ hi1]; simp
  have hR2 : ∫ p, empRademacher H p.2 ∂ρ = ∫ ω, empRademacher H ω ∂π := by
    rw [hρ, integral_prod _ hi2]; simp
  calc ∫ S, uniformDeviation P H S ∂π ≤ ∫ p, D p ∂ρ := step1
    _ = ∫ p, W p ∂ρ := step2
    _ ≤ ∫ p, (empRademacher H p.1 + empRademacher H p.2) ∂ρ :=
        integral_mono hWi (hi1.add hi2) step3
    _ = 2 * ∫ ω, empRademacher H ω ∂π := by
        rw [integral_add hi1 hi2, hR1, hR2]; ring


theorem empRad_nonneg {Z : Type*} [MeasurableSpace Z] {n : ℕ} (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) (ω : Fin n → Z) :
    0 ≤ empRademacher H ω := by
  rw [empRad_eq]
  refine mul_nonneg (by positivity) ?_
  rcases isEmpty_or_nonempty H with hE | hne
  · simp [radTerm, Real.iSup_of_isEmpty]
  let h0 : H := hne.some
  set a : (Fin n → Bool) → ℝ := fun σ => (1 / (n : ℝ)) * ∑ i : Fin n,
    (if σ i then (1 : ℝ) else -1) * (h0 : Z → ℝ) (ω i) with ha
  have hneg : ∀ σ, a (fun i => !σ i) = - a σ := by
    intro σ
    simp only [ha]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hσ : σ i = true <;> simp [hσ]
  have h0sum : ∑ σ, a σ = 0 := by
    have h1 := flip_sum a
    simp only [hneg, Finset.sum_neg_distrib] at h1
    linarith
  calc (0 : ℝ) = ∑ σ, a σ := h0sum.symm
    _ ≤ ∑ σ : Fin n → Bool, radTerm H σ ω := by
        refine Finset.sum_le_sum fun σ _ => ?_
        exact le_ciSup (f := fun h : H => (1 / (n : ℝ)) * ∑ i : Fin n,
          (if σ i then (1 : ℝ) else -1) * (h : Z → ℝ) (ω i))
          ⟨M, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (rad_term_abs H M hM hH σ ω k)).2⟩ h0

theorem rademacher_nonneg {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z) (n : ℕ)
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M) : 0 ≤ rademacher n P H :=
  integral_nonneg fun ω => empRad_nonneg H M hM hH ω

theorem ec5_core {Z : Type*} [MeasurableSpace Z]
    (Ptrue : ProbabilityMeasure Z) (n : ℕ) (hn : 0 < n)
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M)
    (hmeas : RademacherMeasurable n Ptrue H)
    (t : ℝ) (ht : 0 < t) :
    MinimaxWass.DataDep.sampleLaw n Ptrue
      {ω | ¬ ∀ h ∈ H, (1 / (n : ℝ)) * ∑ i : Fin n, h (ω i) ≤
        (∫ z, h z ∂(Ptrue : Measure Z)) + 2 * rademacher n Ptrue H +
          M * Real.sqrt (t / (2 * n))} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  have hR := rademacher_nonneg Ptrue n H M hM hH
  rcases hM.lt_or_eq with hMp | hM0
  · refine le_trans (measure_mono ?_) (mcd_ud Ptrue n hn H M hMp hH hmeas.1 t ht)
    intro ω hω
    simp only [Set.mem_setOf_eq, not_forall, not_le] at hω
    obtain ⟨h, hh, hlt⟩ := hω
    have hsym := sym_main Ptrue n hn H M hM hH hmeas
    have hle : wAvg ω h - ∫ z, h z ∂(Ptrue : Measure Z) ≤ uniformDeviation Ptrue H ω :=
      le_ciSup (f := fun h : H => wAvg ω (h : Z → ℝ) - ∫ z, (h : Z → ℝ) z ∂(Ptrue : Measure Z))
        (ud_bdd Ptrue H M hM hH ω) ⟨h, hh⟩
    show M * Real.sqrt (t / (2 * n)) ≤ uniformDeviation Ptrue H ω - ∫ ω', uniformDeviation Ptrue H ω' ∂(MinimaxWass.DataDep.sampleLaw n Ptrue)
    have : (1 / (n : ℝ)) * ∑ i : Fin n, h (ω i) = wAvg ω h := rfl
    rw [this] at hlt
    linarith
  · subst hM0
    have : {ω : Fin n → Z | ¬ ∀ h ∈ H, (1 / (n : ℝ)) * ∑ i : Fin n, h (ω i) ≤
        (∫ z, h z ∂(Ptrue : Measure Z)) + 2 * rademacher n Ptrue H +
          0 * Real.sqrt (t / (2 * n))} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro h hh
      have h0 : ∀ z, h z = 0 := fun z => le_antisymm ((hH h hh).2 z).2 ((hH h hh).2 z).1
      simp [h0]
      linarith
    rw [this]; simp

end E4Aux

open WassVarReg.Boundary

namespace E4Aux

theorem nearInd_eq {Z : Type*} [MetricSpace Z] (ρ : ℝ) (A : Set Z) :
    nearIndicator ρ A = Set.indicator {z | Metric.infEDist z A < ENNReal.ofReal ρ} 1 := by
  funext z
  unfold nearIndicator
  by_cases h : Metric.infEDist z A < ENNReal.ofReal ρ <;> simp [h]

theorem nearInd_meas {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ρ : ℝ) (A : Set Z) : MeasurableSet {z : Z | Metric.infEDist z A < ENNReal.ofReal ρ} :=
  measurableSet_lt Metric.continuous_infEDist.measurable measurable_const

theorem near_bound {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P : ProbabilityMeasure Z) (A : Set Z) (hA : IsClosed A) (hA0 : (P : Measure Z) A = 0)
    (b : ℝ≥0∞) (ρ : ℝ) (hρ : 0 < ρ)
    (hb : (P : Measure Z) {z | 0 < Metric.infEDist z A ∧ Metric.infEDist z A < ENNReal.ofReal ρ}
      / ENNReal.ofReal ρ ≤ b) :
    ∫ z, nearIndicator ρ A z ∂(P : Measure Z) ≤ b.toReal * ρ ∨ b = ⊤ := by
  by_cases hbt : b = ⊤
  · exact Or.inr hbt
  left
  rw [nearInd_eq, integral_indicator_one (nearInd_meas ρ A)]
  have hρ' : ENNReal.ofReal ρ ≠ 0 := by simpa using hρ
  have h1 : (P : Measure Z) {z | 0 < Metric.infEDist z A ∧ Metric.infEDist z A < ENNReal.ofReal ρ}
      ≤ b * ENNReal.ofReal ρ := (ENNReal.div_le_iff hρ' ENNReal.ofReal_ne_top).mp hb
  have hsub : {z : Z | Metric.infEDist z A < ENNReal.ofReal ρ} ⊆
      A ∪ {z | 0 < Metric.infEDist z A ∧ Metric.infEDist z A < ENNReal.ofReal ρ} := by
    intro z hz
    by_cases h0 : Metric.infEDist z A = 0
    · left
      exact (Metric.mem_iff_infEDist_zero_of_closed hA).mpr h0
    · right; exact ⟨pos_iff_ne_zero.mpr h0, hz⟩
  have h2 : (P : Measure Z) {z | Metric.infEDist z A < ENNReal.ofReal ρ} ≤ b * ENNReal.ofReal ρ :=
    calc _ ≤ (P : Measure Z) (A ∪ _) := measure_mono hsub
      _ ≤ (P : Measure Z) A + _ := measure_union_le _ _
      _ ≤ _ := by rw [hA0, zero_add]; exact h1
  have hfin : b * ENNReal.ofReal ρ ≠ ⊤ := ENNReal.mul_ne_top hbt ENNReal.ofReal_ne_top
  rw [Measure.real]
  calc ((P : Measure Z) {z | Metric.infEDist z A < ENNReal.ofReal ρ}).toReal
      ≤ (b * ENNReal.ofReal ρ).toReal := ENNReal.toReal_mono hfin h2
    _ = b.toReal * ρ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ.le]

end E4Aux

theorem ec11_main {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (Ptrue : ProbabilityMeasure Z) (F : Set (Z → ℝ)) (D : (Z → ℝ) → Set Z)
    (hD : ∀ f ∈ F, IsClosed (D f) ∧ (Ptrue : Measure Z) (D f) = 0)
    (hguard : ∀ (n : ℕ) (ρ : ℝ), RademacherMeasurable n Ptrue (indicatorClass ρ F D))
    (hA3 : Assumption3 Ptrue F D) :
    ∃ ρbar > 0, ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → ∀ ρ : ℝ, 0 ≤ ρ → ρ < ρbar →
      MinimaxWass.DataDep.sampleLaw n Ptrue
        {ω | ¬ ∀ f ∈ F, (1 / (n : ℝ)) * ∑ i : Fin n, nearIndicator ρ (D f) (ω i) ≤
          C * ρ + 2 * rademacher n Ptrue (indicatorClass ρ F D) + Real.sqrt (t / (2 * n))} ≤
        ENNReal.ofReal (Real.exp (-t)) := by
  unfold Assumption3 at hA3
  obtain ⟨b, hb1, hb2⟩ := exists_between hA3
  have hev := eventually_lt_of_limsup_lt hb1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hu0 : (0 : ℝ) < u := hu
  have hbt : b ≠ ⊤ := hb2.ne_top
  refine ⟨u, hu0, b.toReal + 1, by positivity, ?_⟩
  intro n hn t ht ρ hρ0 hρu
  -- bound on integrals
  have hint : ∀ f ∈ F, (D f).Nonempty → ∫ z, nearIndicator ρ (D f) z ∂(Ptrue : Measure Z) ≤
      (b.toReal + 1) * ρ := by
    intro f hf hne
    rcases hρ0.lt_or_eq with hρp | hρz
    · have hmem := hsub ⟨hρp, hρu⟩
      simp only [Set.mem_setOf_eq] at hmem
      have hle : (⨆ f ∈ F, ⨆ (_ : (D f).Nonempty),
          (Ptrue : Measure Z) {z | 0 < Metric.infEDist z (D f) ∧
            Metric.infEDist z (D f) < ENNReal.ofReal ρ} / ENNReal.ofReal ρ) < b := hmem
      have h1 : (Ptrue : Measure Z) {z | 0 < Metric.infEDist z (D f) ∧
            Metric.infEDist z (D f) < ENNReal.ofReal ρ} / ENNReal.ofReal ρ ≤ b := by
        refine le_trans ?_ hle.le
        exact le_iSup₂_of_le f hf (le_iSup_of_le hne le_rfl)
      rcases E4Aux.near_bound Ptrue (D f) (hD f hf).1 (hD f hf).2 b ρ hρp h1 with h | h
      · have : b.toReal * ρ ≤ (b.toReal + 1) * ρ := by nlinarith
        exact h.trans this
      · exact absurd h hbt
    · subst hρz
      simp [nearIndicator]
  -- the indicator class
  set H := indicatorClass ρ F D with hHdef
  have hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ 1 := by
    rintro h ⟨f, hf, hne, rfl⟩
    refine ⟨?_, fun z => ?_⟩
    · rw [E4Aux.nearInd_eq]
      exact measurable_one.indicator (E4Aux.nearInd_meas ρ (D f))
    · unfold nearIndicator
      split_ifs <;> simp
  have hR := E4Aux.rademacher_nonneg Ptrue n H 1 zero_le_one hH
  refine le_trans (measure_mono ?_) (E4Aux.ec5_core Ptrue n hn H 1 zero_le_one hH (hguard n ρ) t ht)
  intro ω hω
  simp only [Set.mem_setOf_eq, not_forall, not_le] at hω ⊢
  obtain ⟨f, hf, hlt⟩ := hω
  rcases (D f).eq_empty_or_nonempty with hemp | hne
  · exfalso
    have h0 : ∀ z, nearIndicator ρ (D f) z = 0 := by
      intro z; unfold nearIndicator; rw [hemp]; simp
    simp only [h0, Finset.sum_const_zero, mul_zero] at hlt
    have : 0 ≤ Real.sqrt (t / (2 * n)) := Real.sqrt_nonneg _
    have : 0 ≤ ρ := hρ0
    nlinarith [b.toReal_nonneg]
  · refine ⟨nearIndicator ρ (D f), ⟨f, hf, hne, rfl⟩, ?_⟩
    have := hint f hf hne
    linarith

theorem gap_le {Z : Type*} [MetricSpace Z] (ρ : ℝ) (hρ : 0 ≤ ρ) (A : Set Z) (z : Z) :
    WassVarReg.PInf.boundaryGap ρ A z ≤ ρ * nearIndicator ρ A z := by
  unfold WassVarReg.PInf.boundaryGap nearIndicator
  by_cases h : Metric.infEDist z A < ENNReal.ofReal ρ
  · simp only [h, if_true, mul_one]
    calc (ENNReal.ofReal ρ - Metric.infEDist z A).toReal ≤ (ENNReal.ofReal ρ).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top tsub_le_self
      _ = ρ := ENNReal.toReal_ofReal hρ
  · simp only [h, if_false, mul_zero]
    rw [tsub_eq_zero_of_le (not_lt.mp h)]; simp

theorem solution {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (Ptrue : ProbabilityMeasure Z) (F : Set (Z → ℝ)) (D : (Z → ℝ) → Set Z)
    (hD : ∀ f ∈ F, IsClosed (D f) ∧ (Ptrue : Measure Z) (D f) = 0)
    (hguard : ∀ (n : ℕ) (ρ : ℝ), RademacherMeasurable n Ptrue (indicatorClass ρ F D))
    (hA3 : Assumption3 Ptrue F D) :
    ∃ ρbar > 0, ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → ∀ ρ : ℝ, 0 ≤ ρ → ρ < ρbar →
      MinimaxWass.DataDep.sampleLaw n Ptrue
        {ω | ¬ ∀ f ∈ F, (1 / (n : ℝ)) * ∑ i : Fin n, WassVarReg.PInf.boundaryGap ρ (D f) (ω i) ≤
          C * ρ ^ 2 + 2 * ρ * rademacher n Ptrue (indicatorClass ρ F D) +
            ρ * Real.sqrt (t / (2 * n))} ≤
        ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨ρbar, hρbar, C, hC, hmain⟩ := ec11_main Ptrue F D hD hguard hA3
  refine ⟨ρbar, hρbar, C, hC, fun n hn t ht ρ hρ0 hρ => ?_⟩
  refine le_trans (measure_mono ?_) (hmain n hn t ht ρ hρ0 hρ)
  intro ω hω
  simp only [Set.mem_setOf_eq, not_forall, not_le] at hω ⊢
  obtain ⟨f, hf, hlt⟩ := hω
  refine ⟨f, hf, ?_⟩
  by_contra hcon
  push_neg at hcon
  have hn' : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have h1 : (1 / (n : ℝ)) * ∑ i : Fin n, WassVarReg.PInf.boundaryGap ρ (D f) (ω i) ≤
      ρ * ((1 / (n : ℝ)) * ∑ i : Fin n, nearIndicator ρ (D f) (ω i)) := by
    have hs : ∑ i : Fin n, WassVarReg.PInf.boundaryGap ρ (D f) (ω i) ≤
        ∑ i : Fin n, ρ * nearIndicator ρ (D f) (ω i) :=
      Finset.sum_le_sum fun i _ => gap_le ρ hρ0 (D f) (ω i)
    rw [← Finset.mul_sum] at hs
    calc _ ≤ (1 / (n : ℝ)) * (ρ * ∑ i : Fin n, nearIndicator ρ (D f) (ω i)) :=
          mul_le_mul_of_nonneg_left hs hn'
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_left hcon hρ0
  nlinarith
