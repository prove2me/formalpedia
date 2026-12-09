-- Prove2me | solution 1 for DPVerify.Supplement.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T03:05:12.49112+00:00
-- url     : https://prove2.me/submissions/b6a80cf4-9e34-4e29-b483-666504007bdc

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_2b.hex_62.Def_DPVerify_Supplement_MultiAMProtocol

open MeasureTheory DPVerify.Supplement
open scoped ENNReal BigOperators

private def block {X : Type} {k s : ℕ} (f : Fin (k * s) → X) (i : Fin k) (j : Fin s) : X :=
  f (finProdFinEquiv (i,j))

private lemma restrict_preserves {I J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (D : ProbabilityMeasure X) (f : I → J) (hf : Function.Injective f) :
    MeasurePreserving (fun z : J → X => fun i : I => z (f i))
      (Measure.pi fun _ : J => (D : Measure X)) (Measure.pi fun _ : I => (D : Measure X)) := by
  classical
  let p : J → Prop := fun j => j ∈ Set.range f
  letI : Fintype (Subtype p) := Subtype.fintype p
  letI : Fintype {j // ¬ p j} := Subtype.fintype (fun j => ¬ p j)
  let e : I ≃ Subtype p := Equiv.ofInjective f hf
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => X) p
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : Subtype p => X) e
  have h₁ : MeasurePreserving e₁ (Measure.pi fun _ : J => (D : Measure X))
      ((Measure.pi fun _ : Subtype p => (D : Measure X)).prod
        (Measure.pi fun _ : {j // ¬ p j} => (D : Measure X))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : J => (D : Measure X)) p
  have h₂ : MeasurePreserving e₂ (Measure.pi fun _ : I => (D : Measure X))
      (Measure.pi fun _ : Subtype p => (D : Measure X)) := measurePreserving_piCongrLeft (fun _ : Subtype p => (D : Measure X)) e
  have h₃ : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : Subtype p => (D : Measure X)).prod
        (Measure.pi fun _ : {j // ¬ p j} => (D : Measure X)))
      (Measure.pi fun _ : Subtype p => (D : Measure X)) := measurePreserving_fst
  have equal : (fun z : J → X => fun i : I => z (f i)) =
      e₂.symm ∘ Prod.fst ∘ e₁ := by
    funext z i
    rfl
  rw [equal]
  exact (h₂.symm e₂).comp (h₃.comp h₁)

private lemma block_preserves {X : Type} [MeasurableSpace X] {k s : ℕ}
    (i : Fin k) (D : ProbabilityMeasure X) :
    MeasurePreserving (fun S : Fin (k * s) → X => block S i)
      (Measure.pi fun _ : Fin (k * s) => (D : Measure X))
      (Measure.pi fun _ : Fin s => (D : Measure X)) :=
  restrict_preserves D _ (fun j j' h => congrArg Prod.snd (finProdFinEquiv.injective h))

private lemma block_same_except {X : Type} {k s : ℕ} {S S' : Fin (k * s) → X}
    (h : PrivLearn.Generic.Neighbors S S') :
    ∃ i : Fin k, ∀ b : Fin k, b ≠ i → block S b = block S' b := by
  obtain ⟨j, _, hj⟩ := h
  let p := finProdFinEquiv.symm j
  refine ⟨p.1, fun b hb => ?_⟩
  funext v
  apply hj
  intro he
  have eqpair : (b,v) = p := finProdFinEquiv.injective (he.trans (finProdFinEquiv.apply_symm_apply j).symm)
  exact hb (congrArg Prod.fst eqpair)

private noncomputable def smooth {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  1/4 + (1/2) * ((∑ i, a i) / (k : ℝ))

private lemma smooth_bounds {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    1/4 ≤ smooth a ∧ smooth a ≤ 3/4 := by
  have h0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => (ha i).1
  have h1 : (∑ i, a i) ≤ (k : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => (ha i).2
      _ = _ := by simp
  have hnon : 0 ≤ (∑ i, a i) / (k : ℝ) := div_nonneg h0 (by positivity)
  have hle : (∑ i, a i) / (k : ℝ) ≤ 1 := by
    by_cases hk : k = 0
    · simp [hk]
    · have hp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      exact (div_le_iff₀ hp).mpr (by simpa using h1)
  unfold smooth
  constructor <;> linarith

private lemma smooth_delta {k : ℕ} (a b : Fin k → ℝ) (hk : 0 < k)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (i : Fin k) (h : ∀ j, j ≠ i → a j = b j) :
    |smooth a - smooth b| ≤ 1 / (2 * (k : ℝ)) := by
  classical
  have hc : (0 : ℝ) < k := by exact_mod_cast hk
  have sum_eq : (∑ j, a j) - ∑ j, b j = a i - b i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp only [h j hj, sub_self]
    · simp
  have hd : smooth a - smooth b = (a i - b i) / (2 * (k : ℝ)) := by
    unfold smooth
    rw [← sum_eq]
    ring
  have hab : |a i - b i| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(ha i).1,(hb i).2], by linarith [(ha i).2,(hb i).1]⟩
  rw [hd, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ))]
  exact div_le_div_of_nonneg_right hab (by positivity)

private lemma smooth_dp_numbers {a b : ℝ} (ε : ℝ) (hε : 0 < ε)
    (hba : 1/4 ≤ b) (hbb : b ≤ 3/4) (h : |a - b| ≤ ε/4) :
    a ≤ Real.exp ε * b ∧ 1-a ≤ Real.exp ε * (1-b) := by
  have hb : 0 ≤ b := by linarith
  have hb' : 0 ≤ 1-b := by linarith
  have he : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have hr := mul_le_mul_of_nonneg_right he hb
  have hr' := mul_le_mul_of_nonneg_right he hb'
  have hg := mul_le_mul_of_nonneg_left hba hε.le
  have hg' := mul_le_mul_of_nonneg_left (show 1/4 ≤ 1-b by linarith) hε.le
  rcases abs_le.mp h with ⟨hl,hu⟩
  constructor <;> nlinarith only [hl,hu,hr,hr',hg,hg']

#print axioms block_preserves
#print axioms block_same_except
#print axioms smooth_bounds
#print axioms smooth_delta
#print axioms smooth_dp_numbers

private noncomputable def smoothProtocol {X : Type} [MeasurableSpace X] {s : ℕ}
    (T : MultiAMProtocol X s) (k : ℕ) : MultiAMProtocol X (k * s) where
  k := T.k
  nbits := T.nbits
  B := T.B
  fintypeB := T.fintypeB
  decEqB := T.decEqB
  acc := fun S ρ b => smooth (fun i => T.acc (block S i) ρ b)
  acc_nonneg := by
    intro S ρ b
    have h := (smooth_bounds (fun i : Fin k => T.acc (block S i) ρ b) (fun i => ⟨T.acc_nonneg _ _ _, T.acc_le_one _ _ _⟩)).1
    linarith
  acc_le_one := by
    intro S ρ b
    have h := (smooth_bounds (fun i : Fin k => T.acc (block S i) ρ b) (fun i => ⟨T.acc_nonneg _ _ _, T.acc_le_one _ _ _⟩)).2
    linarith
  measurable_acc := by
    intro ρ b
    unfold smooth
    apply measurable_const.add
    apply measurable_const.mul
    apply Measurable.div_const
    refine Finset.measurable_sum _ fun i _ => (T.measurable_acc ρ b).comp ?_
    exact measurable_pi_iff.mpr (fun j => measurable_pi_apply (finProdFinEquiv (i,j)))

private lemma smoothProtocol_privacy {X : Type} [MeasurableSpace X] {s k : ℕ}
    (T : MultiAMProtocol X s) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (hsize : 2 / ε ≤ (k : ℝ)) : (smoothProtocol T k).IsDP ε 0 := by
  classical
  intro g S S' hn E
  obtain ⟨i, hi⟩ := block_same_except hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : 1 / (2 * (k : ℝ)) ≤ ε / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    have h := (div_le_iff₀ hε).mp hsize
    nlinarith only [h]
  rw [add_zero, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have f (S₀ : Fin (k * s) → X) : 1/4 ≤ (smoothProtocol T k).acc S₀ t.1 t.2.1 ∧
       (smoothProtocol T k).acc S₀ t.1 t.2.1 ≤ 3/4 :=
    smooth_bounds _ (fun j => ⟨T.acc_nonneg _ _ _, T.acc_le_one _ _ _⟩)
  have delta : |(smoothProtocol T k).acc S t.1 t.2.1 -
      (smoothProtocol T k).acc S' t.1 t.2.1| ≤ ε/4 :=
    (smooth_delta _ _ hk (fun j => ⟨T.acc_nonneg _ _ _, T.acc_le_one _ _ _⟩)
      (fun j => ⟨T.acc_nonneg _ _ _, T.acc_le_one _ _ _⟩)
      i (fun j hj => congrArg (fun z => T.acc z t.1 t.2.1) (hi j hj))).trans hb
  have hm := smooth_dp_numbers ε hε (f S').1 (f S').2 delta
  simp only [MultiAMProtocol.transcript]
  rw [mul_left_comm (Real.exp ε)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split
  · cases h : t.2.2 <;> simp only [h, Bool.false_eq_true, if_false, if_true]
    · exact hm.2
    · exact hm.1
  · simp

private lemma int_01 {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {f : Z → ℝ} (m : Measurable f) (h₀ : ∀ z, 0 ≤ f z) (h₁ : ∀ z, f z ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (h₀ z)] using h₁ z)

private lemma acceptance_mixture {X : Type} [MeasurableSpace X] {s k : ℕ}
    (T : MultiAMProtocol X s) (hk : 0 < k)
    (ρ : ∀ i, Fin (T.nbits i) → Bool) (b : ∀ i, T.B i) (D : ProbabilityMeasure X) :
    (∫ S, (smoothProtocol T k).acc S ρ b ∂(Measure.pi fun _ : Fin (k * s) => (D : Measure X))) =
    1/4 + 1/2 * (∫ S, T.acc S ρ b ∂(Measure.pi fun _ : Fin s => (D : Measure X))) := by
  let μ : Measure (Fin (k * s) → X) := Measure.pi fun _ => (D : Measure X)
  let ν : Measure (Fin s → X) := Measure.pi fun _ => (D : Measure X)
  let a (j : Fin k) (S : Fin (k * s) → X) := T.acc (block S j) ρ b
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hi (j : Fin k) : Integrable (a j) μ :=
    int_01 μ ((T.measurable_acc ρ b).comp (block_preserves j D).measurable)
      (fun _ => T.acc_nonneg _ _ _) (fun _ => T.acc_le_one _ _ _)
  have hh (j : Fin k) : (∫ S, a j S ∂μ) = ∫ S, T.acc S ρ b ∂ν := by
    have mp := block_preserves (s := s) j D
    change MeasurePreserving _ μ ν at mp
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable
      (T.measurable_acc ρ b).aestronglyMeasurable]
  change (∫ S, (1/4 : ℝ) + 1/2 * ((∑ j, a j S) / (k : ℝ)) ∂μ) = _
  have hsum : Integrable (fun S => ∑ j, a j S) μ := integrable_finsetSum _ (fun j _ => hi j)
  have hd : Integrable (fun S => (1/2 : ℝ) * ((∑ j, a j S) / (k : ℝ))) μ :=
    (hsum.div_const _).const_mul _
  rw [integral_add (integrable_const _) hd, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_div, integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [hh]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  change 1/4 + 1/2 * ((k : ℝ) * (∫ S, T.acc S ρ b ∂ν) / (k : ℝ)) =
    1/4 + 1/2 * (∫ S, T.acc S ρ b ∂ν)
  field_simp

private lemma coins_count {X : Type} [MeasurableSpace X] {s : ℕ} (T : MultiAMProtocol X s) :
    (Fintype.card (∀ i, Fin (T.nbits i) → Bool) : ℝ) = (2 : ℝ) ^ ∑ i, T.nbits i := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, Nat.cast_pow, Nat.cast_ofNat]

private lemma accept_affine {X : Type} [MeasurableSpace X] {s k : ℕ}
    (T : MultiAMProtocol X s) (hk : 0 < k)
    (g : (∀ i, Fin (T.nbits i) → Bool) → ∀ i, T.B i) (D : ProbabilityMeasure X) :
    (smoothProtocol T k).accept g D = 1/4 + 1/2 * T.accept g D := by
  classical
  let μ : Measure (Fin (k * s) → X) := Measure.pi fun _ => (D : Measure X)
  let ν : Measure (Fin s → X) := Measure.pi fun _ => (D : Measure X)
  let c : ℝ := ((2 : ℝ) ^ ∑ i, T.nbits i)⁻¹
  change (∫ S, c * ∑ ρ : (∀ i, Fin (T.nbits i) → Bool), (smoothProtocol T k).acc S ρ (g ρ) ∂μ) =
      1/4 + 1/2 * (∫ S, c * ∑ ρ : (∀ i, Fin (T.nbits i) → Bool), T.acc S ρ (g ρ) ∂ν)
  have leftI (ρ : ∀ i, Fin (T.nbits i) → Bool) :
      Integrable (fun S => (smoothProtocol T k).acc S ρ (g ρ)) μ :=
    int_01 μ ((smoothProtocol T k).measurable_acc ρ _) (fun _ => (smoothProtocol T k).acc_nonneg _ _ _)
      (fun _ => (smoothProtocol T k).acc_le_one _ _ _)
  have rightI (ρ : ∀ i, Fin (T.nbits i) → Bool) : Integrable (fun S => T.acc S ρ (g ρ)) ν :=
    int_01 ν (T.measurable_acc ρ _) (fun _ => T.acc_nonneg _ _ _) (fun _ => T.acc_le_one _ _ _)
  have mix (ρ : ∀ i, Fin (T.nbits i) → Bool) :
      (∫ S, (smoothProtocol T k).acc S ρ (g ρ) ∂μ) =
        1/4 + 1/2 * (∫ S, T.acc S ρ (g ρ) ∂ν) := acceptance_mixture T hk ρ (g ρ) D
  rw [integral_const_mul, integral_finsetSum _ (fun ρ _ => leftI ρ)]
  rw [integral_const_mul, integral_finsetSum _ (fun ρ _ => rightI ρ)]
  simp_rw [mix]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, coins_count]
  unfold c
  have h : ((2 : ℝ) ^ ∑ i, T.nbits i) ≠ 0 := by positivity
  field_simp
  <;> ring

private lemma reduction_at {X : Type} [MeasurableSpace X] {s : ℕ} (T : MultiAMProtocol X s)
    (Yes No : Set (ProbabilityMeasure X))
    (hcompl : ∀ D ∈ Yes, ∃ g, T.IsAdaptive g ∧ (5 / 6 : ℝ) ≤ T.accept g D)
    (hsound : ∀ D ∈ No, ∀ g, T.IsAdaptive g → T.accept g D ≤ 1 / 6)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hsize : 2 / ε ≤ (k : ℝ)) :
    ∃ T' : MultiAMProtocol X (k * s), T'.comm = T.comm ∧ T'.IsDP ε 0 ∧
      (∀ D ∈ Yes, ∃ g, T'.IsAdaptive g ∧ (2 / 3 : ℝ) ≤ T'.accept g D) ∧
      (∀ D ∈ No, ∀ g, T'.IsAdaptive g → T'.accept g D ≤ 1 / 3) := by
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (show 0 < 2 / ε by positivity) hsize)
  refine ⟨smoothProtocol T k, rfl, smoothProtocol_privacy T hk ε hε hsize, ?_, ?_⟩
  · intro D hD
    obtain ⟨g, hag, hg⟩ := hcompl D hD
    refine ⟨g, hag, ?_⟩
    rw [accept_affine T hk g D]
    linarith
  · intro D hD g hg
    have h := hsound D hD g hg
    rw [accept_affine T hk g D]
    linarith

#print axioms reduction_at
theorem solution {X : Type} [MeasurableSpace X] {s : ℕ} (T : MultiAMProtocol X s)
    (Yes No : Set (ProbabilityMeasure X))
    (hcompl : ∀ D ∈ Yes, ∃ g, T.IsAdaptive g ∧ (5 / 6 : ℝ) ≤ T.accept g D)
    (hsound : ∀ D ∈ No, ∀ g, T.IsAdaptive g → T.accept g D ≤ 1 / 6)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T' : MultiAMProtocol X (⌈6 / ε⌉₊ * s),
      T'.comm = T.comm ∧ T'.IsDP ε 0 ∧
      (∀ D ∈ Yes, ∃ g, T'.IsAdaptive g ∧ (2 / 3 : ℝ) ≤ T'.accept g D) ∧
      (∀ D ∈ No, ∀ g, T'.IsAdaptive g → T'.accept g D ≤ 1 / 3) := by
  apply reduction_at T Yes No hcompl hsound ε hε
  exact (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 6) hε.le).trans (Nat.le_ceil _)

#print axioms solution
