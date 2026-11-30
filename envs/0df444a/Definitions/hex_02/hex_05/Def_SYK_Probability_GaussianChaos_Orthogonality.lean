-- Prove2me | Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
-- name    : SYK_Probability_GaussianChaos_Orthogonality
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:08:16.432782+00:00
-- url     : https://prove2.me/theorems/0205b41a-3a99-5879-aeed-788ec11377fc
-- title:
--   Orthogonality
-- statement:
--   Definitions and structural lemmas for Orthogonality, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_d5.hex_e7.Thm_SYK_GaussianChaos_continuous_hermiteMulti
public import Theorems.hex_ce.hex_cb.Thm_SYK_GaussianChaos_coordDeriv_aeval
public import Theorems.hex_d7.hex_29.Thm_SYK_GaussianChaos_hermiteMulti_pair_ibp
public import Theorems.hex_9b.hex_cb.Thm_SYK_GaussianChaos_integrable_hermiteMulti_mul

set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace SYK.GaussianChaos
theorem iterate_derivative_hermite_self (n : ℕ) :
    Polynomial.derivative^[n] (Polynomial.hermite n) =
      Polynomial.C (n.factorial : ℤ) := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hk : k = 0
  · subst k
    simp [Polynomial.coeff_hermite_self, Nat.descFactorial_self]
  · have hlt : n < k + n := by omega
    simp [Polynomial.coeff_hermite_of_lt hlt, hk]
theorem partialList_replicate_aeval {ι : Type*} [DecidableEq ι]
    (i : ι) (n : ℕ) (p : Polynomial ℤ) (g : ι → ℝ) :
    partialList (List.replicate n i)
        (fun h => Polynomial.aeval (h i) p) g =
      Polynomial.aeval (g i) (Polynomial.derivative^[n] p) := by
  induction n generalizing p with
  | zero => simp [partialList]
  | succ n ih =>
      have hfun : coordDeriv i (fun h : ι → ℝ => Polynomial.aeval (h i) p) =
          fun h => Polynomial.aeval (h i) (Polynomial.derivative p) := by
        funext h
        exact coordDeriv_aeval i p h
      simp only [List.replicate_succ, partialList, hfun,
        Function.iterate_succ_apply]
      exact ih (Polynomial.derivative p)
theorem multiIndexList_unit (n : ℕ) :
    multiIndexList (fun _ : Unit => n) = List.replicate n () := by
  simp [multiIndexList]
theorem hermiteMulti_unit (n : ℕ) (g : Unit → ℝ) :
    hermiteMulti (fun _ : Unit => n) g =
      Polynomial.aeval (g ()) (Polynomial.hermite n) := by
  simp [hermiteMulti]
theorem hermite_pair_ibp_unit (n m : ℕ) :
    (∫ g : Unit → ℝ,
      Polynomial.aeval (g ()) (Polynomial.hermite n) *
        Polynomial.aeval (g ()) (Polynomial.hermite m)
        ∂(Measure.pi fun _ : Unit => ProbabilityTheory.gaussianReal 0 1)) =
      ∫ g : Unit → ℝ,
        Polynomial.aeval (g ()) (Polynomial.derivative^[n] (Polynomial.hermite m))
        ∂(Measure.pi fun _ : Unit => ProbabilityTheory.gaussianReal 0 1) := by
  have h := hermiteMulti_pair_ibp (ι := Unit)
    (fun _ => n) (fun _ => m)
  have hfun : hermiteMulti (fun _ : Unit => m) =
      fun g => Polynomial.aeval (g ()) (Polynomial.hermite m) := by
    funext g
    exact hermiteMulti_unit m g
  rw [hfun] at h
  simpa only [hermiteMulti_unit, partialMulti, multiIndexList_unit,
    partialList_replicate_aeval] using h
theorem hermite_pair_integral_unit (n m : ℕ) :
    (∫ g : Unit → ℝ,
      Polynomial.aeval (g ()) (Polynomial.hermite n) *
        Polynomial.aeval (g ()) (Polynomial.hermite m)
        ∂(Measure.pi fun _ : Unit => ProbabilityTheory.gaussianReal 0 1)) =
      if n = m then (n.factorial : ℝ) else 0 := by
  by_cases hnm : n = m
  · subst m
    rw [if_pos rfl]
    have h := hermite_pair_ibp_unit n n
    rw [iterate_derivative_hermite_self] at h
    simpa using h
  · rw [if_neg hnm]
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have h := hermite_pair_ibp_unit m n
      have hz : Polynomial.derivative^[m] (Polynomial.hermite n) = 0 :=
        Polynomial.iterate_derivative_eq_zero (by simpa using hlt)
      rw [hz] at h
      have hzero : (∫ g : Unit → ℝ,
          Polynomial.aeval (g ()) (Polynomial.hermite m) *
            Polynomial.aeval (g ()) (Polynomial.hermite n)
          ∂(Measure.pi fun _ : Unit => ProbabilityTheory.gaussianReal 0 1)) = 0 := by
        simpa using h
      simpa only [mul_comm] using hzero
    · have h := hermite_pair_ibp_unit n m
      have hz : Polynomial.derivative^[n] (Polynomial.hermite m) = 0 :=
        Polynomial.iterate_derivative_eq_zero (by simpa using hgt)
      rw [hz] at h
      simpa using h
theorem hermite_pair_integral_real (n m : ℕ) :
    (∫ x : ℝ,
      Polynomial.aeval x (Polynomial.hermite n) *
        Polynomial.aeval x (Polynomial.hermite m)
        ∂ProbabilityTheory.gaussianReal 0 1) =
      if n = m then (n.factorial : ℝ) else 0 := by
  have h := hermite_pair_integral_unit n m
  have hmap := MeasureTheory.integral_comp_eval
    (μ := fun _ : Unit => ProbabilityTheory.gaussianReal 0 1) (i := ())
    (f := fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n) *
      Polynomial.aeval x (Polynomial.hermite m)) (by fun_prop)
  rw [hmap] at h
  exact h
theorem hermiteMulti_orthogonality {ι : Type*} [Fintype ι]
    (α β : ι → ℕ) :
    (∫ g, hermiteMulti α g * hermiteMulti β g
      ∂gaussianCouplings ι) =
      if α = β then ∏ i : ι, ((α i).factorial : ℝ) else 0 := by
  classical
  calc
    (∫ g, hermiteMulti α g * hermiteMulti β g
      ∂gaussianCouplings ι) =
        ∫ g, ∏ i : ι,
          (Polynomial.aeval (g i) (Polynomial.hermite (α i)) *
            Polynomial.aeval (g i) (Polynomial.hermite (β i)))
          ∂(Measure.pi fun _ : ι => ProbabilityTheory.gaussianReal 0 1) := by
          simp only [hermiteMulti, gaussianCouplings,
            Finset.prod_mul_distrib]
    _ = ∏ i : ι, ∫ x : ℝ,
          Polynomial.aeval x (Polynomial.hermite (α i)) *
            Polynomial.aeval x (Polynomial.hermite (β i))
          ∂ProbabilityTheory.gaussianReal 0 1 := by
          exact MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
            (fun i x => Polynomial.aeval x (Polynomial.hermite (α i)) *
              Polynomial.aeval x (Polynomial.hermite (β i)))
    _ = ∏ i : ι, if α i = β i then ((α i).factorial : ℝ) else 0 := by
          simp_rw [hermite_pair_integral_real]
    _ = if α = β then ∏ i : ι, ((α i).factorial : ℝ) else 0 := by
          by_cases h : α = β
          · subst β
            simp
          · have hi : ∃ i, α i ≠ β i := by
              by_contra hh
              push Not at hh
              exact h (funext hh)
            obtain ⟨i, hi⟩ := hi
            rw [if_neg h]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
theorem hermiteMulti_memLp_two {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    MemLp (hermiteMulti α) 2 (gaussianCouplings ι) := by
  apply (memLp_two_iff_integrable_sq (continuous_hermiteMulti α).aestronglyMeasurable).2
  simpa only [pow_two] using integrable_hermiteMulti_mul α α
@[expose] noncomputable def hermiteLp {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    Lp ℝ 2 (gaussianCouplings ι) :=
  (hermiteMulti_memLp_two α).toLp (hermiteMulti α)
theorem inner_hermiteLp {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    ⟪hermiteLp α, hermiteLp β⟫_ℝ =
      if α = β then ∏ i : ι, ((α i).factorial : ℝ) else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have ha := (hermiteMulti_memLp_two α).coeFn_toLp
  have hb := (hermiteMulti_memLp_two β).coeFn_toLp
  have h : (∫ a : ι → ℝ, ⟪(hermiteLp α) a, (hermiteLp β) a⟫_ℝ
      ∂gaussianCouplings ι) =
      ∫ a, hermiteMulti α a * hermiteMulti β a
        ∂gaussianCouplings ι := by
    apply integral_congr_ae
    filter_upwards [ha, hb] with a ha' hb'
    change (hermiteLp β) a * (hermiteLp α) a = _
    rw [show (hermiteLp α) a = hermiteMulti α a from ha',
      show (hermiteLp β) a = hermiteMulti β a from hb']
    ring
  rw [h, hermiteMulti_orthogonality]
theorem hermiteFactorial_pos {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    0 < ∏ i : ι, ((α i).factorial : ℝ) := by
  exact Finset.prod_pos fun i hi => Nat.cast_pos.mpr (Nat.factorial_pos _)
@[expose] noncomputable def hermiteFiniteProjection {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    Lp ℝ 2 (gaussianCouplings ι) :=
  ∑ α ∈ s, (⟪hermiteLp α, f⟫_ℝ /
    ∏ i : ι, ((α i).factorial : ℝ)) • hermiteLp α
theorem finite_multiIndices_degree_le {ι : Type*} [Fintype ι] (r : ℕ) :
    {α : ι → ℕ | ∑ i, α i ≤ r}.Finite := by
  classical
  let e : {α : ι → ℕ | ∑ i, α i ≤ r} → (ι → Fin (r + 1)) :=
    fun α i => ⟨α.1 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (α.1 j))
        (Finset.mem_univ i)).trans α.2)⟩
  have he : Function.Injective e := by
    intro α β h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  haveI : Finite {α : ι → ℕ | ∑ i, α i ≤ r} := Finite.of_injective e he
  exact Set.finite_coe_iff.mpr this
noncomputable def multiIndicesOfDegree {ι : Type*} [Fintype ι] (r : ℕ) :
    Finset (ι → ℕ) :=
  ((finite_multiIndices_degree_le (ι := ι) r).subset
    (show {α : ι → ℕ | ∑ i, α i = r} ⊆
      {α : ι → ℕ | ∑ i, α i ≤ r} from fun _ h => h.le)).toFinset
@[expose] noncomputable def hermiteDegreeProjection {ι : Type*} [Fintype ι]
    (r : ℕ) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    Lp ℝ 2 (gaussianCouplings ι) :=
  hermiteFiniteProjection (multiIndicesOfDegree r) f
noncomputable def hermiteFiniteSpan {ι : Type*} [Fintype ι] (s : Finset (ι → ℕ)) :
    Submodule ℝ (Lp ℝ 2 (gaussianCouplings ι)) :=
  Submodule.span ℝ (hermiteLp '' (s : Set (ι → ℕ)))
noncomputable instance hermiteFiniteSpan_finiteDimensional {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) : FiniteDimensional ℝ (hermiteFiniteSpan s) := by
  unfold hermiteFiniteSpan
  exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
@[expose] noncomputable def hermiteOrthonormal {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    Lp ℝ 2 (gaussianCouplings ι) :=
  ‖hermiteLp α‖⁻¹ • hermiteLp α
theorem hermiteLp_norm_pos {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    0 < ‖hermiteLp α‖ := by
  have h : 0 < ⟪hermiteLp α, hermiteLp α⟫_ℝ := by
    rw [inner_hermiteLp]
    simpa using hermiteFactorial_pos α
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (hermiteLp α)]
theorem hermiteOrthonormal_orthonormal {ι : Type*} [Fintype ι] :
    Orthonormal ℝ (hermiteOrthonormal (ι := ι)) := by
  classical
  constructor
  · intro α
    have hpos := hermiteLp_norm_pos α
    simp [hermiteOrthonormal, norm_smul, hpos.ne']
  · intro α β hne
    simp [hermiteOrthonormal, inner_smul_left, inner_smul_right,
      inner_hermiteLp, hne]
noncomputable def hermiteHilbertBasis {ι : Type*} [Fintype ι]
    (hdense : (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤) :
    HilbertBasis (ι → ℕ) ℝ (Lp ℝ 2 (gaussianCouplings ι)) :=
  HilbertBasis.mk hermiteOrthonormal_orthonormal (by rw [hdense])
def multiIndexDegreeEquiv {ι : Type*} [Fintype ι] :
    (ι → ℕ) ≃ (Σ r : ℕ, {α : ι → ℕ // ∑ i, α i = r}) where
  toFun α := ⟨∑ i, α i, ⟨α, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨r, α, hα⟩
    dsimp
    cases hα
    rfl
noncomputable instance finiteDegreeSubtype {ι : Type*} [Fintype ι] (r : ℕ) :
    Finite {α : ι → ℕ // ∑ i, α i = r} := by
  exact Set.finite_coe_iff.mp ((finite_multiIndices_degree_le (ι := ι) r).subset
    (fun _ h => h.le))
noncomputable instance fintypeDegreeSubtype {ι : Type*} [Fintype ι] (r : ℕ) :
    Fintype {α : ι → ℕ // ∑ i, α i = r} := Fintype.ofFinite _
end SYK.GaussianChaos


