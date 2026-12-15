-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P28.rank_one_refinement
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:12:24.321821+00:00
-- url     : https://prove2.me/submissions/1a4beb30-c0ec-4da2-9579-95f6deac3650

import Definitions.hex_f2.hex_85.Def_QAlgorithms_Papers_Independent_Claimed50_P28

noncomputable section

open MeasureTheory

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

open QAlgorithms.Papers.Independent.Claimed50.P28

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Information100.P21 (Op)

open QAlgorithms.Papers.Independent.Frontier18.P17 (hs res)


namespace M411

lemma count_prod_eq {J G : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace G] (μ : Measure G) [SFinite μ] :
    (Measure.count : Measure J).prod μ = Measure.sum (fun j => Measure.map (Prod.mk j) μ) := by
  conv_lhs => rw [← Measure.sum_smul_dirac (Measure.count : Measure J)]
  rw [Measure.prod_sum_left]
  congr 1
  funext j
  simp [Measure.count_singleton, Measure.dirac_prod]

variable {J G E : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integrable_cp_iff (μ : Measure G) [SFinite μ] (f : J × G → E) :
    Integrable f ((Measure.count : Measure J).prod μ) ↔
      ∀ j, Integrable (fun g => f (j, g)) μ := by
  rw [count_prod_eq, integrable_sum_measure_iff]
  simp only [(measurableEmbedding_prodMk_left _).integrable_map_iff]
  constructor
  · intro h j; exact h.1 j
  · intro h; exact ⟨h, Summable.of_finite⟩

lemma aesm_cp_iff (μ : Measure G) [SFinite μ] (f : J × G → E) :
    AEStronglyMeasurable f ((Measure.count : Measure J).prod μ) ↔
      ∀ j, AEStronglyMeasurable (fun g => f (j, g)) μ := by
  rw [count_prod_eq, aestronglyMeasurable_sum_measure_iff]
  simp only [(measurableEmbedding_prodMk_left _).aestronglyMeasurable_map_iff]
  rfl

lemma integral_cp [CompleteSpace E] (μ : Measure G) [SFinite μ] (f : J × G → E)
    (hf : Integrable f ((Measure.count : Measure J).prod μ)) :
    ∫ z, f z ∂((Measure.count : Measure J).prod μ) = ∑ j, ∫ g, f (j, g) ∂μ := by
  rw [count_prod_eq] at hf ⊢
  rw [integral_sum_measure hf, tsum_fintype]
  congr 1; funext j
  rw [(measurableEmbedding_prodMk_left _).integral_map]


end M411

namespace M411
attribute [local instance] Classical.propDecidable Classical.decEq

lemma W_unitary {d : ℕ} (g : GroupPair d) :
    Matrix.kronecker (g.1 : Op (Fin d)) (g.2 : Op (Fin d)) ∈ unitary (Op (ChoiBasis d)) :=
  Matrix.kronecker_mem_unitary (Matrix.mem_specialUnitaryGroup_iff.1 g.1.2).1
    (Matrix.mem_specialUnitaryGroup_iff.1 g.2.2).1

lemma conj_norm {d : ℕ} (g : GroupPair d) (A : Op (ChoiBasis d)) :
    ‖conjugateTesterSeed g A‖ = ‖A‖ := by
  have hW := W_unitary g
  unfold conjugateTesterSeed
  simp only
  rw [CStarRing.norm_mul_mem_unitary _ (by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hW),
    CStarRing.norm_mem_unitary_mul _ hW]

lemma conj_trace {d : ℕ} (g : GroupPair d) (A : Op (ChoiBasis d)) :
    (conjugateTesterSeed g A).trace = A.trace := by
  have hW := W_unitary g
  unfold conjugateTesterSeed
  simp only
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hW, Matrix.one_mul]

lemma conj_psd {d : ℕ} (g : GroupPair d) {A : Op (ChoiBasis d)} (hA : A.PosSemidef) :
    (conjugateTesterSeed g A).PosSemidef :=
  hA.mul_mul_conjTranspose_same _

lemma conj_sum {d : ℕ} {S : Type*} (g : GroupPair d) (s : Finset S) (E : S → Op (ChoiBasis d)) :
    conjugateTesterSeed g (∑ x ∈ s, E x) = ∑ x ∈ s, conjugateTesterSeed g (E x) := by
  unfold conjugateTesterSeed
  simp only
  rw [Matrix.mul_sum, Matrix.sum_mul]

lemma conj_cont {d : ℕ} (A : Op (ChoiBasis d)) :
    Continuous (fun g : GroupPair d => conjugateTesterSeed g A) := by
  have hk : Continuous (fun g : GroupPair d =>
      Matrix.kronecker (g.1 : Op (Fin d)) (g.2 : Op (Fin d))) := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
    have h1 : Continuous (fun g : GroupPair d => (g.1 : Op (Fin d))) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun g : GroupPair d => (g.2 : Op (Fin d))) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_apply q.1).comp ((continuous_apply p.1).comp h1)).mul
      ((continuous_apply q.2).comp ((continuous_apply p.2).comp h2))
  unfold conjugateTesterSeed
  exact (hk.matrix_mul continuous_const).matrix_mul hk.matrix_conjTranspose

lemma hs_cont {I : Type*} [Fintype I] (A : Op I) : Continuous (fun B : Op I => hs B A) := by
  unfold hs
  refine Continuous.inner ?_ continuous_const
  unfold res
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))

end M411

namespace M411
attribute [local instance] Classical.propDecidable Classical.decEq

instance suBorel (d : ℕ) : BorelSpace (SU d) := ⟨rfl⟩

theorem refine_main {d : ℕ} (K : TomographyDomain) {J S : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure (GroupPair d)) [IsFiniteMeasure μ]
    (P : J → Op (ChoiBasis d)) (D : J × GroupPair d → Op (ChoiBasis d))
    (parent : S → J) (E : S → Op (ChoiBasis d))
    (hPtr : ∀ i, 0 < (P i).trace.re) (hEpsd : ∀ s, (E s).PosSemidef)
    (hsum : ∀ i, ∑ s ∈ Finset.univ.filter (fun s => parent s = i), E s = P i)
    (hD : TomographyAdmissible ((Measure.count : Measure J).prod μ) (covariant P) D K) :
    TomographyAdmissible ((Measure.count : Measure S).prod μ) (covariant E)
        (fun z => D (parent z.1, z.2)) K ∧
      eta K ((Measure.count : Measure S).prod μ) (covariant E) (fun z => D (parent z.1, z.2)) =
        eta K ((Measure.count : Measure J).prod μ) (covariant P) D := by
  obtain ⟨⟨hPint, -, σ, hσ, hPI⟩, ⟨hDm, hDdual⟩, hηint⟩ := hD
  have hconjI : ∀ A, Integrable (fun g => conjugateTesterSeed g A) μ := fun A =>
    (integrable_const ‖A‖).mono' (conj_cont A).aestronglyMeasurable
      (ae_of_all _ fun g => (conj_norm g A).le)
  have hPtr0 : ∀ i, (P i).trace.re ≠ 0 := fun i => (hPtr i).ne'
  have hPn : ∀ i, ‖P i‖ ≠ 0 := by
    intro i h
    rw [norm_eq_zero] at h
    have := hPtr i
    simp [h] at this
  have htr : ∀ i, ∑ s ∈ Finset.univ.filter (fun s => parent s = i), (E s).trace.re =
      (P i).trace.re := by
    intro i; rw [← hsum i, Matrix.trace_sum, Complex.re_sum]
  have hcs : ∀ i g, ∑ s ∈ Finset.univ.filter (fun s => parent s = i),
      conjugateTesterSeed g (E s) = conjugateTesterSeed g (P i) := by
    intro i g; rw [← conj_sum, hsum]
  have regroup : ∀ {M : Type _} [AddCommMonoid M] (f : S → M),
      ∑ s, f s = ∑ i, ∑ s ∈ Finset.univ.filter (fun s => parent s = i), f s :=
    fun f => (Finset.sum_fiberwise _ _ _).symm
  have hDsec := (aesm_cp_iff μ D).1 hDm
  have hEint : Integrable (covariant E) ((Measure.count : Measure S).prod μ) :=
    (integrable_cp_iff μ _).2 fun s => hconjI (E s)
  have heta : ∀ s g, etaIntegrand K (covariant E) (fun z => D (parent z.1, z.2)) (s, g) =
      ((E s).trace.re / (P (parent s)).trace.re) *
        etaIntegrand K (covariant P) D (parent s, g) := by
    intro s g
    simp only [etaIntegrand, covariant, conj_trace]
    field_simp [hPtr0 (parent s)]
  have hηsec := (integrable_cp_iff μ _).1 hηint
  have hηE : Integrable (etaIntegrand K (covariant E) (fun z => D (parent z.1, z.2)))
      ((Measure.count : Measure S).prod μ) := by
    refine (integrable_cp_iff μ _).2 fun s => ?_
    simp_rw [heta s]
    exact (hηsec (parent s)).const_mul _
  refine ⟨⟨⟨hEint, fun z => conj_psd _ (hEpsd z.1), σ, hσ, ?_⟩, ⟨?_, ?_⟩, hηE⟩, ?_⟩
  · show ∫ z, covariant E z ∂((Measure.count : Measure S).prod μ) = Matrix.kronecker 1 σ
    have hPI' : ∫ z, covariant P z ∂((Measure.count : Measure J).prod μ) = Matrix.kronecker 1 σ :=
      hPI
    rw [integral_cp μ _ hEint, ← hPI', integral_cp μ _ hPint, regroup]
    congr 1; funext i
    simp only [covariant]
    rw [← integral_finset_sum _ (fun s _ => hconjI _)]
    congr 1; funext g
    exact hcs i g
  · exact (aesm_cp_iff μ _).2 fun s => hDsec (parent s)
  · intro A hA
    obtain ⟨hint, hint_eq⟩ := hDdual A hA
    replace hint : Integrable (fun z => hs (D z) A • covariant P z)
      ((Measure.count : Measure J).prod μ) := hint
    replace hint_eq : ∫ z, hs (D z) A • covariant P z ∂((Measure.count : Measure J).prod μ) = A :=
      hint_eq
    have hsec := (integrable_cp_iff μ _).1 hint
    have hsecE : ∀ s, Integrable
        (fun g => hs (D (parent s, g)) A • conjugateTesterSeed g (E s)) μ := by
      intro s
      refine Integrable.mono' ((hsec (parent s)).norm.const_mul (‖E s‖ / ‖P (parent s)‖)) ?_ ?_
      · exact ((hs_cont A).comp_aestronglyMeasurable (hDsec (parent s))).smul
          (conj_cont _).aestronglyMeasurable
      · refine ae_of_all _ fun g => le_of_eq ?_
        simp only [covariant, norm_smul, conj_norm]
        field_simp [hPn (parent s)]
    have hintE := (integrable_cp_iff μ (fun z => hs (D (parent z.1, z.2)) A • covariant E z)).2 hsecE
    refine ⟨hintE, ?_⟩
    show ∫ z, hs (D (parent z.1, z.2)) A • covariant E z ∂((Measure.count : Measure S).prod μ) = A
    rw [integral_cp μ _ hintE, regroup]
    conv_rhs => rw [← hint_eq, integral_cp μ _ hint]
    congr 1; funext i
    simp only [covariant]
    rw [← integral_finset_sum _ (fun s _ => hsecE s)]
    congr 1; funext g
    have : ∀ s ∈ Finset.univ.filter (fun s => parent s = i),
        hs (D (parent s, g)) A • conjugateTesterSeed g (E s) =
          hs (D (i, g)) A • conjugateTesterSeed g (E s) := by
      intro s hs'; rw [(Finset.mem_filter.1 hs').2]
    rw [Finset.sum_congr rfl this, ← Finset.smul_sum, hcs]
  · unfold eta
    rw [integral_cp μ _ hηE, integral_cp μ _ hηint, regroup]
    congr 1; funext i
    simp_rw [heta, integral_const_mul]
    have : ∀ s ∈ Finset.univ.filter (fun s => parent s = i),
        (E s).trace.re / (P (parent s)).trace.re *
          ∫ g, etaIntegrand K (covariant P) D (parent s, g) ∂μ =
        (E s).trace.re / (P i).trace.re * ∫ g, etaIntegrand K (covariant P) D (i, g) ∂μ := by
      intro s hs'; rw [(Finset.mem_filter.1 hs').2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Finset.sum_div, htr, div_self (hPtr0 i),
      one_mul]

end M411

namespace M411
attribute [local instance] Classical.propDecidable Classical.decEq

lemma dyad_psd {d : ℕ} (Ψ : Op (Fin d)) : (operatorDyad Ψ).PosSemidef := by
  have : operatorDyad Ψ = Matrix.vecMulVec (fun p : ChoiBasis d => Ψ p.1 p.2)
      (star fun p : ChoiBasis d => Ψ p.1 p.2) := by
    ext p q; simp [operatorDyad, operatorCoordinates, Matrix.vecMulVec_apply]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

lemma inner_one {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    ∑ p, conj (v p) * v p = 1 := by
  have h : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  rw [← h, PiLp.inner_apply]

  refine Finset.sum_congr rfl fun p _ => ?_
  rw [RCLike.inner_apply, mul_comm]

def vmat {d : ℕ} (v : EuclideanSpace ℂ (ChoiBasis d)) : Op (Fin d) := fun a b => v (a, b)

lemma hs_vmat {d : ℕ} (v : EuclideanSpace ℂ (ChoiBasis d)) (hv : ‖v‖ = 1) :
    hsSquared (vmat v) = 1 := by
  have hr : res (vmat v) = v := by ext p; simp [res, vmat]
  simp [hsSquared, hs, hr, inner_self_eq_norm_sq_to_K, hv]

lemma trace_dyad_vmat {d : ℕ} (v : EuclideanSpace ℂ (ChoiBasis d)) (hv : ‖v‖ = 1) :
    (operatorDyad (vmat v)).trace = 1 := by
  rw [← inner_one v hv]
  simp [Matrix.trace, operatorDyad, operatorCoordinates, vmat, mul_comm]

lemma spectral_dyad {d : ℕ} (P : Op (ChoiBasis d)) (hP : P.IsHermitian) :
    P = ∑ k, ((hP.eigenvalues k : ℝ) : ℂ) • operatorDyad (vmat (hP.eigenvectorBasis k)) := by
  ext p q
  conv_lhs => rw [hP.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply, operatorDyad,
    operatorCoordinates, vmat, Matrix.star_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end M411

open M411

theorem solution {d : ℕ} (hd : 0 < d) (K : TomographyDomain)
    {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (haar : Measure (SU d)) (hhaar : IsProbabilityHaar haar)
    (P : J → Op (ChoiBasis d)) (D : J × GroupPair d → Op (ChoiBasis d))
    (hP : Seeds P)
    (hD : TomographyAdmissible (Measure.count.prod (haar.prod haar)) (covariant P) D K) :
    ∃ (n : ℕ) (parent : Fin n → J) (E : Fin n → Op (ChoiBasis d))
      (F : Fin n × GroupPair d → Op (ChoiBasis d)),
      Seeds E ∧ (∀ j, RankOneSeed (E j)) ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (fun j => parent j = i), E j = P i) ∧
      TomographyAdmissible (Measure.count.prod (haar.prod haar)) (covariant E) F K ∧
      eta K (Measure.count.prod (haar.prod haar)) (covariant E) F ≤
        eta K (Measure.count.prod (haar.prod haar)) (covariant P) D := by
  haveI : IsProbabilityMeasure haar := hhaar.1
  let hH : ∀ i, (P i).IsHermitian := fun i => (hP.1 i).1.1
  let ev : J × ChoiBasis d → ℝ := fun p => (hH p.1).eigenvalues p.2
  have hev0 : ∀ p, 0 ≤ ev p := fun p => (hP.1 p.1).1.eigenvalues_nonneg p.2
  let E'' : J × ChoiBasis d → Op (ChoiBasis d) := fun p =>
    ((ev p : ℝ) : ℂ) • operatorDyad (vmat ((hH p.1).eigenvectorBasis p.2))
  let S := {p : J × ChoiBasis d // 0 < ev p}
  let E' : S → Op (ChoiBasis d) := fun s => E'' s.1
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hnorm : ∀ p : J × ChoiBasis d, ‖(hH p.1).eigenvectorBasis p.2‖ = 1 :=
    fun p => ((hH p.1).eigenvectorBasis).orthonormal.1 p.2
  have hEpsd : ∀ s, (E' s).PosSemidef := fun s =>
    (dyad_psd _).smul (Complex.zero_le_real.2 s.2.le)
  have hEtr : ∀ s, (E' s).trace = ((ev s.1 : ℝ) : ℂ) := by
    intro s
    simp only [E', E'', Matrix.trace_smul, trace_dyad_vmat _ (hnorm _), smul_eq_mul, mul_one]
  have hsumS : ∀ i, ∑ s ∈ Finset.univ.filter (fun s : S => s.1.1 = i), E' s = P i := by
    intro i
    rw [Finset.sum_filter]
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : J × ChoiBasis d => 0 < ev p)
      (by simp) (fun p => if p.1 = i then E'' p else 0)]
    rw [Finset.sum_filter]
    have h1 : ∀ p : J × ChoiBasis d,
        (if 0 < ev p then (if p.1 = i then E'' p else 0) else 0) =
          if p.1 = i then E'' p else 0 := by
      intro p
      by_cases h : 0 < ev p
      · simp [h]
      · have : ev p = 0 := le_antisymm (not_lt.1 h) (hev0 p)
        simp [h, E'', this]
    simp only [h1]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [if_true]
      exact (spectral_dyad (P i) (hH i)).symm
    · intro j _ hj; simp [hj]
    · simp
  have regroup : ∀ {M : Type _} [AddCommMonoid M] (f : S → M),
      ∑ s, f s = ∑ i, ∑ s ∈ Finset.univ.filter (fun s : S => s.1.1 = i), f s :=
    fun f => (Finset.sum_fiberwise _ _ _).symm
  have hsumF : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => (e j).1.1 = i), E' (e j) = P i := by
    intro i
    rw [Finset.sum_filter, ← hsumS i, Finset.sum_filter]
    exact e.sum_comp (fun s => if s.1.1 = i then E' s else 0)
  have hm := refine_main K (haar.prod haar) P D (fun j => (e j).1.1) (fun j => E' (e j))
    (fun i => (hP.1 i).2) (fun j => hEpsd _) (fun i => by convert hsumF i) hD
  refine ⟨Fintype.card S, fun j => (e j).1.1, fun j => E' (e j),
    fun z => D ((e z.1).1.1, z.2), ⟨fun j => ⟨hEpsd _, ?_⟩, ?_⟩, fun j => ?_, ?_, hm.1, hm.2.le⟩
  · rw [hEtr]; simpa using (e j).2
  · rw [e.sum_comp (fun s => (E' s).trace), regroup, ← hP.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.trace_sum, hsumS i]
  · exact ⟨ev (e j).1, vmat ((hH (e j).1.1).eigenvectorBasis (e j).1.2), (e j).2,
      hs_vmat _ (hnorm _), rfl⟩
  · intro i
    convert hsumF i

end
