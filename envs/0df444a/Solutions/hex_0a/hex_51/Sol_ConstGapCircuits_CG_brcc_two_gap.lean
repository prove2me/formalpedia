-- Prove2me | solution 1 for ConstGapCircuits.CG.brcc_two_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:53:55.365463+00:00
-- url     : https://prove2.me/submissions/32bb89a5-49ea-4adb-a5dc-fa6b5c5425b3

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
namespace ConstGapCircuits.FNDLib
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
section Rep
variable {G : Type} [Group G] [TopologicalSpace G] (ρ : UnitaryRep G)
theorem rep_continuous : Continuous fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
  continuous_subtype_val.comp ρ.continuous_hom
theorem rep_mul (g h : G) : (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * ρ.hom h = ρ.hom (g * h) := by
  rw [map_mul]; rfl
theorem rep_one : (ρ.hom 1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = 1 := by
  rw [map_one]; rfl
theorem rep_star (g : G) : star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = ρ.hom g⁻¹ := by
  rw [map_inv]; rfl
theorem rep_star_mul (g : G) : star (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * ρ.hom g = 1 := by
  rw [rep_star, rep_mul, inv_mul_cancel, rep_one]
noncomputable def comap {H : Type} [Group H] [TopologicalSpace H] (f : H →* G) (hf : Continuous f) :
    UnitaryRep H where
  dim := ρ.dim
  hom := ρ.hom.comp f
  continuous_hom := ρ.continuous_hom.comp hf
noncomputable def mulVecL (d : ℕ) (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℂ] (Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A *ᵥ v
      map_add' := fun A B => Matrix.add_mulVec A B v
      map_smul' := fun c A => Matrix.smul_mulVec c A v }
end Rep
section Proj
variable {d : ℕ}
theorem proj_eq_of_fixed (P Q : Matrix (Fin d) (Fin d) ℂ) (hP : P * P = P ∧ P.IsHermitian)
    (hQ : Q * Q = Q ∧ Q.IsHermitian) (h : ∀ v, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  have hPQ : P * Q = Q := by
    ext i j
    have h1 : Q *ᵥ (Pi.single j 1) = Q *ᵥ (Q *ᵥ (Pi.single j 1)) := by
      rw [Matrix.mulVec_mulVec, hQ.1]
    have h2 := (h (Q *ᵥ Pi.single j 1)).2 h1.symm
    have := congrFun h2 i
    rw [Matrix.mulVec_single_one] at this
    have e : (P * Q) i j = (P *ᵥ Q.col j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e, this]; rfl
  have hQP : Q * P = P := by
    ext i j
    have h1 : P *ᵥ (Pi.single j 1) = P *ᵥ (P *ᵥ (Pi.single j 1)) := by
      rw [Matrix.mulVec_mulVec, hP.1]
    have h2 := (h (P *ᵥ Pi.single j 1)).1 h1.symm
    have := congrFun h2 i
    rw [Matrix.mulVec_single_one] at this
    have e : (Q * P) i j = (Q *ᵥ P.col j) i := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e, this]; rfl
  have e1 : P = Pᴴ := hP.2.symm
  have e2 : Q = Qᴴ := hQ.2.symm
  calc P = Pᴴ := e1
    _ = (Q * P)ᴴ := by rw [hQP]
    _ = Pᴴ * Qᴴ := Matrix.conjTranspose_mul Q P
    _ = P * Q := by rw [← e1, ← e2]
    _ = Q := hPQ
end Proj
section Haar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : UnitaryRep G)
set_option linter.unusedSectionVars false
instance haar_leftInv : (haarProbability (G := G)).IsMulLeftInvariant := by
  unfold haarProbability; infer_instance
theorem rep_integrable (μ : Measure G) [IsFiniteMeasure μ] :
    Integrable (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) μ :=
  (rep_continuous ρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem moment_mul_left (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    X * moment μ ρ = ∫ g, X * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂μ := by
  have := (ContinuousLinearMap.mul ℂ (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) X).integral_comp_comm
    (rep_integrable ρ μ)
  simp only [ContinuousLinearMap.mul_apply'] at this
  rw [this]; rfl
theorem moment_mul_right (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    moment μ ρ * X = ∫ g, (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * X ∂μ := by
  have := ((ContinuousLinearMap.mul ℂ (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)).flip X).integral_comp_comm
    (rep_integrable ρ μ)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at this
  rw [this]; rfl
theorem moment_mulVec (μ : Measure G) [IsFiniteMeasure μ] (v : Fin ρ.dim → ℂ) :
    moment μ ρ *ᵥ v = ∫ g, (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v ∂μ := by
  have := (mulVecL ρ.dim v).integral_comp_comm (rep_integrable ρ μ)
  exact this.symm
theorem mul_P (h : G) : (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
    invariantProjector ρ = invariantProjector ρ := by
  unfold invariantProjector
  rw [moment_mul_left]
  simp_rw [rep_mul]
  exact integral_mul_left_eq_self (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) h
theorem P_mul_P : invariantProjector ρ * invariantProjector ρ = invariantProjector ρ := by
  nth_rewrite 1 [invariantProjector]
  rw [moment_mul_right]
  simp_rw [mul_P]
  simp
theorem starP_mul (h : G) : star (invariantProjector ρ) *
    (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = star (invariantProjector ρ) := by
  have := congrArg star (mul_P ρ h⁻¹)
  rwa [star_mul, rep_star, inv_inv] at this
theorem star_P : star (invariantProjector ρ) = invariantProjector ρ := by
  have h1 : star (invariantProjector ρ) * invariantProjector ρ = star (invariantProjector ρ) := by
    calc star (invariantProjector ρ) * invariantProjector ρ
        = star (invariantProjector ρ) * moment (haarProbability (G := G)) ρ := rfl
      _ = ∫ g, star (invariantProjector ρ) * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
            ∂(haarProbability (G := G)) := moment_mul_left ρ _ _
      _ = star (invariantProjector ρ) := by simp_rw [starP_mul]; simp
  have h2 := congrArg star h1
  rw [star_mul, star_star] at h2
  exact h1.symm.trans h2
theorem P_mul (h : G) : invariantProjector ρ *
    (ρ.hom h : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = invariantProjector ρ := by
  have := starP_mul ρ h
  rwa [star_P] at this
theorem invariantProjector_spec' :
    invariantProjector ρ * invariantProjector ρ = invariantProjector ρ ∧
    (invariantProjector ρ).IsHermitian ∧
    (∀ g : G, ((ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * invariantProjector ρ = invariantProjector ρ) ∧
    (∀ v : Fin ρ.dim → ℂ, Matrix.mulVec (invariantProjector ρ) v = v ↔
      ∀ g : G, Matrix.mulVec ((ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) := by
  refine ⟨P_mul_P ρ, star_P ρ, mul_P ρ, fun v => ⟨fun hv g => ?_, fun hv => ?_⟩⟩
  · rw [← hv, Matrix.mulVec_mulVec, mul_P]
  · unfold invariantProjector
    rw [moment_mulVec]
    simp_rw [hv]
    simp
theorem moment_map {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (f : H →* G) (hf : Continuous f) (μ : Measure H) :
    moment (μ.map f) ρ = moment μ (comap ρ f hf) := by
  unfold moment
  rw [integral_map hf.measurable.aemeasurable]
  · rfl
  · exact (rep_continuous ρ).aestronglyMeasurable
def subtypeHom (K : ClosedSubgroup G) : K →* G where
  toFun := fun x => x.1
  map_one' := rfl
  map_mul' := fun _ _ => rfl
theorem subtypeHom_continuous (K : ClosedSubgroup G) : Continuous (subtypeHom K) :=
  continuous_subtype_val
theorem subgroupProjector_eq (K : ClosedSubgroup G) :
    subgroupProjector K ρ = invariantProjector (comap ρ (subtypeHom K) (subtypeHom_continuous K)) := by
  unfold subgroupProjector invariantProjector haarOn
  exact moment_map ρ (subtypeHom K) (subtypeHom_continuous K) _
theorem subgroupProjector_spec' (K : ClosedSubgroup G) :
    subgroupProjector K ρ * subgroupProjector K ρ = subgroupProjector K ρ ∧
    (subgroupProjector K ρ).IsHermitian ∧
    (∀ k ∈ K, ((ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) * subgroupProjector K ρ = subgroupProjector K ρ) ∧
    (∀ v : Fin ρ.dim → ℂ, Matrix.mulVec (subgroupProjector K ρ) v = v ↔
      ∀ k ∈ K, Matrix.mulVec ((ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) := by
  rw [subgroupProjector_eq]
  obtain ⟨h1, h2, h3, h4⟩ := invariantProjector_spec' (comap ρ (subtypeHom K) (subtypeHom_continuous K))
  refine ⟨h1, h2, fun k hk => h3 ⟨k, hk⟩, fun v => ?_⟩
  exact (h4 v).trans ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩
end Haar
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem closedGenerated_fixed' (S : Set G) (ρ : UnitaryRep G) (v : Fin ρ.dim → ℂ) :
    (∀ k ∈ closedGenerated S, (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) ↔
      ∀ s ∈ S, (Matrix.mulVec (ρ.hom s : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v := by
  constructor
  · intro h s hs
    exact h s (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hs))
  · intro h
    let F : Subgroup G :=
      { carrier := {k | (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v}
        one_mem' := by
          change (ρ.hom 1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v
          rw [rep_one, Matrix.one_mulVec]
        mul_mem' := by
          intro a b ha hb
          change (ρ.hom (a * b) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v
          change (ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v at ha
          change (ρ.hom b : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v at hb
          rw [← rep_mul, ← Matrix.mulVec_mulVec, hb, ha]
        inv_mem' := by
          intro a ha
          change (ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v at ha
          change (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v = v
          calc (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v
              = (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ
                  ((ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *ᵥ v) := by rw [ha]
            _ = v := by rw [Matrix.mulVec_mulVec, rep_mul, inv_mul_cancel, rep_one, Matrix.one_mulVec] }
    have hF : IsClosed (F : Set G) :=
      isClosed_eq ((mulVecL ρ.dim v).continuous.comp (rep_continuous ρ)) continuous_const
    have h1 : Subgroup.closure S ≤ F := (Subgroup.closure_le F).2 h
    have h2 := Subgroup.topologicalClosure_minimal _ h1 hF
    intro k hk
    exact h2 hk
end Gen
section Haar2
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (ρ : UnitaryRep G)
set_option linter.unusedSectionVars false
theorem moment_comm (μ : Measure G) [IsFiniteMeasure μ] (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
    (h : ∀ g, X * (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * X) :
    X * moment μ ρ = moment μ ρ * X := by
  rw [moment_mul_left, moment_mul_right]
  simp_rw [h]
theorem subgroupProjector_commute' (K K' : ClosedSubgroup G)
    (hKK' : ∀ a ∈ K, ∀ b ∈ K', a * b = b * a) :
    subgroupProjector K ρ * subgroupProjector K' ρ = subgroupProjector K' ρ * subgroupProjector K ρ := by
  have hc : ∀ a : K, (ρ.hom a.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * subgroupProjector K' ρ =
      subgroupProjector K' ρ * (ρ.hom a.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
    intro a
    rw [subgroupProjector_eq]
    exact moment_comm (comap ρ (subtypeHom K') (subtypeHom_continuous K')) _ _
      (fun b => by
        change (ρ.hom a.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * ρ.hom b.1 = ρ.hom b.1 * ρ.hom a.1
        rw [rep_mul, rep_mul, hKK' a.1 a.2 b.1 b.2])
  rw [subgroupProjector_eq ρ K]
  exact (moment_comm (comap ρ (subtypeHom K) (subtypeHom_continuous K)) _ _
    (fun a => (hc a).symm)).symm
theorem moment_average' {ι : Type} [Fintype ι] (μ : ι → Measure G)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    moment ((Fintype.card ι : ENNReal)⁻¹ • ∑ i, μ i) ρ =
      (Fintype.card ι : ℂ)⁻¹ • ∑ i, moment (μ i) ρ := by
  unfold moment
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => by
    have := hμ i; exact rep_integrable ρ (μ i))]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  rfl
theorem rep_bound : ∃ C, ∀ g : G, ‖(ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (rep_continuous ρ).continuousOn
  exact ⟨C, fun g => hC g (Set.mem_univ g)⟩
theorem moment_mconv [MeasurableMul₂ G] (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    moment (μ.mconv ν) ρ = moment μ ρ * moment ν ρ := by
  unfold Measure.mconv
  have hint : Integrable (fun z : G × G => (ρ.hom z.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
      (ρ.hom z.2 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) (μ.prod ν) := by
    obtain ⟨C, hC⟩ := rep_bound ρ
    refine Integrable.of_bound ?_ (C * C) (Filter.Eventually.of_forall fun z => ?_)
    · exact (((rep_continuous ρ).stronglyMeasurable.comp_measurable measurable_fst).mul
        ((rep_continuous ρ).stronglyMeasurable.comp_measurable measurable_snd)).aestronglyMeasurable
    · refine (norm_mul_le _ _).trans ?_
      have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) h0
  calc moment (Measure.map (fun x : G × G => x.1 * x.2) (μ.prod ν)) ρ
      = ∫ z, (ρ.hom (z.1 * z.2) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂(μ.prod ν) := by
        unfold moment
        rw [integral_map measurable_mul.aemeasurable (rep_continuous ρ).aestronglyMeasurable]
    _ = ∫ z, (ρ.hom z.1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
          (ρ.hom z.2 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂(μ.prod ν) := by
        simp_rw [rep_mul]
    _ = ∫ x, ∫ y, (ρ.hom x : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
          (ρ.hom y : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) ∂ν ∂μ := integral_prod _ hint
    _ = ∫ x, (ρ.hom x : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * moment ν ρ ∂μ := by
        simp_rw [← moment_mul_left]
    _ = moment μ ρ * moment ν ρ := (moment_mul_right ρ μ _).symm
theorem moment_dirac_one : moment (Measure.dirac (1 : G)) ρ = 1 := by
  unfold moment
  rw [integral_dirac' _ _ (rep_continuous ρ).stronglyMeasurable, rep_one]
theorem moment_foldl [MeasurableMul₂ G] (l : List (Measure G)) (hl : ∀ μ ∈ l, IsFiniteMeasure μ) :
    ∀ (acc : Measure G) [IsFiniteMeasure acc],
      moment (l.foldl Measure.mconv acc) ρ = moment acc ρ * (l.map (fun μ => moment μ ρ)).prod := by
  induction l with
  | nil => intro acc _; simp
  | cons μ l ih =>
    intro acc _
    have : IsFiniteMeasure μ := hl μ (List.mem_cons_self)
    rw [List.foldl_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), moment_mconv,
      List.map_cons, List.prod_cons, mul_assoc]
theorem moment_measureProduct' [MeasurableMul₂ G] (l : List (Measure G))
    (hl : ∀ μ ∈ l, IsProbabilityMeasure μ) :
    moment (measureProduct l) ρ = (l.map (fun μ => moment μ ρ)).prod := by
  unfold measureProduct
  rw [moment_foldl ρ l (fun μ hμ => by have := hl μ hμ; infer_instance), moment_dirac_one, one_mul]
theorem moment_mul_P (ν : Measure G) [IsProbabilityMeasure ν] :
    moment ν ρ * invariantProjector ρ = invariantProjector ρ := by
  rw [moment_mul_right]; simp_rw [mul_P]; simp
theorem P_mul_moment (ν : Measure G) [IsProbabilityMeasure ν] :
    invariantProjector ρ * moment ν ρ = invariantProjector ρ := by
  rw [moment_mul_left]; simp_rw [P_mul]; simp
theorem sub_P_pow (ν : Measure G) [IsProbabilityMeasure ν] (k : ℕ) (hk : 1 ≤ k) :
    (moment ν ρ - invariantProjector ρ) ^ k = moment ν ρ ^ k - invariantProjector ρ := by
  have hMP : ∀ j : ℕ, moment ν ρ ^ j * invariantProjector ρ = invariantProjector ρ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, moment_mul_P, ih]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, ← pow_succ, hMP, P_mul_moment, P_mul_P]
    abel
theorem moment_replicate [MeasurableMul₂ G] (ν : Measure G) [IsProbabilityMeasure ν] (k : ℕ) :
    moment (measureProduct (List.replicate k ν)) ρ = moment ν ρ ^ k := by
  rw [moment_measureProduct' ρ _ (fun μ hμ => by rw [List.eq_of_mem_replicate hμ]; infer_instance),
    List.map_replicate, List.prod_replicate]
theorem opNorm_pow_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (hk : 1 ≤ k) :
    opNorm (A ^ k) ≤ opNorm A ^ k := by
  unfold opNorm
  rw [map_pow]
  exact norm_pow_le' _ hk
theorem moment_convolution' [MeasurableMul₂ G] (ν ν₁ ν₂ : Measure G) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (k : ℕ) (hk : 1 ≤ k) :
    moment (ν₁.mconv ν₂) ρ = moment ν₁ ρ * moment ν₂ ρ ∧
    (moment ν ρ - invariantProjector ρ)^k =
      moment (measureProduct (List.replicate k ν)) ρ - invariantProjector ρ ∧
    essentialNorm (measureProduct (List.replicate k ν)) ρ ≤ essentialNorm ν ρ ^ k := by
  have h2 : (moment ν ρ - invariantProjector ρ)^k =
      moment (measureProduct (List.replicate k ν)) ρ - invariantProjector ρ := by
    rw [moment_replicate, sub_P_pow ρ ν k hk]
  refine ⟨moment_mconv ρ ν₁ ν₂, h2, ?_⟩
  unfold essentialNorm
  rw [← h2]
  exact opNorm_pow_le _ k hk
end Haar2
end ConstGapCircuits.FNDLib
namespace ConstGapCircuits.FNDLib
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
instance cl2_mm : MeasurableMul₂ (Cl 2) := inferInstance
theorem edgeSupport_two_mem (i : Fin 2) : i ∈ edgeSupport 2 ⟨0, by norm_num⟩ := by
  fin_cases i <;> simp [edgeSupport]
theorem supportedMatrix_empty_comm (S : Finset (Fin 2)) (hS : ∀ i, i ∈ S) (A : Mat 2)
    (hA : supportedMatrix Sᶜ A) (U : Mat 2) : U * A = A * U := by
  obtain ⟨B, hB⟩ := hA
  have hsub : ∀ f g : (↥(Sᶜ : Finset (Fin 2))) → Fin 2, f = g := by
    intro f g; funext i; exact absurd (hS i.1) (Finset.mem_compl.mp i.2)
  have hAe : A = (B (fun _ => 0) (fun _ => 0)) • (1 : Mat 2) := by
    ext x y
    rw [hB x y]
    by_cases hxy : x = y
    · subst hxy
      simp only [Finset.mem_compl, not_not, implies_true, if_true, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [hsub (fun i => x i) (fun _ => 0)]
    · have : ¬ (∀ i, i ∉ (Sᶜ : Finset (Fin 2)) → x i = y i) := by
        intro h; apply hxy; funext i; exact h i (by simp [hS i])
      rw [if_neg this, Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero]
  rw [hAe, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
theorem localClifford_two_top (U : Cl 2) : U ∈ localClifford (edgeSupport 2 ⟨0, by norm_num⟩) := by
  intro A hA
  exact supportedMatrix_empty_comm _ edgeSupport_two_mem A hA _
theorem brcc_two_eq : brcc 2 = measureProduct [haarOn (localClifford (edgeSupport 2 ⟨0, by norm_num⟩))] := by
  unfold brcc brickwork
  rfl
theorem brcc_two_moment (ρ : UnitaryRep (Cl 2)) : moment (brcc 2) ρ = invariantProjector ρ := by
  rw [brcc_two_eq, moment_measureProduct' ρ _ (fun μ hμ => by
    rw [List.mem_singleton.mp hμ]; infer_instance)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  change subgroupProjector _ ρ = _
  apply proj_eq_of_fixed _ _ ⟨(subgroupProjector_spec' ρ _).1, (subgroupProjector_spec' ρ _).2.1⟩
    ⟨(invariantProjector_spec' ρ).1, (invariantProjector_spec' ρ).2.1⟩
  intro v
  rw [(subgroupProjector_spec' ρ _).2.2.2 v, (invariantProjector_spec' ρ).2.2.2 v]
  exact ⟨fun h g => h g (localClifford_two_top g), fun h g _ => h g⟩
theorem brcc_two_gap' : spectralGap (brcc 2) = 1 := by
  have h : ∀ ρ : UnitaryRep (Cl 2), repGap (brcc 2) ρ = 1 := by
    intro ρ
    unfold repGap essentialNorm opNorm
    rw [brcc_two_moment, sub_self, map_zero, norm_zero, sub_zero]
  have : Nonempty (UnitaryRep (Cl 2)) := ⟨⟨0, 1, continuous_const⟩⟩
  unfold spectralGap
  simp_rw [h]
  exact ciInf_const
end ConstGapCircuits.FNDLib
open ConstGapCircuits
theorem solution : spectralGap (brcc 2) = 1 := ConstGapCircuits.FNDLib.brcc_two_gap'
