-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.lemma2_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T10:32:51.070132+00:00
-- url     : https://prove2.me/submissions/0858ac7a-41c7-4615-8b01-9822073ae2fc

import Definitions.hex_3e.hex_71.Def_QAlgorithms_Papers_Independent_Next46_P16
noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}

lemma frame {A : CanonicalOperator n} (ha : 0 ≤ A) (h : positiveFrameTrace A < ⊤)
    {ι : Type} {e : ι → CanonicalHilbert n} (he : Orthonormal ℂ e) :
    Summable (fun i => ‖CFC.sqrt A (e i)‖^2) := by
  let R := CFC.sqrt A
  have hr : R.adjoint = R :=
    ((ContinuousLinearMap.nonneg_iff_isPositive R).mp (CFC.sqrt_nonneg A)).isSelfAdjoint.adjoint_eq
  have hs : R * R = A := CFC.sqrt_mul_sqrt_self A ha
  have eq (x : CanonicalHilbert n) : (inner ℂ x (A x)).re = ‖R x‖^2 := by
    have ht := ContinuousLinearMap.adjoint_inner_left R (R x) x
    rw [hr] at ht
    rw [← hs,mul_apply_eq_comp,← ht]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  apply summable_of_sum_le (c := (positiveFrameTrace A).toReal) (fun _ => sq_nonneg _)
  intro s
  let b := (Fintype.equivFin s).symm
  let f : Fin (Fintype.card s) → ι := fun i => b i
  have hf : Function.Injective f := Subtype.val_injective.comp b.injective
  have hh := he.comp f hf
  have h0 : ∑ i, ENNReal.ofReal (inner ℂ ((e ∘ f) i) (A ((e ∘ f) i))).re ≤
      positiveFrameTrace A :=
    le_iSup_of_le (Fintype.card s) (le_iSup_of_le (e ∘ f) (le_iSup_of_le hh le_rfl))
  simp_rw [eq] at h0
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_le_iff_le_toReal h.ne] at h0
  rw [← Finset.sum_attach s]
  change ∑ i : s, ‖R (e i)‖^2 ≤ _
  rw [← Equiv.sum_comp b (fun i : s => ‖R (e i)‖^2)]
  exact h0

lemma compact_frame {A : CanonicalOperator n} (ha : 0 ≤ A) (h : positiveFrameTrace A < ⊤) :
    IsCompactOperator A := by
  classical
  let R := CFC.sqrt A
  have hr : R.adjoint = R :=
    ((ContinuousLinearMap.nonneg_iff_isPositive R).mp (CFC.sqrt_nonneg A)).isSelfAdjoint.adjoint_eq
  have hs : R * R = A := CFC.sqrt_mul_sqrt_self A ha
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ (CanonicalHilbert n)
  let D (i : s) := rankOne ℂ (R (b i)) (R (b i))
  have hd : Summable D := by
    apply Summable.of_norm
    simpa only [D,norm_rankOne,sq] using frame ha h b.orthonormal
  have eq : (∑' i, D i) = A := by
    ext x : 1
    let L : CanonicalOperator n →L[ℂ] CanonicalHilbert n :=
      ContinuousLinearMap.apply ℂ (CanonicalHilbert n) x
    have ht := L.hasSum hd.hasSum
    apply ht.unique
    rw [← hs]
    refine (R.hasSum (b.hasSum_repr (R x))).congr_fun ?_
    intro i
    change rankOne ℂ (R (b i)) (R (b i)) x = _
    rw [rankOne_apply,map_smul,b.repr_apply_apply,← ContinuousLinearMap.adjoint_inner_left R,hr]
  rw [← eq]
  apply isCompactOperator_of_tendsto hd.hasSum
  filter_upwards with u
  change IsCompactOperator (⇑(∑ i ∈ u, D i : CanonicalOperator n))
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hD : IsCompactOperator (D i) := by
      rw [show D i = _ from rankOne_def' (𝕜:=ℂ) (R (b i)) (R (b i))]
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (R (b i)))).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (R (b i)))
    exact hD.add ih

lemma compact_pow (p : ℕ) (T : CanonicalOperator n) (h : IsSchatten p T) :
    IsCompactOperator ((CFC.abs T)^p) := by
  apply compact_frame _ h.2
  exact CStarAlgebra.pow_nonneg (CFC.abs_nonneg T) p

end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
lemma compact_of_square (T : CanonicalOperator n)
    (h : IsCompactOperator (⇑(T.adjoint.comp T))) : IsCompactOperator T := by
  classical
  let A := T.adjoint.comp T
  let B := Metric.closedBall (0 : CanonicalHilbert n) 1
  obtain ⟨K,hK,sub⟩ := h.image_closedBall_subset_compact 1
  have ht : TotallyBounded (A '' B) := hK.totallyBounded.subset sub
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨s,hs,hfin,cover⟩ := Metric.finite_approx_of_totallyBounded ht (ε^2/2) (by positivity)
  choose y hy ey using fun i : s => hs i.property
  refine ⟨Set.range (fun i : s => T (y i)),?_,?_⟩
  · have := hfin.to_subtype
    exact Set.finite_range _
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_image_of_mem A hx))
  let i : s := ⟨z,hz⟩
  refine Set.mem_iUnion₂.mpr ⟨T (y i),⟨i,rfl⟩,?_⟩
  have hd : ‖A (x-y i)‖ < ε^2/2 := by
    rw [map_sub,ey,← dist_eq_norm]
    exact hz'
  have hb : ‖x-y i‖ ≤ 2 := by
    have hv := hy i
    simp only [B,Metric.mem_closedBall,dist_zero_right] at hx hv
    exact (norm_sub_le _ _).trans (by linarith)
  change T x ∈ Metric.ball (T (y i)) ε
  rw [Metric.mem_ball,dist_eq_norm,← map_sub]
  let u := x-y i
  have he : ‖T u‖^2 = ‖inner ℂ (A u) u‖ := by
    unfold A
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  have hh : ‖T u‖^2 < ε^2 := calc
    _ = _ := he
    _ ≤ ‖A u‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ ‖A u‖ * 2 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ < _ := by change ‖A (x-y i)‖ * 2 < _; linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hh

lemma reduce_power (A : CanonicalOperator n) (ha : IsSelfAdjoint A) (p : ℕ)
    (h : IsCompactOperator (⇑(A^(p+1)))) : IsCompactOperator A := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    apply ih
    apply compact_of_square
    rw [(ha.pow _).adjoint_eq]
    change IsCompactOperator (⇑(A^(p+1) * A^(p+1)))
    rw [← pow_add,show p+1+(p+1) = p+1+1+p by omega,pow_add]
    exact h.comp_clm (A^p)

lemma schatten_compact (p : ℕ) (T : CanonicalOperator n) (h : IsSchatten p T) :
    IsCompactOperator T := by
  have hc := compact_pow p T h
  have hp := h.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm] at hc
  have ha := reduce_power (CFC.abs T) (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)) k hc
  apply compact_of_square
  change IsCompactOperator (⇑(star T * T))
  rw [← CFC.abs_mul_abs]
  exact ha.comp_clm _
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}

lemma parseval {ι : Type} (b : HilbertBasis ι ℂ (CanonicalHilbert n))
    (x : CanonicalHilbert n) :
    ∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖^2) = ENNReal.ofReal (‖x‖^2) := by
  have h : HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,HilbertBasis.repr_apply_apply,
      LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr x)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable,h.tsum_eq]

lemma basis_trace {A : CanonicalOperator n} (ha : 0 ≤ A)
    {ι : Type} (b : HilbertBasis ι ℂ (CanonicalHilbert n)) :
    positiveFrameTrace A = ∑' i, ENNReal.ofReal (inner ℂ (b i) (A (b i))).re := by
  classical
  refine le_antisymm ?_ ?_
  · let R := CFC.sqrt A
    have hr : R.adjoint = R :=
      ((ContinuousLinearMap.nonneg_iff_isPositive R).mp (CFC.sqrt_nonneg A)).isSelfAdjoint.adjoint_eq
    have hs : R * R = A := CFC.sqrt_mul_sqrt_self A ha
    have eq (x : CanonicalHilbert n) : (inner ℂ x (A x)).re = ‖R x‖^2 := by
      have ht := ContinuousLinearMap.adjoint_inner_left R (R x) x
      rw [hr] at ht
      rw [← hs,mul_apply_eq_comp,← ht]
      exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    unfold positiveFrameTrace
    refine iSup_le fun m => iSup_le fun v => iSup_le fun hv => ?_
    have ex (x : CanonicalHilbert n) :
        ENNReal.ofReal (inner ℂ x (A x)).re =
        ∑' i, ENNReal.ofReal (‖inner ℂ x (R (b i))‖^2) := by
      rw [eq,← parseval b (R x)]
      apply tsum_congr
      intro i
      rw [← ContinuousLinearMap.adjoint_inner_left R x,hr,norm_inner_symm]
    simp_rw [fun j => ex (v j)]
    rw [← tsum_fintype (L := SummationFilter.unconditional (Fin m)), ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      (hv.inner_products_summable (R (b i)))]
    exact ENNReal.ofReal_le_ofReal (hv.tsum_inner_products_le _)
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let e := (Fintype.equivFin s).symm
    let f : Fin (Fintype.card s) → ι := fun i => e i
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    rw [← Finset.sum_attach s]
    change ∑ i : s, ENNReal.ofReal (inner ℂ (b i) (A (b i))).re ≤ _
    rw [← Equiv.sum_comp e (fun i : s => ENNReal.ofReal (inner ℂ (b i) (A (b i))).re)]
    exact le_iSup_of_le (Fintype.card s) (le_iSup_of_le (b ∘ f)
      (le_iSup_of_le (b.orthonormal.comp f hf) le_rfl))
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
open Module Module.End
open scoped InnerProductSpace
lemma eigenbasis (A : CanonicalOperator n) (ha : IsSelfAdjoint A) (hc : IsCompactOperator A) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (CanonicalHilbert n)) (r : ι → ℂ),
      ∀ i, A (b i) = r i • b i := by
  classical
  let E := fun μ : ℂ => eigenspace A.toLinearMap μ
  have inst (μ : ℂ) : CompleteSpace (E μ) := (A.isClosed_eigenspace μ).completeSpace_coe
  choose s b hb using fun μ : ℂ => exists_hilbertBasis ℂ (E μ)
  let I := Σ μ, s μ
  let v : I → CanonicalHilbert n := fun i => b i.1 i.2
  have hv : Orthonormal ℂ v := by
    constructor
    · rintro ⟨μ,i⟩
      exact (b μ).orthonormal.norm_eq_one i
    · rintro ⟨μ,i⟩ ⟨ν,j⟩ h
      by_cases he : μ = ν
      · subst ν
        exact (b μ).orthonormal.inner_eq_zero (show i ≠ j from fun h' => h (by rw [h']))
      exact ha.isSymmetric.orthogonalFamily_eigenspaces he (b μ i) (b ν j)
  have hd : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx' := (Submodule.mem_orthogonal' _ x).mp hx
    let L := innerSL ℂ x
    have kle : (⨆ μ, E μ) ≤ LinearMap.ker L.toLinearMap := by
      apply iSup_le
      intro μ y hy
      let z : E μ := ⟨y,hy⟩
      have hs := (L.comp (E μ).subtypeL).hasSum ((b μ).hasSum_repr z)
      change L y = 0
      apply hs.unique
      refine (hasSum_zero (α:=ℂ) (β:=s μ)).congr_fun ?_
      intro i
      rw [map_smul]
      change _ • inner ℂ x (v ⟨μ,i⟩) = 0
      rw [hx' _ (Submodule.subset_span (Set.mem_range_self _)), smul_zero]
    have h : x ∈ (⨆ μ, E μ)ᗮ :=
      (Submodule.mem_orthogonal' _ _).mpr (fun y hy => kle hy)
    have he : (⨆ μ, E μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc ha.isSymmetric
    rwa [he] at h
  refine ⟨I,HilbertBasis.mkOfOrthogonalEqBot hv hd,fun i => i.1,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  intro i
  exact mem_eigenspace_iff.mp (b i.1 i.2).property

end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
variable {ι : Type} (b : HilbertBasis ι ℂ (CanonicalHilbert n))
def cut (s : Finset ι) : CanonicalOperator n :=
  1 - ∑ i ∈ s, rankOne ℂ (b i) (b i)

lemma cut_self (s : Finset ι) : star (cut b s) = cut b s := by
  unfold cut
  rw [star_sub,star_one,ContinuousLinearMap.star_eq_adjoint,map_sum]
  simp only [adjoint_rankOne]

lemma cut_apply [DecidableEq ι] (s : Finset ι) (i : ι) :
    cut b s (b i) = if i ∈ s then 0 else b i := by
  unfold cut
  rw [sub_apply,one_apply_eq_self,sum_apply]
  simp [rankOne_apply, orthonormal_iff_ite.mp b.orthonormal,ite_smul]
  split <;> simp

lemma basis_ext {A D : CanonicalOperator n} (h : ∀ i, A (b i) = D (b i)) : A = D := by
  ext x : 1
  refine (A.hasSum (b.hasSum_repr x)).unique ?_
  refine (D.hasSum (b.hasSum_repr x)).congr_fun ?_
  intro i
  rw [map_smul,map_smul,h]

lemma cut_comm (A : CanonicalOperator n) (r : ι → ℂ) (he : ∀ i, A (b i) = r i • b i)
    (s : Finset ι) : cut b s * A = A * cut b s := by
  classical
  apply basis_ext b
  intro i
  by_cases hi : i ∈ s <;> simp [mul_apply_eq_comp,cut_apply,hi,he]

lemma cut_sq (s : Finset ι) : cut b s * cut b s = cut b s := by
  classical
  apply basis_ext b
  intro i
  by_cases hi : i ∈ s <;> simp [mul_apply_eq_comp,cut_apply,hi]

lemma cut_abs (T : CanonicalOperator n) (r : ι → ℂ) (he : ∀ i, CFC.abs T (b i) = r i • b i)
    (s : Finset ι) : CFC.abs (T * cut b s) = CFC.abs T * cut b s := by
  have hc := cut_comm b (CFC.abs T) r he s
  have hpos := star_left_conjugate_nonneg (CFC.abs_nonneg T) (cut b s)
  rw [cut_self,hc,mul_assoc,cut_sq] at hpos
  apply CFC.sqrt_unique _ hpos
  rw [star_mul,cut_self,← mul_assoc (cut b s * star T),mul_assoc (cut b s) (star T),
    ← CFC.abs_mul_abs,← mul_assoc (cut b s),hc,mul_assoc]
  simp only [mul_assoc]

lemma cut_pow (T : CanonicalOperator n) (r : ι → ℂ) (he : ∀ i, CFC.abs T (b i) = r i • b i)
    (s : Finset ι) (p : ℕ) (hp : 1 ≤ p) :
    (CFC.abs (T * cut b s))^p = (CFC.abs T)^p * cut b s := by
  rw [cut_abs b T r he]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ,pow_succ,ih (by omega),mul_assoc,← mul_assoc (cut b s),
      cut_comm b _ r he,mul_assoc (CFC.abs T),cut_sq,mul_assoc]

end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
lemma finite_dyads (p : ℕ) (T : CanonicalOperator n) (hT : IsSchatten p T)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ (m : ℕ) (f g : Fin m → CanonicalHilbert n),
      integerSchattenNorm p (T - ∑ i, rankOne ℂ (f i) (g i)) < ENNReal.ofReal eps := by
  classical
  have hp := hT.1
  have ha := CFC.abs_nonneg T
  have hc : IsCompactOperator (⇑(CFC.abs T)) := by
    have hd := compact_pow p T hT
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
    rw [hk,Nat.add_comm] at hd
    exact reduce_power _ (IsSelfAdjoint.of_nonneg ha) k hd
  obtain ⟨ι,b,r,hr⟩ := eigenbasis _ (IsSelfAdjoint.of_nonneg ha) hc
  let w (i : ι) := ENNReal.ofReal (inner ℂ (b i) (((CFC.abs T)^p) (b i))).re
  have hw : ∑' i, w i ≠ ⊤ := by
    rw [show (∑' i, w i) = _ from (basis_trace (CStarAlgebra.pow_nonneg ha p) b).symm]
    exact hT.2.ne
  have ep : 0 < (p : ℝ)⁻¹ := by have : 0 < p := hp; positivity
  have ht := ((ENNReal.continuous_rpow_const (y:=(p:ℝ)⁻¹)).tendsto _).comp
    (ENNReal.tendsto_tsum_compl_atTop_zero hw)
  rw [ENNReal.zero_rpow_of_pos ep] at ht
  obtain ⟨s,hs⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr heps))).exists
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i => T (b (e i)), fun i => b (e i),?_⟩
  have eq : T - ∑ i, rankOne ℂ (T (b (e i))) (b (e i)) = T * cut b s := by
    rw [Equiv.sum_comp e (fun i : s => rankOne ℂ (T (b i)) (b i))]
    change T - ∑ i ∈ s.attach, rankOne ℂ (T (b i)) (b i) = _
    rw [Finset.sum_attach s (fun i => rankOne ℂ (T (b i)) (b i)), cut, mul_sub, mul_one,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ext x : 1
    rw [mul_apply_eq_comp,rankOne_apply,rankOne_apply,map_smul]
  rw [eq,integerSchattenNorm,basis_trace (CStarAlgebra.pow_nonneg (CFC.abs_nonneg _) p) b,
    cut_pow b T r hr s p hp]
  have tail : ∑' i, ENNReal.ofReal
      (inner ℂ (b i) (((CFC.abs T)^p * cut b s) (b i))).re =
      ∑' i : {i // i ∉ s}, w i := by
    rw [← tsum_subtype_eq_of_support_subset (s:={i | i ∉ s}) (f:=fun i =>
      ENNReal.ofReal (inner ℂ (b i) (((CFC.abs T)^p * cut b s) (b i))).re) (by
        intro i hi hi'
        exact hi (by simp [mul_apply_eq_comp,cut_apply,hi']))]
    apply tsum_congr
    intro i
    rw [mul_apply_eq_comp,cut_apply,if_neg i.property]
  rw [tail]
  exact hs
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
def dyads {m : ℕ} (f g : Fin m → CanonicalHilbert n) : CanonicalOperator n :=
  ∑ i, rankOne ℂ (f i) (g i)
def cost {m : ℕ} (f g : Fin m → CanonicalHilbert n) : ℝ := ∑ i, ‖f i‖ * ‖g i‖

lemma dyads_compact {m : ℕ} (f g : Fin m → CanonicalHilbert n) :
    IsCompactOperator (dyads f g) := by
  classical
  unfold dyads
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have h : IsCompactOperator (rankOne ℂ (f i) (g i)) := by
      rw [rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (g i))).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (f i))
    exact h.add ih

def Perturb (n p : ℕ) : Prop :=
  ∀ (D : CanonicalOperator n), IsCompactOperator D →
    ∀ (m : ℕ) (f g : Fin m → CanonicalHilbert n),
    integerSchattenNorm p (D + dyads f g) ≤
      2 * (integerSchattenNorm p D + ENNReal.ofReal (cost f g))

lemma smooth_pair {m : ℕ} (a b : Fin m → CanonicalHilbert n) (δ : ℝ) (hd : 0 < δ) :
    ∃ f g : Fin m → Schwartz n,
      cost (a - schwartzToHilbert ∘ f) b < δ ∧
      cost (schwartzToHilbert ∘ f) (b - schwartzToHilbert ∘ g) < δ := by
  let E := Fin m → CanonicalHilbert n
  have dense : DenseRange (schwartzToHilbert (n:=n)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hm := DenseRange.piMap (fun _ : Fin m => dense)
  let s := {z : E × E | cost (a-z.1) b < δ ∧ cost z.1 (b-z.2) < δ}
  have ho : IsOpen s := by
    apply IsOpen.inter
    · exact isOpen_lt (f:=fun z : E × E => cost (a-z.1) b) (by unfold cost; fun_prop) (continuous_const (y:=δ))
    · exact isOpen_lt (f:=fun z : E × E => cost z.1 (b-z.2)) (by unfold cost; fun_prop) (continuous_const (y:=δ))
  obtain ⟨⟨f,g⟩,h⟩ := (hm.prodMap hm).exists_mem_open ho
    ⟨(a,b),by change cost (a-a) b < δ ∧ cost a (b-b) < δ; simp [cost,hd]⟩
  exact ⟨f,g,h⟩

theorem conditional (n : ℕ) (_hn : 0 < n) (p : ℕ) (_hp : 1 ≤ p)
    (T : CanonicalOperator n) (hT : IsSchatten p T) (pert : Perturb n p) :
    ∀ eps : ℝ, 0 < eps → ∃ (m : ℕ) (f g : Fin m → Schwartz n),
      integerSchattenNorm p (T - finiteSchwartzSum f g) < ENNReal.ofReal eps := by
  intro eps heps
  let d := eps/16
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨m,a,b,h⟩ := finite_dyads p T hT d hd
  obtain ⟨f,g,hf,hg⟩ := smooth_pair a b d hd
  let x := schwartzToHilbert ∘ f
  let y := schwartzToHilbert ∘ g
  let D := T - dyads a b
  have hc : IsCompactOperator D := (schatten_compact p T hT).sub (dyads_compact a b)
  have hh : IsCompactOperator (⇑(D + dyads (a-x) b)) := hc.add (dyads_compact _ _)
  have eq : T - finiteSchwartzSum f g = D + dyads (a-x) b + dyads x (b-y) := by
    change T - dyads x y = T - dyads a b + dyads (a-x) b + dyads x (b-y)
    have e : dyads (a-x) b = dyads a b - dyads x b := by
      simp [dyads,sub_apply,Finset.sum_sub_distrib]
    have e' : dyads x (b-y) = dyads x b - dyads x y := by
      simp [dyads,Finset.sum_sub_distrib]
    rw [e,e']; abel
  refine ⟨m,f,g,?_⟩
  rw [eq]
  have ub : integerSchattenNorm p D ≤ ENNReal.ofReal d := h.le
  refine (pert _ hh m x (b-y)).trans_lt ?_
  apply lt_of_le_of_lt (mul_le_mul_right (add_le_add
    ((pert _ hc m (a-x) b).trans (mul_le_mul_right
      (add_le_add ub (ENNReal.ofReal_le_ofReal hf.le)) _)) (ENNReal.ofReal_le_ofReal hg.le)) _)
  have e : 2 * (2 * (ENNReal.ofReal d + ENNReal.ofReal d) + ENNReal.ofReal d) =
      ENNReal.ofReal (2*(2*(d+d)+d)) := by
    simp [ENNReal.ofReal_add, ENNReal.ofReal_mul,hd.le,
      show 0 ≤ 2*(d+d) by positivity]
  rw [e]
  exact (ENNReal.ofReal_lt_ofReal_iff heps).mpr (by unfold d; linarith)
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma polar (T A : H →L[ℂ] H) (h : ∀ x, ‖T x‖ = ‖A x‖) :
    ∃ C : H →L[ℂ] H, ‖C‖ ≤ 1 ∧ ∀ x, C (A x) = T x := by
  let K := (LinearMap.range A.toLinearMap).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e := A.toLinearMap.codRestrict K (fun x => Submodule.le_topologicalClosure _
    (LinearMap.mem_range_self _ x))
  have hd : DenseRange e := by
    change DenseRange (Set.inclusion (show Set.range A ⊆ closure (Set.range A) from subset_closure) ∘ Set.rangeFactorization A)
    exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  let D := T.toLinearMap.extendOfNorm e
  refine ⟨D.comp K.orthogonalProjectionOnto,?_,fun x => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have hl := LinearMap.norm_extendOfNorm_apply_le (f:=T.toLinearMap) hd 1 (fun y => by rw [one_mul]; exact (h y).le) (K.orthogonalProjectionOnto x)
    exact hl.trans (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x) zero_le_one)
  change D (K.orthogonalProjectionOnto (e x : H)) = T x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact LinearMap.extendOfNorm_eq (f:=T.toLinearMap) hd
    ⟨1,fun y => by rw [one_mul]; exact (h y).le⟩ x

lemma normAbs (T : CanonicalOperator n) (x : CanonicalHilbert n) : ‖T x‖ = ‖CFC.abs T x‖ := by
  let A := CFC.abs T
  have ha := (ContinuousLinearMap.nonneg_iff_isPositive A).mp (CFC.abs_nonneg T)
  have e : inner ℂ (T x) (T x) = inner ℂ (A x) (A x) := by
    rw [← ContinuousLinearMap.adjoint_inner_left T, ← ContinuousLinearMap.adjoint_inner_left A,
      ha.isSelfAdjoint.adjoint_eq]
    change inner ℂ ((star T * T) x) x = inner ℂ ((A * A) x) x
    rw [show A * A = _ from CFC.abs_mul_abs T]
  have h := congrArg norm e
  simp [inner_self_eq_norm_sq_to_K] at h
  nlinarith [norm_nonneg (T x),norm_nonneg (A x)]
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
open scoped ComplexOrder
structure SVD (T : CanonicalOperator n) where
  I : Type
  b : HilbertBasis I ℂ (CanonicalHilbert n)
  U : CanonicalOperator n
  hu : ‖U‖ ≤ 1
  r : I → ℂ
  he : ∀ i, CFC.abs T (b i) = r i • b i
  fac : ∀ x, U (CFC.abs T x) = T x

lemma buildSVD (T : CanonicalOperator n) (hc : IsCompactOperator T) : Nonempty (SVD T) := by
  have ha := IsSelfAdjoint.of_nonneg (CFC.abs_nonneg T)
  have h : IsCompactOperator (⇑(CFC.abs T)) := by
    apply compact_of_square
    change IsCompactOperator (⇑(star (CFC.abs T) * CFC.abs T))
    rw [ha,CFC.abs_mul_abs]
    exact hc.clm_comp T.adjoint
  obtain ⟨ι,b,r,he⟩ := eigenbasis _ ha h
  obtain ⟨U,hu,hf⟩ := polar T (CFC.abs T) (normAbs T)
  exact ⟨⟨ι,b,U,hu,r,he,hf⟩⟩
namespace SVD
variable {T : CanonicalOperator n} (d : SVD T)
lemma act (i : d.I) : T (d.b i) = d.r i • d.U (d.b i) := by
  rw [← d.fac,d.he,map_smul]
lemma diag (i : d.I) : ‖inner ℂ (d.U (d.b i)) (T (d.b i))‖ = ‖d.r i‖ := by
  have hn := normAbs T (d.b i)
  rw [d.act,d.he,norm_smul,norm_smul,d.b.orthonormal.1 i,mul_one] at hn
  rw [d.act,inner_smul_right,norm_mul,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rw [sq,← mul_assoc,hn,hn]
lemma trace (p : ℕ) :
    positiveFrameTrace ((CFC.abs T)^p) = ∑' i, ENNReal.ofReal (‖d.r i‖^p) := by
  have ha := CStarAlgebra.pow_nonneg (CFC.abs_nonneg T) p
  rw [basis_trace ha d.b]
  apply tsum_congr
  intro i
  have h := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp ha).inner_nonneg_right (d.b i)
  have he (k : ℕ) : ((CFC.abs T)^k) (d.b i) = (d.r i)^k • d.b i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,mul_apply_eq_comp,d.he,map_smul,ih,smul_smul,pow_succ']
  rw [he,inner_smul_right,inner_self_eq_one_of_norm_eq_one (d.b.orthonormal.1 i),mul_one] at h ⊢
  rw [← norm_pow,← Complex.ofReal_re ‖d.r i ^ p‖, Complex.norm_of_nonneg' h]
end SVD
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
variable {ι : Type}
lemma bessel (b : HilbertBasis ι ℂ (CanonicalHilbert n)) (U : CanonicalOperator n)
    (hu : ‖U‖ ≤ 1) (x y : CanonicalHilbert n) (s : Finset ι) :
    ∑ i ∈ s, ‖inner ℂ (U (b i)) x‖ * ‖inner ℂ (b i) y‖ ≤ ‖x‖ * ‖y‖ := by
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  have h := (U.adjoint.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.adjoint.norm_map U).le.trans hu) (norm_nonneg _))
  rw [one_mul] at h
  refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans (mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _))
  · exact ((Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le _)).trans
      (Real.sqrt_sq (norm_nonneg _)).le).trans h
  · exact (Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le _)).trans
      (Real.sqrt_sq (norm_nonneg _)).le

lemma jensen (p : ℕ) (hp : 1 ≤ p) (w r : ι → ℝ) (s : Finset ι)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i * r i)^p ≤ ∑ i ∈ s, w i * (r i)^p := by
  simpa only [smul_eq_mul,mul_zero,zero_add,zero_pow (show p ≠ 0 by omega)] using
    (convexOn_pow (𝕜:=ℝ) p).map_add_sum_le (t:=s) (w:=w) (p:=r) (q:=(0:ℝ))
      (fun i _ => hw i) (sub_add_cancel 1 _) (fun i _ => hr i) (sub_nonneg.mpr hs) (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)

lemma pow_pair {R : Type} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) (hp : 1 ≤ p) :
    a^p + b^p ≤ (a+b)^p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,pow_succ,pow_succ,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega)) (add_nonneg ha hb))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (pow_nonneg ha _))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (pow_nonneg hb _))

lemma powers (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (p : ℕ) (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (show p ≠ 0 by omega)]
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (add_le_add le_rfl ih).trans (pow_pair _ _ (hf i) (Finset.sum_nonneg fun j _ => hf j) p hp)

lemma double (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a+b)^p ≤ 2^p * (a^p + b^p) := by
  rcases le_total a b with h | h
  · have hl : a+b ≤ 2*b := by linarith
    refine (pow_le_pow_left₀ (by positivity) hl p).trans ?_
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · have hl : a+b ≤ 2*a := by linarith
    refine (pow_le_pow_left₀ (by positivity) hl p).trans ?_
    rw [mul_pow]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
variable {D W : CanonicalOperator n} (d : SVD D) (u : SVD W)
def wt (i : u.I) (j : d.I) :=
  ‖inner ℂ (d.U (d.b j)) (u.U (u.b i))‖ * ‖inner ℂ (d.b j) (u.b i)‖

lemma row (i : u.I) (t : Finset d.I) : ∑ j ∈ t, wt d u i j ≤ 1 := by
  apply (bessel d.b d.U d.hu _ _ t).trans
  rw [u.b.orthonormal.1 i,mul_one]
  apply (u.U.le_opNorm _).trans
  rw [u.b.orthonormal.1 i,mul_one]
  exact u.hu

lemma col (j : d.I) (s : Finset u.I) : ∑ i ∈ s, wt d u i j ≤ 1 := by
  refine le_trans (le_of_eq ?_) (row u d j s)
  apply Finset.sum_congr rfl
  intro i _
  unfold wt
  rw [norm_inner_symm,norm_inner_symm (𝕜:=ℂ) (d.b j)]

def part (i : u.I) (t : Finset d.I) :=
  ∑ j ∈ t, inner ℂ (d.b j) (u.b i) * inner ℂ (u.U (u.b i)) (D (d.b j))

lemma part_lim (i : u.I) :
    Tendsto (part d u i) atTop (𝓝 (inner ℂ (u.U (u.b i)) (D (u.b i)))) := by
  have h := (innerSL ℂ (u.U (u.b i))).hasSum (D.hasSum (d.b.hasSum_repr (u.b i)))
  simp only [HilbertBasis.repr_apply_apply,map_smul,smul_eq_mul] at h
  exact h

lemma part_le (i : u.I) (t : Finset d.I) (p : ℕ) (hp : 1 ≤ p) :
    ‖part d u i t‖^p ≤ ∑ j ∈ t, wt d u i j * ‖d.r j‖^p := by
  refine le_trans ?_ (jensen p hp (wt d u i) (fun j => ‖d.r j‖) t
    (fun j => by unfold wt; positivity) (fun j => norm_nonneg _) (row d u i t))
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro j _
  rw [d.act,inner_smul_right,norm_mul,norm_mul,norm_inner_symm (𝕜:=ℂ) (u.U (u.b i))]
  unfold wt
  ring

include d in
lemma diag_le (s : Finset u.I) (p : ℕ) (hp : 1 ≤ p) :
    ENNReal.ofReal (∑ i ∈ s, ‖inner ℂ (u.U (u.b i)) (D (u.b i))‖^p) ≤
      positiveFrameTrace ((CFC.abs D)^p) := by
  have h := tendsto_finsetSum s (fun i _ => ((part_lim d u i).norm.pow p))
  apply le_of_tendsto (ENNReal.tendsto_ofReal h)
  filter_upwards with t
  rw [d.trace]
  refine le_trans ?_ (ENNReal.sum_le_tsum t)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (norm_nonneg _) p)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.sum_le_sum (fun i _ => part_le d u i t p hp)).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) (col d u j s)
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
variable {W : CanonicalOperator n} (u : SVD W)
lemma cost_bound {m : ℕ} (f g : Fin m → CanonicalHilbert n) (s : Finset u.I) :
    ∑ i ∈ s, ‖inner ℂ (u.U (u.b i)) (dyads f g (u.b i))‖ ≤ cost f g := by
  refine le_trans (b:=∑ i ∈ s, ∑ j, ‖inner ℂ (u.U (u.b i)) (f j)‖ * ‖inner ℂ (u.b i) (g j)‖) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [dyads,sum_apply,inner_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl ?_))
    intro j _
    rw [rankOne_apply,inner_smul_right,norm_mul,norm_inner_symm (𝕜:=ℂ) (g j),mul_comm]
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => bessel u.b u.U u.hu (f j) (g j) s

lemma real_bound (D : CanonicalOperator n) {m : ℕ} (f g : Fin m → CanonicalHilbert n)
    (h : W = D + dyads f g) (s : Finset u.I) (p : ℕ) (hp : 1 ≤ p) :
    ∑ i ∈ s, ‖u.r i‖^p ≤ 2^p *
    ((∑ i ∈ s, ‖inner ℂ (u.U (u.b i)) (D (u.b i))‖^p) + (cost f g)^p) := by
  let a (i : u.I) := ‖inner ℂ (u.U (u.b i)) (D (u.b i))‖
  let b (i : u.I) := ‖inner ℂ (u.U (u.b i)) (dyads f g (u.b i))‖
  have hb : ∑ i ∈ s, b i ^ p ≤ cost f g ^ p :=
    (powers s b (fun i => norm_nonneg _) p hp).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) (cost_bound u f g s) p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (by positivity))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (double (a i) (b i) (norm_nonneg _) (norm_nonneg _) p)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← u.diag,show W (u.b i) = D (u.b i) + dyads f g (u.b i) from
    congrArg (fun R : CanonicalOperator n => R (u.b i)) h,inner_add_right]
  exact norm_add_le _ _
end SchattenApprox
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open InnerProductSpace Filter
open scoped ENNReal Topology
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus
namespace SchattenApprox
variable {n : ℕ}
lemma perturbation (p : ℕ) (hp : 1 ≤ p) : Perturb n p := by
  intro D hc m f g
  let W := D + dyads f g
  obtain ⟨u⟩ := buildSVD W (hc.add (dyads_compact f g))
  obtain ⟨d⟩ := buildSVD D hc
  have hp0 : p ≠ 0 := by omega
  have hf : 0 ≤ cost f g := Finset.sum_nonneg fun i _ => by positivity
  let B := 2 * (integerSchattenNorm p D + ENNReal.ofReal (cost f g))
  have goal : positiveFrameTrace ((CFC.abs W)^p) ≤ B^p := by
    rw [u.trace,ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (norm_nonneg _) p)]
    apply (ENNReal.ofReal_le_ofReal (real_bound u D f g rfl s p hp)).trans
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg _) p)
        (pow_nonneg hf _), ENNReal.ofReal_pow hf]
    unfold B
    rw [mul_pow,ENNReal.ofReal_ofNat]
    apply mul_le_mul_right
    refine le_trans ?_ (pow_pair _ _ zero_le zero_le p hp)
    exact add_le_add ((diag_le d u s p hp).trans (ENNReal.rpow_inv_natCast_pow hp0 _).symm.le) le_rfl
  have h := ENNReal.rpow_le_rpow goal (show (0:ℝ) ≤ (p:ℝ)⁻¹ by positivity)
  rw [ENNReal.pow_rpow_inv_natCast hp0] at h
  exact h
end SchattenApprox
end

open QAlgorithms.Papers.Independent.Next46.P16
open scoped ENNReal
theorem solution (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : 1 ≤ p)
    (T : CanonicalOperator n) (hT : IsSchatten p T) :
    ∀ eps : ℝ, 0 < eps → ∃ (m : ℕ) (f g : Fin m → Schwartz n),
      integerSchattenNorm p (T - finiteSchwartzSum f g) < ENNReal.ofReal eps := by
  exact SchattenApprox.conditional n hn p hp T hT (SchattenApprox.perturbation p hp)
