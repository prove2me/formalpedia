-- Prove2me | Definitions.hex_5f.hex_97.Def_ECProfiles
-- name    : ECProfiles
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:30:22.674676+00:00
-- url     : https://prove2.me/theorems/5f970a6f-7964-54c7-a819-54629a256cc5
-- title:
--   Entanglement cost as a function of the flag probability
-- statement:
--   The cost of a flagged mixture is continuous in the flag probability. For a fair flag it equals half the cost of the tensor product. The supporting lemmas cover pure ancillas, products, local projections, and the effect of changing the mixing probability.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include EntanglementCost.Ancilla, EntanglementCost.Local, EntanglementCost.Powers, EntanglementCost.Products, EntanglementCost.Fair.

import Definitions.hex_27.hex_a5.Def_ECCost
import Definitions.hex_fc.hex_2c.Def_ECFlags
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/- EntanglementCost.Ancilla -/
section
/-! Pure entanglement of any prescribed size in [0,k] on k qubits per party. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels Set
open scoped Matrix ComplexOrder

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

/-- Local pure padding in the existing registers. -/
theorem blank (ρ : DensityMatrix (A × B)) :
    ∃ τ : DensityMatrix (A × B), IsPure τ ∧ (alice τ).vonNeumann = 0 := by
  obtain ⟨⟨a,b⟩⟩ := Fintype.card_pos_iff.mp
    ((rank_pos ρ).trans_le (Matrix.rank_le_card_width _))
  let v (i : A) : ℂ := if i = a then 1 else 0
  have hv : ∑ i, Complex.normSq (v i) = 1 := by simp [v]
  let w (i : A × B) : ℂ := if i.2 = b then v i.1 else 0
  have hw : ∑ i, Complex.normSq (w i) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w,apply_ite Complex.normSq,Complex.normSq_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hv]
  refine ⟨pureState w hw,⟨_,rfl⟩,?_⟩
  have hm : alice (pureState w hw) = pureState v hv := by
    apply DensityMatrix.ext
    ext i j
    simp [alice, pureState, Matrix.sum_apply, Matrix.submatrix_apply, w, Matrix.vecMulVec_apply,
      Pi.star_apply, apply_ite star, ite_mul]
  rw [hm, pureState_entropy_zero]

theorem diagonal_pure (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ ψ : DensityMatrix (I × I), IsPure ψ ∧ (alice ψ).vonNeumann = shannon p := by
  let v (i : I × I) : ℂ := if i.1 = i.2 then Real.sqrt (p i.1) else 0
  have hv : ∑ i, Complex.normSq (v i) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [v, apply_ite Complex.normSq, Complex.normSq_zero, Complex.normSq_ofReal,
      Real.mul_self_sqrt (hp _), Finset.sum_ite_eq, Finset.mem_univ, if_true, hs]
  refine ⟨pureState v hv,⟨_,rfl⟩,?_⟩
  apply DensityMatrix.entropy_eq_shannon_of_diagonalization _ _ 1
  change _ = 1 * Matrix.diagonal (fun i => (p i : ℂ)) * star (1 : Matrix I I ℂ)
  rw [star_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [alice, pureState, Matrix.sum_apply, Matrix.submatrix_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, v, apply_ite star, star_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp only [if_true, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hp _)]
  · simp [h, Ne.symm h]

theorem pure_qubits (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ k) :
    ∃ ψ : DensityMatrix (Fin (2^k) × Fin (2^k)),
      IsPure ψ ∧ (alice ψ).vonNeumann / Real.log 2 = x := by
  let p (t : ℝ) (i : Fin (2^k)) := (1-t) * (if i = 0 then 1 else 0) + t / (2:ℝ)^k
  have hc : Continuous (fun t => shannon (p t)) := by
    apply Continuous.neg
    apply continuous_finsetSum
    intro i _
    apply Real.continuous_mul_log.comp
    unfold p
    fun_prop
  have h₀ : shannon (p 0) = 0 := by
    unfold shannon
    rw [Finset.sum_eq_zero, neg_zero]
    intro i _
    by_cases hi : i = 0 <;> simp [p, hi]
  have h₁ : shannon (p 1) = (k : ℝ) * Real.log 2 := by
    simp only [shannon,p,sub_self,zero_mul,zero_add,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,one_div,Real.log_inv,Real.log_pow]
    field_simp
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show x * Real.log 2 ∈ Icc (shannon (p 0)) (shannon (p 1)) by
      rw [h₀,h₁]
      exact ⟨mul_nonneg hx Scalar.log_two_pos.le,mul_le_mul_of_nonneg_right hx' Scalar.log_two_pos.le⟩)
  have hp (i : Fin (2^k)) : 0 ≤ p t i :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by split <;> norm_num))
      (div_nonneg ht.1 (by positivity))
  have hs : ∑ i, p t i = 1 := by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0), sub_add_cancel]
  obtain ⟨ψ,hψ,hu⟩ := diagonal_pure (p t) hp hs
  exact ⟨ψ,hψ,(div_eq_iff Scalar.log_two_pos.ne').mpr (hu.trans he)⟩

end EntanglementCost
end
end

/- EntanglementCost.Local -/
section
/-!
# Local projective measurements and the convex roof

We keep the diagonal blocks unnormalized until the last step. A zero
block can be assigned any pure state, since it always has weight zero.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels EntropyMixtures
open scoped Matrix ComplexOrder

variable {A B C D F I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype I]

theorem scaled_roof (ρ : DensityMatrix (A × B)) (s : ℝ) (hs : 0 ≤ s)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (τ : I → DensityMatrix (A × B))
    (ht : ∀ i, IsPure (τ i))
    (hm : ∑ i, (p i : ℂ) • (τ i).matrix = (s : ℂ) • ρ.matrix) :
    s * formationNats ρ ≤ ∑ i, p i * (alice (τ i)).vonNeumann := by
  rcases hs.eq_or_lt with he | he
  · rw [← he,zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (alice (τ i)).vonNeumann_nonneg
  have hsum : ∑ i, p i = s := by
    have eq := congrArg Matrix.trace hm
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, DensityMatrix.normalized,
      mul_one, ← Complex.ofReal_sum] at eq
    exact Complex.ofReal_injective eq
  let e : Decomposition ρ :=
    { Label := I
      p := fun i => s⁻¹ * p i
      nonneg := fun i => mul_nonneg (inv_nonneg.mpr hs) (hp i)
      total := by rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ he.ne']
      state := τ
      pure := ht
      average := by
        apply DensityMatrix.ext
        simp only [DensityMatrix.mixture_matrix, Complex.ofReal_mul, ← smul_smul,
          ← Finset.smul_sum]
        rw [hm, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ he.ne',
          Complex.ofReal_one, one_smul] }
  refine (mul_le_mul_of_nonneg_left (formationNats_le e) hs).trans_eq ?_
  change s * (∑ i, s⁻¹ * p i * (alice (τ i)).vonNeumann) = _
  rw [Finset.mul_sum]
  simp only [← mul_assoc, mul_inv_cancel₀ he.ne', one_mul]

private theorem normalize_vector (ρ : DensityMatrix (A × B)) (v : A × B → ℂ) :
    ∃ (s : ℝ) (τ : DensityMatrix (A × B)), 0 ≤ s ∧ IsPure τ ∧
      (s : ℂ) • τ.matrix = Matrix.vecMulVec v (star v) := by
  let s := ∑ i, Complex.normSq (v i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rcases hs.eq_or_lt with hz | h
  · obtain ⟨τ,hτ,_⟩ := blank ρ
    have hv : v = 0 := by
      funext i
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Complex.normSq_nonneg (v j))).mp hz.symm i (Finset.mem_univ _))
    exact ⟨0,τ,le_rfl,hτ,by simp [hv]⟩
  let r := Real.sqrt s⁻¹
  let w := (r : ℂ) • v
  have hr : r * r = s⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hs)
  have hw : ∑ i, Complex.normSq (w i) = 1 := by
    simp only [w, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      hr, ← Finset.mul_sum]
    exact inv_mul_cancel₀ h.ne'
  refine ⟨s,pureState w hw,hs,⟨_,rfl⟩,?_⟩
  have ht : (s:ℂ) * r * r = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, hr, mul_inv_cancel₀ h.ne',
      Complex.ofReal_one]
  ext i j
  simp only [pureState, w, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  linear_combination (v i * (starRingEnd ℂ) (v j)) * ht

private theorem split_pure (ρ : DensityMatrix (A × B))
    {σ : DensityMatrix ((F × A) × B)} (hs : IsPure σ) :
    ∃ (p : F → ℝ) (τ : F → DensityMatrix (A × B)), (∀ i, 0 ≤ p i) ∧
      (∀ i, IsPure (τ i)) ∧ (∀ i a b c d,
        (p i : ℂ) * (τ i).matrix (a,b) (c,d) = σ.matrix ((i,a),b) ((i,c),d)) ∧
      ∑ i, p i * (alice (τ i)).vonNeumann ≤ (alice σ).vonNeumann := by
  obtain ⟨v,hv⟩ := hs
  choose p τ h using fun i : F => normalize_vector ρ (fun j => v ((i,j.1),j.2))
  have hp (i) := (h i).1
  have ht (i) := (h i).2.1
  have he (i : F) (a : A) (b : B) (c : A) (d : B) :
      (p i : ℂ) * (τ i).matrix (a,b) (c,d) = σ.matrix ((i,a),b) ((i,c),d) := by
    rw [hv]
    exact congrArg (fun M : Matrix (A × B) (A × B) ℂ => M (a,b) (c,d)) (h i).2.2
  refine ⟨p,τ,hp,ht,he,?_⟩
  have hm : ∑ i, (p i : ℂ) • (alice (flipState (τ i))).matrix =
      (alice (flipState σ)).matrix := by
    ext b d
    simp only [alice, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      flipState, DensityMatrix.reindex, Matrix.reindex_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Fintype.sum_prod_type, smul_eq_mul, Finset.mul_sum, he]
    rfl
  have ht' : ∑ i, p i = 1 := by
    have eq := congrArg Matrix.trace hm
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, DensityMatrix.normalized,
      mul_one, ← Complex.ofReal_sum] at eq
    exact_mod_cast eq
  simp_rw [(pure_flip (ht _)).2, (pure_flip (ρ := σ) ⟨v,hv⟩).2]
  exact densityMatrix_entropy_concave _ (fun i => alice (flipState (τ i))) p hp ht' hm.symm

theorem local_lower (σ : DensityMatrix ((F × A) × B)) (p : F → ℝ) (hp : ∀ i, 0 ≤ p i)
    (τ : F → DensityMatrix (A × B))
    (he : ∀ i a b c d, σ.matrix ((i,a),b) ((i,c),d) = (p i : ℂ) * (τ i).matrix (a,b) (c,d)) :
    ∑ i, p i * formation (τ i) ≤ formation σ := by
  have hne : Nonempty F := by
    obtain ⟨⟨⟨f,_⟩,_⟩⟩ := Fintype.card_pos_iff.mp
      ((rank_pos σ).trans_le (Matrix.rank_le_card_width _))
    exact ⟨f⟩
  simp only [formation, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  apply le_formationNats
  intro e
  choose q ψ h using fun j => split_pure (τ (Classical.choice hne)) (e.pure j)
  calc
    _ ≤ ∑ i, ∑ j, (e.p j * q j i) * (alice (ψ j i)).vonNeumann := by
      apply Finset.sum_le_sum
      intro i _
      apply scaled_roof _ _ (hp i) _ (fun j => mul_nonneg (e.nonneg j) ((h j).1 i)) _
        (fun j => (h j).2.1 i)
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.ofReal_mul, smul_eq_mul,
        mul_assoc, fun j => (h j).2.2.1 i a b c d, ← he]
      conv => rhs; rw [← e.average]
      simp only [DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ ≤ e.mean := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h j).2.2.2 (e.nonneg _)

/-- Tracing out a local register cannot increase the entanglement of formation. -/
theorem trace_local (σ : DensityMatrix ((F × A) × B)) (ρ : DensityMatrix (A × B))
    (he : ∀ a b c d, ∑ i, σ.matrix ((i,a),b) ((i,c),d) = ρ.matrix (a,b) (c,d)) :
    formation ρ ≤ formation σ := by
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  apply le_formationNats
  intro e
  choose q ψ h using fun j => split_pure ρ (e.pure j)
  have hs := scaled_roof ρ 1 zero_le_one (fun i : e.Label × F => e.p i.1 * q i.1 i.2)
    (fun i => mul_nonneg (e.nonneg _) ((h _).1 _)) (fun i => ψ i.1 i.2)
    (fun i => (h _).2.1 _) (by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [Complex.ofReal_one, one_mul, Matrix.sum_apply, Matrix.smul_apply,
        Fintype.sum_prod_type, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← he,
        fun j i => (h j).2.2.1 i a b c d]
      conv => rhs; rw [← e.average]
      simp only [DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm])
  rw [one_mul, Fintype.sum_prod_type] at hs
  refine hs.trans (Finset.sum_le_sum ?_)
  intro j _
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h j).2.2.2 (e.nonneg _)

theorem flip_formation_le (ρ : DensityMatrix (A × B)) :
    formation (flipState ρ) ≤ formation ρ := by
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  apply le_formationNats
  intro e
  let d : Decomposition (flipState ρ) :=
    { Label := e.Label
      p := e.p
      nonneg := e.nonneg
      total := e.total
      state := fun i => flipState (e.state i)
      pure := fun i => (pure_flip (e.pure i)).1
      average := by
        apply DensityMatrix.ext
        ext i j
        conv => rhs; rw [← e.average]
        simp only [DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply, flipState,
          DensityMatrix.reindex, Matrix.reindex_apply, Matrix.submatrix_apply] }
  refine (formationNats_le d).trans_eq ?_
  change (∑ i, e.p i * (alice (flipState (e.state i))).vonNeumann) = e.mean
  simp only [Decomposition.mean, fun i => (pure_flip (e.pure i)).2]

theorem flip_formation (ρ : DensityMatrix (A × B)) :
    formation (flipState ρ) = formation ρ := by
  apply le_antisymm (flip_formation_le _)
  have he : flipState (flipState ρ) = ρ := by apply DensityMatrix.ext; rfl
  simpa only [he] using flip_formation_le (flipState ρ)

theorem formation_discard (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    formation σ ≤ formation (joint ρ σ) := by
  let τ : DensityMatrix (C × (B × D)) :=
    { matrix := ∑ a, (joint ρ σ).matrix.submatrix (fun i => ((a,i.1),i.2)) (fun i => ((a,i.1),i.2))
      positive := Matrix.posSemidef_sum _ fun a _ => (joint ρ σ).positive.submatrix _
      normalized := by
        have h := (joint ρ σ).normalized
        rw [Matrix.trace_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
          Fintype.sum_prod_type] at h ⊢
        exact h }
  have h₁ : formation τ ≤ formation (joint ρ σ) := by
    apply trace_local
    intro i j k l
    simp only [τ, Matrix.sum_apply, Matrix.submatrix_apply]
  refine le_trans ?_ h₁
  rw [← flip_formation σ, ← flip_formation τ]
  apply trace_local
  intro i j k l
  change ∑ b, τ.matrix (j,(b,i)) (l,(b,k)) = σ.matrix (j,i) (l,k)
  simp only [τ, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  change ∑ a, ∑ b, ρ.matrix (a,b) (a,b) * σ.matrix (j,i) (l,k) = _
  rw [← Fintype.sum_prod_type (fun p : A × B => ρ.matrix p p * σ.matrix (j,i) (l,k)),
    ← Finset.sum_mul, show ∑ a, ρ.matrix a a = 1 from ρ.normalized, one_mul]

end EntanglementCost
end
end

/- EntanglementCost.Powers -/
section
/-!
# The limit in equation (1)

The subadditive sequence is the convex roof on actual tensor powers.
Changing the parentheses of a tensor product only permutes local bases.
-/

noncomputable section
namespace EntanglementCost

open Nonadditivity Entropy Filter
open scoped Matrix ComplexOrder Topology

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {ρ : DensityMatrix (A × B)} {σ : DensityMatrix (C × D)}

theorem joint_apply (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D))
    (a a' : A) (b b' : B) (c c' : C) (d d' : D) :
    (joint ρ σ).matrix ((a,c),(b,d)) ((a',c'),(b',d')) =
      ρ.matrix (a,b) (a',b') * σ.matrix (c,d) (c',d') := rfl

theorem IsPure.joint_of (h : IsPure ρ) (k : IsPure σ) : IsPure (joint ρ σ) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := k
  refine ⟨fun i => v (i.1.1,i.2.1) * w (i.1.2,i.2.2), ?_⟩
  ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
  simp only [joint_apply, hv, hw, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  ring

def Decomposition.prod (e : Decomposition ρ) (f : Decomposition σ) :
    Decomposition (joint ρ σ) where
  Label := e.Label × f.Label
  p i := e.p i.1 * f.p i.2
  nonneg i := mul_nonneg (e.nonneg _) (f.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, f.total, mul_one, e.total]
  state i := joint (e.state i.1) (f.state i.2)
  pure i := (e.pure _).joint_of (f.pure _)
  average := by
    apply DensityMatrix.ext
    ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
    conv => rhs; rw [joint_apply, ← e.average, ← f.average]
    simp only [DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, joint_apply, Complex.ofReal_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem Decomposition.mean_prod (e : Decomposition ρ) (f : Decomposition σ) :
    (e.prod f).mean = e.mean + f.mean := by
  change (∑ i : e.Label × f.Label, e.p i.1 * f.p i.2 *
    (alice (joint (e.state i.1) (f.state i.2))).vonNeumann) = _
  rw [Fintype.sum_prod_type]
  simp only [mean, alice_joint, DensityMatrix.tensor_entropy]
  simp_rw [show ∀ (p q x y : ℝ), p*q*(x+y) = (p*x)*q + p*(q*y) by intros; ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    f.total, e.total, mul_one, one_mul]

theorem formation_joint (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    formation (joint ρ σ) ≤ formation ρ + formation σ := by
  unfold formation
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  apply sub_le_iff_le_add.mp
  apply le_formationNats
  intro e
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_formationNats
  intro f
  rw [sub_le_iff_le_add', ← Decomposition.mean_prod]
  exact formationNats_le _

theorem alice_relabel (ρ : DensityMatrix (A × B)) (u : A ≃ C) (v : B ≃ D) :
    alice (ρ.reindex (u.prodCongr v)) = (alice ρ).reindex u := by
  apply DensityMatrix.ext
  ext a b
  simp only [alice, DensityMatrix.reindex, Matrix.reindex_apply, Matrix.sum_apply,
    Matrix.submatrix_apply]
  exact v.symm.sum_comp fun j => ρ.matrix (u.symm a,j) (u.symm b,j)

def Decomposition.relabel (e : Decomposition ρ) (u : A ≃ C) (v : B ≃ D) :
    Decomposition (ρ.reindex (u.prodCongr v)) where
  Label := e.Label
  p := e.p
  nonneg := e.nonneg
  total := e.total
  state i := (e.state i).reindex (u.prodCongr v)
  pure i := by
    obtain ⟨w, hw⟩ := e.pure i
    refine ⟨w ∘ (u.prodCongr v).symm, ?_⟩
    change Matrix.reindex _ _ (e.state i).matrix = _
    rw [hw]
    rfl
  average := by
    apply DensityMatrix.ext
    ext a b
    conv => rhs; rw [← e.average]
    simp only [DensityMatrix.reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply]

/-- Local changes of basis labels, with the same change on both matrix indices. -/
def Relates (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) : Prop :=
  ∃ u : A ≃ C, ∃ v : B ≃ D, ∀ a b a' b',
    σ.matrix (u a,v b) (u a',v b') = ρ.matrix (a,b) (a',b')

theorem Relates.symm (h : Relates ρ σ) : Relates σ ρ := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨u.symm,v.symm,fun a b a' b' => ?_⟩
  simpa using (h (u.symm a) (v.symm b) (u.symm a') (v.symm b')).symm

theorem Relates.le (h : Relates ρ σ) : formation σ ≤ formation ρ := by
  obtain ⟨u,v,h⟩ := h
  have eq : σ = ρ.reindex (u.prodCongr v) := by
    apply DensityMatrix.ext
    ext ⟨a,b⟩ ⟨a',b'⟩
    change _ = ρ.matrix (u.symm a,v.symm b) (u.symm a',v.symm b')
    simpa using h (u.symm a) (v.symm b) (u.symm a') (v.symm b')
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  apply le_formationNats
  intro e
  rw [eq]
  exact (formationNats_le (e.relabel u v)).trans_eq (by
    change (∑ i : e.Label, e.p i *
      (alice ((e.state i).reindex (u.prodCongr v))).vonNeumann) = e.mean
    simp only [Decomposition.mean, alice_relabel, DensityMatrix.reindex_entropy])

theorem Relates.formation_eq (h : Relates ρ σ) : formation ρ = formation σ :=
  le_antisymm h.symm.le h.le

theorem split_copies (ρ : DensityMatrix (A × B)) (m n : ℕ) :
    Relates (joint (copies ρ m) (copies ρ n)) (copies ρ (m+n+1)) := by
  induction n with
  | zero => exact ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨(Equiv.prodAssoc _ _ _).symm.trans (u.prodCongr (Equiv.refl _)),
      (Equiv.prodAssoc _ _ _).symm.trans (v.prodCongr (Equiv.refl _)), ?_⟩
    rintro ⟨a,c,e⟩ ⟨b,d,f⟩ ⟨a',c',e'⟩ ⟨b',d',f'⟩
    change (copies ρ (m+n+1)).matrix (u (a,c),v (b,d)) (u (a',c'),v (b',d')) *
      ρ.matrix (e,f) (e',f') = (copies ρ m).matrix (a,b) (a',b') *
        ((copies ρ n).matrix (c,d) (c',d') * ρ.matrix (e,f) (e',f'))
    rw [h, joint_apply, mul_assoc]

private def block (ρ : DensityMatrix (A × B)) : ℕ → ℝ
  | 0 => 0
  | n+1 => formation (copies ρ n)

private theorem block_subadditive (ρ : DensityMatrix (A × B)) : Subadditive (block ρ) := by
  rintro (_ | m) (_ | n)
  · simp [block]
  · rw [Nat.zero_add, block, zero_add]
  · simp [block]
  rw [Nat.succ_add, block, block, block]
  exact (split_copies ρ m n).le.trans (formation_joint _ _)

/-- Equation (1), using the positive lengths 1, 2, 3, ... . -/
theorem cost_limit (ρ : DensityMatrix (A × B)) :
    Tendsto (fun n : ℕ => formation (copies ρ n) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 (cost ρ)) := by
  have hs := block_subadditive ρ
  have hb : BddBelow (Set.range fun n => block ρ n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_ | n, rfl⟩
    · simp
    · exact div_nonneg (formation_nonneg _) (Nat.cast_nonneg _)
  have ht : Tendsto (fun n : ℕ => formation (copies ρ n) / ((n+1 : ℕ) : ℝ))
      atTop (𝓝 hs.lim) := (hs.tendsto_lim hb).comp (tendsto_add_atTop_nat 1)
  have he : hs.lim = cost ρ := by
    refine le_antisymm (le_cost fun n => ?_) (ge_of_tendsto' ht (cost_le_block ρ))
    exact hs.lim_le_div hb (n := n+1) (by omega)
  rwa [he] at ht

end EntanglementCost
end
end

/- EntanglementCost.Products -/
section
/-!
# Regrouping bipartite products

The quotient forgets only the labels on the two local bases. Addition
means tensor product and a natural multiple means repeated tensor product.
This lets us count branch strings without casts between Hilbert spaces.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels Filter
open scoped Topology

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def bundle (ρ : DensityMatrix (A × B)) : PairState := ⟨A,B,ρ⟩

private def localLabels : Setoid PairState where
  r x y := Relates x.state y.state
  iseqv := {
    refl := fun x => ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ _ => rfl⟩
    symm := fun h => Relates.symm h
    trans := by
      rintro x y z ⟨u,v,h⟩ ⟨s,t,k⟩
      exact ⟨u.trans s,v.trans t,fun a b a' b' => (k _ _ _ _).trans (h a b a' b')⟩ }

def ProductState := Quotient localLabels

def pack (ρ : DensityMatrix (A × B)) : ProductState :=
  Quotient.mk localLabels (bundle ρ)

theorem pack_eq {ρ : DensityMatrix (A × B)} {σ : DensityMatrix (C × D)} (h : Relates ρ σ) :
    pack ρ = pack σ := Quotient.sound (s := localLabels) h

namespace ProductState

def entropy : ProductState → ℝ :=
  Quotient.lift (s := localLabels) (fun x => formation x.state)
    (fun _ _ h => Relates.formation_eq h)

private def tensor : ProductState → ProductState → ProductState :=
  Quotient.lift₂ (s₁ := localLabels) (s₂ := localLabels)
    (fun x y => pack (joint x.state y.state)) (by
      rintro x y z w ⟨u,v,h⟩ ⟨s,t,k⟩
      apply pack_eq (ρ := joint x.state y.state) (σ := joint z.state w.state)
      refine ⟨u.prodCongr s,v.prodCongr t,?_⟩
      rintro ⟨a,c⟩ ⟨b,d⟩ ⟨a',c'⟩ ⟨b',d'⟩
      exact congrArg₂ (· * ·) (h a b a' b') (k c d c' d'))

private def trivialState : DensityMatrix (Unit × Unit) := pureState (fun _ => 1) (by simp)

instance : Add ProductState := ⟨tensor⟩
instance : Zero ProductState := ⟨pack trivialState⟩

private theorem swap (x y : ProductState) : x + y = y + x := by
  refine Quotient.inductionOn₂ (s₁ := localLabels) (s₂ := localLabels) x y ?_
  intro a b
  apply pack_eq (ρ := joint a.state b.state) (σ := joint b.state a.state)
  refine ⟨Equiv.prodComm _ _,Equiv.prodComm _ _,?_⟩
  rintro ⟨_,_⟩ ⟨_,_⟩ ⟨_,_⟩ ⟨_,_⟩
  exact mul_comm _ _

private theorem trivial_right (x : ProductState) : x + 0 = x := by
  refine Quotient.inductionOn (s := localLabels) x ?_
  intro a
  apply pack_eq (ρ := joint a.state trivialState) (σ := a.state)
  refine ⟨Equiv.prodPUnit _, Equiv.prodPUnit _, ?_⟩
  rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ ⟨k,⟨⟩⟩ ⟨l,⟨⟩⟩
  change a.state.matrix (i,j) (k,l) = a.state.matrix (i,j) (k,l) * (1 * star (1 : ℂ))
  simp

instance : AddCommMonoid ProductState where
  add_assoc x y z := by
    refine Quotient.inductionOn (s := localLabels) x ?_
    intro a
    refine Quotient.inductionOn (s := localLabels) y ?_
    intro b
    refine Quotient.inductionOn (s := localLabels) z ?_
    intro c
    apply pack_eq (ρ := joint (joint a.state b.state) c.state)
      (σ := joint a.state (joint b.state c.state))
    refine ⟨Equiv.prodAssoc _ _ _, Equiv.prodAssoc _ _ _, ?_⟩
    rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
    exact (mul_assoc _ _ _).symm
  zero_add x := (swap 0 x).trans (trivial_right x)
  add_zero := trivial_right
  add_comm := swap
  nsmul := nsmulRec

theorem subadd (x y : ProductState) : entropy (x+y) ≤ entropy x + entropy y := by
  refine Quotient.inductionOn₂ (s₁ := localLabels) (s₂ := localLabels) x y ?_
  exact fun a b => formation_joint a.state b.state

theorem nonneg (x : ProductState) : 0 ≤ entropy x := by
  refine Quotient.inductionOn (s := localLabels) x ?_
  exact fun a => formation_nonneg a.state

theorem entropy_pack (ρ : DensityMatrix (A × B)) : entropy (pack ρ) = formation ρ := rfl

theorem pack_joint (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    pack (joint ρ σ) = pack ρ + pack σ := rfl

theorem pack_copies (ρ : DensityMatrix (A × B)) (n : ℕ) :
    pack (copies ρ n) = (n+1) • pack ρ := by
  induction n with
  | zero => rw [one_nsmul]; rfl
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    rfl

theorem rate (ρ : DensityMatrix (A × B)) :
    Tendsto (fun n : ℕ => entropy ((n+1) • pack ρ) / ((n+1 : ℕ) : ℝ))
      atTop (𝓝 (cost ρ)) := by
  simp only [← pack_copies, entropy_pack]
  exact cost_limit ρ

end ProductState

open ProductState in
theorem cost_joint (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    cost (joint ρ σ) ≤ cost ρ + cost σ := by
  refine le_of_tendsto_of_tendsto' (rate (joint ρ σ)) ((rate ρ).add (rate σ)) ?_
  intro n
  simp only [pack_joint, smul_add, ← add_div]
  exact div_le_div_of_nonneg_right (subadd _ _) (Nat.cast_nonneg _)

end EntanglementCost
end
end

/- EntanglementCost.Fair -/
section
/-!
# Pairing two branches of a fair mixture

We prove the upper estimate needed for the measurement gap directly.
With n coins still unread and imbalance d, the mean final absolute
imbalance is at most √(d²+n). Induction proves the estimate without
enumerating the strings or introducing a binomial random variable.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels Real

namespace ProductState

theorem entropy_zero : entropy 0 = 0 := by
  let τ : DensityMatrix (Unit × Unit) := pureState (fun _ => 1) (by simp)
  apply le_antisymm _ (nonneg _)
  have h := formation_le_of_rank (spectral τ) (d := 1)
    (fun i => (Matrix.rank_le_card_width _).trans (by simp))
  simpa only [Nat.cast_one, Scalar.log2, Real.log_one, zero_div] using! h

theorem many (x : ProductState) (n : ℕ) : entropy (n • x) ≤ n * entropy x := by
  induction n with
  | zero => simp [entropy_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (subadd _ _).trans (add_le_add_left ih _)

private theorem residual (x y : ProductState) (i j : ℕ) (h : j ≤ i) :
    entropy (i • x + j • y) ≤ (i + (j : ℝ)) * entropy (x+y) / 2 +
      max (entropy x) (entropy y) * |(i : ℝ)-j| := by
  have eq : i • x + j • y = j • (x+y) + (i-j) • x := by
    rw [smul_add, add_right_comm, ← add_nsmul, Nat.add_sub_of_le h]
  rw [eq, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  refine (subadd _ _).trans ((add_le_add (many _ _) (many _ _)).trans ?_)
  rw [Nat.cast_sub h]
  have d : 0 ≤ (i : ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr h)
  linarith only [mul_nonneg d (nonneg (x+y)), mul_le_mul_of_nonneg_left
    (le_max_left (entropy x) (entropy y)) d]

private theorem walk (d n : ℝ) (hn : 0 ≤ n) :
    √((d+1)^2+n) + √((d-1)^2+n) ≤ 2*√(d^2+(n+1)) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  nlinarith only [sq_nonneg (√((d+1)^2+n) - √((d-1)^2+n)),
    Real.sq_sqrt (show 0 ≤ (d+1)^2+n by positivity),
    Real.sq_sqrt (show 0 ≤ (d-1)^2+n by positivity),
    Real.sq_sqrt (show 0 ≤ d^2+(n+1) by positivity)]

theorem pairing (z x y : ProductState)
    (mix : ∀ w, entropy (z+w) ≤ (entropy (x+w) + entropy (y+w))/2)
    (n i j : ℕ) :
    entropy (n • z + i • x + j • y) ≤
      ((n : ℝ)+i+j)*entropy (x+y)/2 +
        max (entropy x) (entropy y) * √(((i : ℝ)-j)^2+n) := by
  induction n generalizing i j with
  | zero =>
    simp only [zero_smul, zero_add, Nat.cast_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total j i with h | h
    · exact residual x y i j h
    · simpa only [add_comm (j : ℝ) i, add_comm (j • y) (i • x), add_comm y x,
        max_comm (entropy y) (entropy x), abs_sub_comm (j : ℝ) i] using residual y x j i h
  | succ n ih =>
    have h₀ := ih (i+1) j
    have h₁ := ih i (j+1)
    rw [succ_nsmul, show n • z + (i • x + x) + j • y =
      x + (n • z + i • x + j • y) by ac_rfl, Nat.cast_add, Nat.cast_one,
      show (i : ℝ)+1-j = (i-j:ℝ)+1 by ring] at h₀
    rw [succ_nsmul, show n • z + i • x + (j • y + y) =
      y + (n • z + i • x + j • y) by ac_rfl, Nat.cast_add, Nat.cast_one,
      show (i : ℝ)-(j+1:ℝ) = (i-j:ℝ)-1 by ring] at h₁
    rw [succ_nsmul, show n • z + z + i • x + j • y =
      z + (n • z + i • x + j • y) by ac_rfl, Nat.cast_succ]
    refine (mix _).trans ?_
    have hm : 0 ≤ max (entropy x) (entropy y) := (nonneg x).trans (le_max_left _ _)
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left (walk ((i:ℝ)-j) n (Nat.cast_nonneg _)) hm]

end ProductState

open ProductState

/-- Upper bound with one copy of each branch paired together. -/
theorem fair_upper {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Ω : DensityMatrix (A × B)) (x y : ProductState)
    (mix : ∀ w, entropy (pack Ω+w) ≤ (entropy (x+w) + entropy (y+w))/2) :
    cost Ω ≤ entropy (x+y) / 2 := by
  by_contra! bad
  let d := cost Ω - entropy (x+y)/2
  let M := max (entropy x) (entropy y)
  have hd : 0 < d := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_nat_gt ((M/d)^2)
  let k := ((n+1 : ℕ) : ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hlt : M/d < √k := by
    have h : (M/d)^2 < k := hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    exact (le_abs_self _).trans_lt (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h)
  have hh : M*√k < k*d := by
    have a := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hlt) (Real.sqrt_pos.mpr hk)
    rwa [mul_right_comm (√k) d, ← sq, Real.sq_sqrt hk.le] at a
  have upper := pairing (pack Ω) x y mix (n+1) 0 0
  simp only [zero_smul, add_zero, Nat.cast_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, ← pack_copies, entropy_pack] at upper
  have hl := (le_div_iff₀ hk).mp (cost_le_block Ω n)
  change formation (copies Ω n) ≤ k * entropy (x+y)/2 + M*√k at upper
  unfold d at hh
  linarith only [hl, upper, hh]

end EntanglementCost
end
end

/- EntanglementCost.Mixture -/
section
/-! Convexity of the roof and a bound on the cost of the fair flag. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels
open scoped Matrix ComplexOrder

variable {A B C D I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {ρ σ : DensityMatrix (A × B)}

theorem half_entry (ρ σ : DensityMatrix I) (i j : I) :
    (half ρ σ).matrix i j = (ρ.matrix i j + σ.matrix i j) / 2 := by
  simp only [half, DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply,
    Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem joint_half (ρ σ : DensityMatrix (A × B)) (τ : DensityMatrix (C × D)) :
    joint (half ρ σ) τ = half (joint ρ τ) (joint σ τ) := by
  apply DensityMatrix.ext
  ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
  rw [joint_apply, half_entry, half_entry, joint_apply, joint_apply]
  ring

def Decomposition.halfMix (e : Decomposition ρ) (f : Decomposition σ) :
    Decomposition (half ρ σ) where
  Label := e.Label ⊕ f.Label
  p := Sum.elim (fun i => e.p i / 2) (fun j => f.p j / 2)
  nonneg := by
    rintro (i | j)
    · exact div_nonneg (e.nonneg _) (by norm_num)
    · exact div_nonneg (f.nonneg _) (by norm_num)
  total := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div, e.total, f.total]
    norm_num
  state := Sum.elim e.state f.state
  pure := by
    rintro (i | j)
    · exact e.pure i
    · exact f.pure j
  average := by
    apply DensityMatrix.ext
    ext i j
    rw [half_entry]
    conv => rhs; rw [← e.average, ← f.average]
    simp only [DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, div_mul_eq_mul_div, ← Finset.sum_div, add_div]

theorem formation_half (ρ σ : DensityMatrix (A × B)) :
    formation (half ρ σ) ≤ (formation ρ + formation σ)/2 := by
  unfold formation
  rw [← add_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← sub_le_iff_le_add]
  apply le_formationNats
  intro e
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_formationNats
  intro f
  rw [sub_le_iff_le_add', ← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (formationNats_le (e.halfMix f)).trans_eq ?_
  change (∑ i : e.Label ⊕ f.Label,
    Sum.elim (fun i => e.p i / 2) (fun j => f.p j / 2) i *
    (alice (Sum.elim e.state f.state i)).vonNeumann) = _
  rw [Fintype.sum_sum_type]
  simp only [Decomposition.mean, Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div,
    ← Finset.sum_div, add_div]

theorem tag_zero (b : Bool) : formation (tag b) = 0 := by
  have h := formation_le_of_rank (spectral (tag b)) (d := 1) (fun j => by
    obtain ⟨v,hv⟩ := (spectral (tag b)).pure j
    rw [rank_coefficients hv]
    exact (Matrix.rank_le_card_width _).trans (by simp))
  apply le_antisymm _ (formation_nonneg _)
  simpa only [Nat.cast_one, Scalar.log2, Real.log_one, zero_div] using! h

open ProductState in
theorem flag_formation (ρ σ : DensityMatrix (A × B)) (w : ProductState) :
    entropy (pack (flagged ρ σ)+w) ≤
      (entropy (pack ρ+w) + entropy (pack σ+w))/2 := by
  obtain ⟨τ, he⟩ := Quotient.exists_rep w
  change pack τ.state = w at he
  rw [← he]
  rw [← pack_joint, entropy_pack, flagged, joint_half]
  refine (formation_half _ _).trans (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num))
  · rw [← entropy_pack, pack_joint, pack_joint, add_assoc]
    exact (subadd _ _).trans_eq (by rw [entropy_pack, tag_zero, zero_add])
  · rw [← entropy_pack, pack_joint, pack_joint, add_assoc]
    exact (subadd _ _).trans_eq (by rw [entropy_pack, tag_zero, zero_add])

/-- The fair flag costs at most half the joint entanglement of formation. -/
theorem flagged_upper (ρ σ : DensityMatrix (A × B)) :
    cost (flagged ρ σ) ≤ formation (joint ρ σ) / 2 :=
  fair_upper (flagged ρ σ) (pack ρ) (pack σ) (flag_formation ρ σ)

end EntanglementCost
end
end

/- EntanglementCost.Split -/
section
/-! One flag at a time, including an arbitrary spectator state. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ProductState Set
open scoped Matrix ComplexOrder

variable {A B C D I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {t : ℝ} {ρ σ : DensityMatrix (A × B)}

theorem bias_entry (ht : t ∈ Icc (0:ℝ) 1) (ρ σ : DensityMatrix I) (i j : I) :
    (binaryMix t ht ρ σ).matrix i j =
      ((1-t : ℝ) : ℂ) * ρ.matrix i j + (t : ℂ) * σ.matrix i j := by
  simp only [binaryMix, DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply,
    Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, smul_eq_mul, add_comm]

theorem flaggedAt_eq (ρ σ : DensityMatrix (A × B)) (ht : t ∈ Icc (0:ℝ) 1) :
    flaggedAt ρ σ t = binaryMix t ht (joint (tag false) ρ) (joint (tag true) σ) := by
  apply DensityMatrix.ext
  ext i j
  erw [flaggedAt, bias_entry, bias_entry, min_eq_right ht.2, max_eq_right ht.1]

theorem flaggedAt_half (ρ σ : DensityMatrix (A × B)) : flaggedAt ρ σ (1/2) = flagged ρ σ := by
  rw [flaggedAt_eq ρ σ (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) 1)]
  apply DensityMatrix.ext
  ext i j
  erw [bias_entry,flagged,half_entry]
  push_cast
  ring

private def joined (ht : t ∈ Icc (0:ℝ) 1) (e : Decomposition ρ) (f : Decomposition σ) :
    Decomposition (binaryMix t ht ρ σ) where
  Label := e.Label ⊕ f.Label
  p := Sum.elim (fun i => (1-t)*e.p i) (fun j => t*f.p j)
  nonneg := by
    rintro (i | j)
    · exact mul_nonneg (sub_nonneg.mpr ht.2) (e.nonneg _)
    · exact mul_nonneg ht.1 (f.nonneg _)
  total := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      e.total, f.total, mul_one, sub_add_cancel]
  state := Sum.elim e.state f.state
  pure := by
    rintro (i | j)
    · exact e.pure i
    · exact f.pure j
  average := by
    apply DensityMatrix.ext
    ext i j
    rw [bias_entry]
    conv => rhs; rw [← e.average, ← f.average]
    simp only [DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]

private theorem scale_roof {c k : ℝ} (hk : 0 ≤ k)
    (h : ∀ e : Decomposition ρ, c ≤ k*e.mean) : c ≤ k * formationNats ρ := by
  rcases hk.eq_or_lt with rfl | hk
  · simpa only [zero_mul] using h (spectral ρ)
  rw [mul_comm, ← div_le_iff₀ hk]
  exact le_formationNats fun e => (div_le_iff₀ hk).mpr (by rw [mul_comm]; exact h e)

theorem convex_roof (ht : t ∈ Icc (0:ℝ) 1) (ρ σ : DensityMatrix (A × B)) :
    formation (binaryMix t ht ρ σ) ≤ (1-t)*formation ρ + t*formation σ := by
  unfold formation
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  rw [← sub_le_iff_le_add]
  apply scale_roof (sub_nonneg.mpr ht.2)
  intro e
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply scale_roof ht.1
  intro f
  rw [sub_le_iff_le_add']
  refine (formationNats_le (joined ht e f)).trans_eq ?_
  change (∑ i : e.Label ⊕ f.Label,
    Sum.elim (fun i => (1-t)*e.p i) (fun j => t*f.p j) i *
    (alice (Sum.elim e.state f.state i)).vonNeumann) = _
  rw [Fintype.sum_sum_type]
  simp only [Decomposition.mean, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]

theorem ProductState.drop (x y : ProductState) : entropy y ≤ entropy (x+y) := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  obtain ⟨b,hb⟩ := Quotient.exists_rep y
  change pack a.state = x at ha
  change pack b.state = y at hb
  rw [← ha, ← hb]
  exact formation_discard a.state b.state

theorem split_flag (ρ σ : DensityMatrix (A × B)) (ht : t ∈ Icc (0:ℝ) 1)
    (w : ProductState) :
    entropy (pack (flaggedAt ρ σ t) + w) =
      (1-t)*entropy (pack ρ+w) + t*entropy (pack σ+w) := by
  obtain ⟨τ,hτ⟩ := Quotient.exists_rep w
  change pack τ.state = w at hτ
  rw [← hτ, ← pack_joint, entropy_pack, flaggedAt_eq ρ σ ht]
  let X := joint (tag false) ρ
  let Y := joint (tag true) σ
  apply le_antisymm
  · have eq : joint (binaryMix t ht X Y) τ.state =
        binaryMix t ht (joint X τ.state) (joint Y τ.state) := by
      apply DensityMatrix.ext
      ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
      rw [joint_apply, bias_entry, bias_entry, joint_apply X τ.state, joint_apply Y τ.state]
      ring
    rw [eq]
    refine (convex_roof ht _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left ?_ ht.1))
    · rw [← entropy_pack, pack_joint, show X = joint (tag false) ρ from rfl, pack_joint, add_assoc]
      exact (subadd _ _).trans_eq (by rw [entropy_pack, tag_zero, zero_add])
    · rw [← entropy_pack, pack_joint, show Y = joint (tag true) σ from rfl, pack_joint, add_assoc]
      exact (subadd _ _).trans_eq (by rw [entropy_pack, tag_zero, zero_add])
  · let u := Equiv.prodAssoc Bool A τ.A
    let v := (Equiv.punitProd B).prodCongr (Equiv.refl τ.B)
    let Z := joint (binaryMix t ht X Y) τ.state
    let W := Z.reindex (u.prodCongr v)
    have he : Relates Z W := by
      refine ⟨u,v,?_⟩
      intro a b c d
      change Z.matrix (u.symm (u a),v.symm (v b)) (u.symm (u c),v.symm (v d)) = _
      simp
    let p (i : Bool) := if i then t else 1-t
    let R (i : Bool) := joint (if i then σ else ρ) τ.state
    have hp (i : Bool) : 0 ≤ p i := by cases i; exact sub_nonneg.mpr ht.2; exact ht.1
    have hs := local_lower W p hp R (by
      rintro i ⟨a,c⟩ ⟨b,d⟩ ⟨a',c'⟩ ⟨b',d'⟩
      change (binaryMix t ht X Y).matrix ((i,a),((),b)) ((i,a'),((),b')) *
        τ.state.matrix (c,d) (c',d') = _
      rw [bias_entry]
      cases i <;> simp [p,R,X,Y,joint_apply,tag,Channels.pureState,Matrix.vecMulVec_apply,
        mul_assoc])
    rw [he.formation_eq]
    rw [Fintype.sum_bool] at hs
    rw [add_comm]
    exact hs

end EntanglementCost
end
end

/- EntanglementCost.FairIdentity -/
section
/-! The fair identity in Lemma 7. Pair a word with its bitwise complement
for the lower bound. For the upper bound, compare with an equal split
using the expected absolute imbalance. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ProductState Real Filter

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem split_fair (ρ σ : DensityMatrix (A × B)) (w : ProductState) :
    entropy (pack (flagged ρ σ) + w) =
      (entropy (pack ρ+w) + entropy (pack σ+w))/2 := by
  have h := split_flag ρ σ (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) w
  rw [flaggedAt_half] at h
  rw [h]
  ring

private theorem complementary (x y z : ProductState)
    (h : ∀ w, entropy (z+w) = (entropy (x+w)+entropy (y+w))/2)
    (n : ℕ) (u v : ProductState) :
    entropy (n • (x+y)+u+v) ≤ entropy (n • z+u)+entropy (n • z+v) := by
  induction n generalizing u v with
  | zero => simp only [zero_smul,zero_add]; exact subadd _ _
  | succ n ih =>
    have a := ih (x+u) (y+v)
    have b := ih (y+u) (x+v)
    have shift (x z u : ProductState) : x+(n • z+u) = n • z+(x+u) := by ac_rfl
    rw [succ_nsmul, succ_nsmul, add_right_comm _ z u, add_right_comm _ z v,
      add_comm _ z, add_comm (n • z + v) z,h,h,shift,shift,shift,shift]
    rw [show n • (x+y)+(x+u)+(y+v) = n • (x+y)+(x+y)+u+v by ac_rfl] at a
    rw [show n • (x+y)+(y+u)+(x+v) = n • (x+y)+(x+y)+u+v by ac_rfl] at b
    linarith only [a,b]

private theorem replace_le (x y : ProductState) (i j k : ℕ) (hj : j ≤ k) (hk : k ≤ i) :
    entropy (i • x + j • y) ≤ entropy (k • (x+y)) +
      max (entropy x) (entropy y)*|(i:ℝ)-j| := by
  have h : entropy (k • x + j • y) ≤ entropy (k • (x+y)) := by
    have ht := ProductState.drop ((k-j) • y) (k • x+j • y)
    rwa [add_left_comm, ← add_nsmul, Nat.sub_add_cancel hj, ← smul_add] at ht
  have e : i • x+j • y = (i-k) • x + (k • x+j • y) := by
    rw [← add_assoc, ← add_nsmul, Nat.sub_add_cancel hk]
  rw [e]
  refine (subadd _ _).trans ((add_le_add (many _ _) h).trans ?_)
  rw [Nat.cast_sub hk, add_comm _ (entropy _), abs_of_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (hj.trans hk))), mul_comm ((i:ℝ)-k) _]
  exact add_le_add_right (mul_le_mul (le_max_left _ _)
    (by linarith only [show (j:ℝ) ≤ k from Nat.cast_le.mpr hj] : (i:ℝ) - k ≤ (i:ℝ) - j) (sub_nonneg.mpr (Nat.cast_le.mpr hk))
    ((nonneg _).trans (le_max_left _ _))) _

private theorem compare_split (x y z : ProductState)
    (h : ∀ w, entropy (z+w) = (entropy (x+w)+entropy (y+w))/2)
    (k m i j : ℕ) (hs : m+i+j=2*k) :
    entropy (m • z + i • x + j • y) ≤ entropy (k • (x+y)) +
      max (entropy x) (entropy y) * √(((i:ℝ)-j)^2+m) := by
  induction m generalizing i j with
  | zero =>
    simp only [zero_smul, zero_add, Nat.cast_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total j i with hij | hij
    · exact replace_le x y i j k (by omega) (by omega)
    · simpa only [add_comm (j • y) (i • x), add_comm y x, max_comm (entropy y) (entropy x),
        abs_sub_comm (j:ℝ) i] using replace_le y x j i k (by omega) (by omega)
  | succ m ih =>
    have a := ih (i+1) j (by omega)
    have b := ih i (j+1) (by omega)
    rw [succ_nsmul, show m • z + (i • x + x) + j • y =
      x + (m • z + i • x + j • y) by ac_rfl, Nat.cast_add, Nat.cast_one,
      show (i : ℝ)+1-j = (i-j:ℝ)+1 by ring] at a
    rw [succ_nsmul, show m • z + i • x + (j • y + y) =
      y + (m • z + i • x + j • y) by ac_rfl, Nat.cast_add, Nat.cast_one,
      show (i : ℝ)-(j+1:ℝ) = (i-j:ℝ)-1 by ring] at b
    rw [succ_nsmul, show m • z + z + i • x + j • y =
      z + (m • z + i • x + j • y) by ac_rfl, Nat.cast_succ, h]
    have hm : 0 ≤ max (entropy x) (entropy y) := (nonneg x).trans (le_max_left _ _)
    let d := (i:ℝ)-j
    have hsqrt : √((d+1)^2+m) + √((d-1)^2+m) ≤ 2*√(d^2+(m+1:ℝ)) := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      nlinarith only [sq_nonneg (√((d+1)^2+m) - √((d-1)^2+m)),
        Real.sq_sqrt (show 0 ≤ (d+1)^2+(m:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (d-1)^2+(m:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ d^2+(m+1:ℝ) by positivity)]
    unfold d at hsqrt
    linarith only [a,b,mul_le_mul_of_nonneg_left hsqrt hm]

/-- The ordinary-cost equality of Lemma 7. -/
theorem fair_identity (ρ σ : DensityMatrix (A × B)) :
    cost (flagged ρ σ) = cost (joint ρ σ)/2 := by
  let Ω := flagged ρ σ
  let M := max (formation ρ) (formation σ)
  have hl (n : ℕ) := complementary (pack ρ) (pack σ) (pack Ω) (split_fair ρ σ) (n+1) 0 0
  have hu (n : ℕ) := compare_split (pack ρ) (pack σ) (pack Ω) (split_fair ρ σ)
    (n+1) (2*(n+1)) 0 0 (by omega)
  apply le_antisymm
  · have hlim : Tendsto (fun n : ℕ => M*√(2:ℝ)/√((n+1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have ht := (cost_limit (joint ρ σ)).add hlim
    rw [add_zero] at ht
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply ge_of_tendsto' ht
    intro n
    have h := hu n
    have he : 2*(n+1) = (2*n+1)+1 := by omega
    simp only [zero_smul, add_zero, Nat.cast_zero, sub_zero, zero_pow (by decide : 2≠0),
      zero_add, ← pack_joint, he, ← pack_copies, entropy_pack] at h
    have hn : ((2*n+1+1:ℕ):ℝ) = 2*((n+1:ℕ):ℝ) := by push_cast; ring
    have l := cost_le_block Ω (2*n+1)
    rw [hn,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
    rw [hn] at l
    let r := ((n+1:ℕ):ℝ)
    have hr : 0 < r := by unfold r; positivity
    change cost Ω*2 ≤ formation (copies (joint ρ σ) n)/r + M*√2/√r
    rw [show M*√2/√r = M*(√2*√r)/r by
      field_simp; rw [Real.sq_sqrt hr.le], ← add_div, le_div_iff₀ hr]
    exact (show cost Ω * 2 * r ≤ formation (copies Ω (2*n+1)) by
      rw [mul_assoc]; exact (le_div_iff₀ (mul_pos (by norm_num) hr)).mp l).trans h
  · have ht := (cost_limit Ω).add (cost_limit Ω)
    have he : cost (joint ρ σ) ≤ cost Ω + cost Ω := by
      refine le_of_tendsto_of_tendsto' (cost_limit (joint ρ σ)) ht ?_
      intro n
      have h := hl n
      simp only [add_zero, ← pack_joint, ← pack_copies, entropy_pack] at h
      rw [← add_div]
      exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
    change cost (joint ρ σ)/2 ≤ cost Ω
    linarith only [he]

end EntanglementCost
end
end

/- EntanglementCost.Padding -/
section
/-!
# Pure ancillary states

A positive-weight member of a decomposition of ρ ⊗ ψ, with ψ pure,
belongs to the range of the isometry v ↦ v ⊗ ψ. Pulling back along
that isometry gives a pure decomposition of ρ with the same weights.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels Filter
open scoped Matrix ComplexOrder Topology

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {ρ : DensityMatrix (A × B)} {ψ : DensityMatrix (C × D)}

theorem formation_pure_le (h : IsPure ψ) :
    formationNats ψ ≤ (alice ψ).vonNeumann := by
  let e : Decomposition ψ :=
    { Label := Unit
      p := fun _ => 1
      nonneg := fun _ => le_rfl.trans zero_le_one
      total := by simp
      state := fun _ => ψ
      pure := fun _ => h
      average := by
        apply DensityMatrix.ext
        simp [DensityMatrix.mixture_matrix] }
  exact (formationNats_le e).trans_eq (by simp [Decomposition.mean, e])

private theorem pure_embedding (h : IsPure ψ) :
    ∃ V : Matrix ((A × C) × (B × D)) (A × B) ℂ, Vᴴ * V = 1 ∧
      ∀ τ : DensityMatrix (A × B), (joint τ ψ).matrix = V * τ.matrix * Vᴴ := by
  obtain ⟨v,hv⟩ := h
  let V : Matrix ((A × C) × (B × D)) (A × B) ℂ :=
    fun i j => if (i.1.1,i.2.1) = j then v (i.1.2,i.2.2) else 0
  refine ⟨V,?_,?_⟩
  · have ht : ∑ c, ∑ d, star (v (c,d)) * v (c,d) = 1 := by
      simpa only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hv,
        Matrix.vecMulVec_apply, Pi.star_apply, mul_comm] using ψ.normalized
    ext i j
    rw [Matrix.mul_apply, ← (Equiv.prodProdProdComm A B C D).sum_comp]
    rw [Fintype.sum_prod_type]
    change (∑ k : A × B, ∑ l : C × D,
      star (if k = i then v l else 0) * (if k = j then v l else 0)) = _
    have ht' : ∑ l, star (v l) * v l = 1 := by rw [Fintype.sum_prod_type]; exact ht
    simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, ht', Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.one_apply]
    simp only [eq_comm (a := j) (b := i)]
  · intro τ
    ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
    simp only [joint_apply, hv, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    simp only [V, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

private theorem supported {σ : DensityMatrix (C × D)} (e : Decomposition σ)
    (P : Matrix (C × D) (C × D) ℂ) (hP : P * σ.matrix = σ.matrix)
    (i : e.Label) (hi : e.p i ≠ 0) : P * (e.state i).matrix = (e.state i).matrix := by
  let R := P - 1
  let Y (j : e.Label) := R * (e.state j).matrix
  have prod (j : e.Label) : Y j * (Y j)ᴴ = R * (e.state j).matrix * Rᴴ := by
    unfold Y
    rw [Matrix.conjTranspose_mul, (e.state j).positive.isHermitian.eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc R, (e.pure j).idempotent]
  let f (j : e.Label) := (e.p j : ℂ) * (Y j * (Y j)ᴴ).trace
  have hpos (j : e.Label) : 0 ≤ f j :=
    mul_nonneg (show (0:ℂ) ≤ (e.p j : ℂ) by exact_mod_cast e.nonneg j)
      (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
  have hz : ∑ j, f j = 0 := by
    have hm := congrArg (fun M => (R * M * Rᴴ).trace) (congrArg DensityMatrix.matrix e.average)
    have hr : R * σ.matrix = 0 := by rw [show R = P-1 from rfl, Matrix.sub_mul,
      hP, Matrix.one_mul, sub_self]
    simpa only [f, prod, DensityMatrix.mixture_matrix, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      hr, Matrix.zero_mul, Matrix.trace_zero] using hm
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos j)).mp hz i (Finset.mem_univ _)
  have h0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hi))
  change (P-1) * (e.state i).matrix = 0 at h0
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0

private theorem pull_embedding {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {V : Matrix J I ℂ} (hv : Vᴴ * V = 1) (X : Matrix I I ℂ) :
    Vᴴ * (V * X * Vᴴ) * V = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_assoc,
    hv, Matrix.mul_one]

theorem formation_padded (ρ : DensityMatrix (A × B)) (h : IsPure ψ) :
    formation (joint ρ ψ) = formation ρ + (alice ψ).vonNeumann / Real.log 2 := by
  apply le_antisymm
  · exact (formation_joint ρ ψ).trans (add_le_add_right
      (div_le_div_of_nonneg_right (formation_pure_le h) Scalar.log_two_pos.le) _)
  obtain ⟨V,hv,he⟩ := pure_embedding (A := A) (B := B) h
  unfold formation
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  apply le_formationNats
  intro e
  classical
  let S := {i : e.Label // e.p i ≠ 0}
  let p (i : S) := e.p i.val
  have remove {M : Type} [AddCommMonoid M] (f : e.Label → M)
      (hf : ∀ i, e.p i = 0 → f i = 0) : ∑ i : S, f i.val = ∑ i, f i := by
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun i => e.p i ≠ 0) f
    have hz : ∑ i : {i : e.Label // ¬ e.p i ≠ 0}, f i.val = 0 :=
      Finset.sum_eq_zero fun i _ => hf _ (not_not.mp i.property)
    rw [hz, add_zero] at hsum
    exact hsum
  have total : ∑ i, p i = 1 := (remove e.p (fun _ h => h)).trans e.total
  let X (i : S) := (e.state i.val).matrix
  have left (i : S) : V * Vᴴ * X i = X i := by
    refine supported e _ ?_ i.val i.property
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ V, hv, Matrix.mul_one]
  have right (i : S) : X i * (V * Vᴴ) = X i := by
    have hX : (X i)ᴴ = X i := (e.state i.val).positive.isHermitian.eq
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX] using
      congrArg Matrix.conjTranspose (left i)
  let τ (i : S) : DensityMatrix (A × B) :=
    ⟨Vᴴ * X i * V, (e.state i.val).positive.conjTranspose_mul_mul_same V, by
      rw [Matrix.trace_mul_cycle, left]
      exact (e.state i.val).normalized⟩
  have image (i : S) : joint (τ i) ψ = e.state i.val := by
    apply DensityMatrix.ext
    rw [he]
    change V * (Vᴴ * X i * V) * Vᴴ = X i
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, left, Matrix.mul_assoc, right]
  let d : Decomposition ρ :=
    { Label := S
      p := p
      nonneg := fun i => e.nonneg _
      total := total
      state := τ
      pure := fun i => (e.pure i.val).map Vᴴ (by rw [Matrix.conjTranspose_conjTranspose])
      average := by
        apply DensityMatrix.ext
        have hm : ∑ i, (p i : ℂ) • X i = (joint ρ ψ).matrix := by
          have hh := remove (fun i => (e.p i : ℂ) • (e.state i).matrix)
            (fun i hi => by simp [hi])
          exact hh.trans (congrArg DensityMatrix.matrix e.average)
        have hq := congrArg (fun M => Vᴴ * M * V) hm
        simpa only [τ, X, he, pull_embedding hv, DensityMatrix.mixture_matrix, Matrix.mul_sum,
          Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] using hq }
  refine (add_le_add_left (formationNats_le d) _).trans_eq ?_
  have hh := remove (fun i => e.p i * (alice (e.state i)).vonNeumann)
    (fun i hi => by simp [hi])
  change (∑ i : S, p i * (alice (e.state i.val)).vonNeumann) = e.mean at hh
  rw [← hh]
  change (∑ i : S, p i * (alice (τ i)).vonNeumann) + _ = _
  simp_rw [← image, alice_joint, DensityMatrix.tensor_entropy, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]

theorem pure_copies (h : IsPure ψ) (n : ℕ) : IsPure (copies ψ n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.joint_of h

theorem padded_cost (ρ : DensityMatrix (A × B)) (h : IsPure ψ) :
    cost (joint ρ ψ) = cost ρ + (alice ψ).vonNeumann / Real.log 2 := by
  have eq (n : ℕ) : formation (copies (joint ρ ψ) n) =
      formation (joint (copies ρ n) (copies ψ n)) := by
    rw [← ProductState.entropy_pack, ← ProductState.entropy_pack (joint _ _),
      ProductState.pack_copies, ProductState.pack_joint, smul_add,
      ProductState.pack_joint, ProductState.pack_copies, ProductState.pack_copies]
  have ent (n : ℕ) : (alice (copies ψ n)).vonNeumann =
      ((n+1 : ℕ) : ℝ) * (alice ψ).vonNeumann := by
    induction n with
    | zero => rw [zero_add, Nat.cast_one, one_mul]; rfl
    | succ n ih =>
      change (alice (joint (copies ψ n) ψ)).vonNeumann = _
      rw [alice_joint, DensityMatrix.tensor_entropy, ih, Nat.cast_succ (n+1),
        add_mul, one_mul]
  refine tendsto_nhds_unique (cost_limit (joint ρ ψ)) (((cost_limit ρ).add
    (tendsto_const_nhds (x := (alice ψ).vonNeumann / Real.log 2))).congr ?_)
  intro n
  rw [eq, formation_padded _ (pure_copies h _), ent, add_div,
    mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0)]

end EntanglementCost
end
end

/- EntanglementCost.Regularity -/
section
/-!
# Regularizing the flag identities

Changing one factor at a time gives the Lipschitz estimate. The same
argument handles pure padding and successive conditioning on flags.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ProductState Filter Set
open scoped NNReal

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {ρ : DensityMatrix (A × B)} {σ : DensityMatrix (C × D)} {t s d : ℝ}

private theorem change_one (x y : ProductState)
    (h : ∀ w, entropy (x+w) ≤ entropy (y+w)+d) (n : ℕ) (w : ProductState) :
    entropy (n • x+w) ≤ entropy (n • y+w)+n*d := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm _ x, add_comm _ x, add_assoc, Nat.cast_succ]
    have h₀ := h (n • x+w)
    rw [add_left_comm y] at h₀
    linarith only [h₀,ih (y+w)]

theorem cost_compare (h : ∀ w, entropy (pack ρ+w) ≤ entropy (pack σ+w)+d) :
    cost ρ ≤ cost σ+d := by
  refine le_of_tendsto_of_tendsto' (rate ρ) ((rate σ).add (tendsto_const_nhds (x:=d))) ?_
  intro n
  have a := change_one _ _ h (n+1) 0
  rw [add_zero, add_zero] at a
  have hp : 0 < ((n+1:ℕ):ℝ) := by positivity
  have b := div_le_div_of_nonneg_right a hp.le
  rwa [add_div,mul_div_cancel_left₀ _ hp.ne'] at b

theorem cost_shift (h : ∀ w, entropy (pack ρ+w) = entropy (pack σ+w)+d) :
    cost ρ = cost σ+d := by
  apply le_antisymm (cost_compare fun w => (h w).le)
  have hx : cost σ ≤ cost ρ + (-d) :=
    cost_compare fun w => by rw [h]; linarith
  linarith only [hx]

theorem profile_left (ρ σ : DensityMatrix (A × B)) : profile ρ σ 0 = cost ρ := by
  unfold profile
  rw [← add_zero (cost ρ)]
  exact cost_shift fun w => by rw [split_flag ρ σ (left_mem_Icc.mpr zero_le_one)]; ring

theorem profile_right (ρ σ : DensityMatrix (A × B)) : profile ρ σ 1 = cost σ := by
  unfold profile
  rw [← add_zero (cost σ)]
  exact cost_shift fun w => by rw [split_flag ρ σ (right_mem_Icc.mpr zero_le_one)]; ring

theorem profile_lipschitz (ρ σ : DensityMatrix (A × B)) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |profile ρ σ t - profile ρ σ s| ≤ max (formation ρ) (formation σ) * |t-s| := by
  let M := max (formation ρ) (formation σ)
  have step (w : ProductState) :
      |entropy (pack (flaggedAt ρ σ t)+w) - entropy (pack (flaggedAt ρ σ s)+w)| ≤ M * |t-s| := by
    have hb : |entropy (pack σ+w)-entropy (pack ρ+w)| ≤ M := by
      apply abs_le.mpr
      have h₁ : entropy (pack ρ) ≤ M := le_max_left _ _
      have h₂ : entropy (pack σ) ≤ M := le_max_right _ _
      constructor
      · linarith only [subadd (pack ρ) w, ProductState.drop (pack σ) w, h₁]
      · linarith only [subadd (pack σ) w, ProductState.drop (pack ρ) w, h₂]
    rw [split_flag _ _ ht, split_flag _ _ hs, show
      (1-t)*entropy (pack ρ+w)+t*entropy (pack σ+w) -
        ((1-s)*entropy (pack ρ+w)+s*entropy (pack σ+w)) =
          (entropy (pack σ+w)-entropy (pack ρ+w))*(t-s) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  apply abs_le.mpr
  unfold profile
  constructor
  · have h : cost (flaggedAt ρ σ s) ≤ cost (flaggedAt ρ σ t) + M * |t-s| :=
      cost_compare fun w => by linarith only [(abs_le.mp (step w)).1]
    change -(M * |t-s|) ≤ _
    linarith only [h]
  · rw [sub_le_iff_le_add']
    exact cost_compare fun w => by linarith only [(abs_le.mp (step w)).2]

theorem continuous_profile (ρ σ : DensityMatrix (A × B)) :
    ContinuousOn (profile ρ σ) (Icc 0 1) := by
  let M : ℝ≥0 := ⟨max (formation ρ) (formation σ), (formation_nonneg _).trans (le_max_left _ _)⟩
  have h : LipschitzOnWith M (profile ρ σ) (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    rw [Real.dist_eq,Real.dist_eq]
    exact profile_lipschitz ρ σ ht hs
  exact h.continuousOn

private theorem keep_one (x y z : ProductState) (a : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (mix : ∀ w, entropy (z+w) = (1-t)*entropy (x+w)+t*entropy (y+w))
    (ha : ∀ i : ℕ, i*a ≤ entropy (i • x)) (n i : ℕ) :
    ((1-t)*n+i)*a ≤ entropy (n • z+i • x) := by
  induction n generalizing i with
  | zero => simpa only [zero_smul,zero_add,Nat.cast_zero,mul_zero] using ha i
  | succ n ih =>
    rw [succ_nsmul, add_right_comm, add_comm _ z, mix, add_left_comm x, ← succ_nsmul', Nat.cast_succ]
    have h₀ := ih (i+1)
    rw [Nat.cast_succ] at h₀
    have h₁ := (ih i).trans (ProductState.drop y _)
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h₁ ht.1]

private theorem blocks (ρ : DensityMatrix (A × B)) (i : ℕ) :
    i * cost ρ ≤ entropy (i • pack ρ) := by
  cases i with
  | zero => simp [entropy_zero]
  | succ n =>
    rw [← pack_copies, entropy_pack, mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))).mp (cost_le_block ρ n)

theorem profile_lower (ρ σ : DensityMatrix (A × B)) (ht : t ∈ Icc (0:ℝ) 1) :
    max ((1-t)*cost ρ) (t*cost σ) ≤ profile ρ σ t := by
  apply le_cost
  intro n
  apply max_le
  · have h := keep_one _ _ _ _ ht (split_flag ρ σ ht) (blocks ρ) (n+1) 0
    rw [Nat.cast_zero,add_zero,zero_smul,add_zero,← pack_copies,entropy_pack] at h
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [mul_right_comm] at h
  · have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have h := keep_one (pack σ) (pack ρ) (pack (flaggedAt ρ σ t)) _ ht'
      (fun w => by rw [split_flag ρ σ ht]; ring) (blocks σ) (n+1) 0
    rw [Nat.cast_zero,add_zero,zero_smul,add_zero,← pack_copies,entropy_pack,sub_sub_cancel] at h
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [mul_right_comm] at h

theorem padding_spectator (ρ : DensityMatrix (A × B)) {ψ : DensityMatrix (C × D)}
    (h : IsPure ψ) (w : ProductState) :
    entropy (pack (joint ρ ψ)+w) = entropy (pack ρ+w) + (alice ψ).vonNeumann / Real.log 2 := by
  obtain ⟨τ,hτ⟩ := Quotient.exists_rep w
  change pack τ.state = w at hτ
  rw [← hτ, pack_joint, add_right_comm, ← pack_joint, ← pack_joint, entropy_pack,
    entropy_pack, formation_padded _ h]

theorem profile_padded (ρ σ : DensityMatrix (A × B)) {ψ χ : DensityMatrix (C × D)}
    (h : IsPure ψ) (k : IsPure χ) (ht : t ∈ Icc (0:ℝ) 1) :
    profile (joint ρ ψ) (joint σ χ) t = profile ρ σ t +
      ((1-t)*((alice ψ).vonNeumann / Real.log 2) + t*((alice χ).vonNeumann / Real.log 2)) := by
  apply cost_shift
  intro w
  rw [split_flag _ _ ht,split_flag ρ σ ht,padding_spectator _ h,padding_spectator _ k]
  ring

theorem profile_nested (ρ σ : DensityMatrix (A × B)) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    profile (flaggedAt ρ σ u) (flaggedAt ρ σ v) t = profile ρ σ ((1-t)*u+t*v) := by
  have hm : (1-t)*u+t*v ∈ Icc (0:ℝ) 1 := by
    have h := sub_nonneg.mpr ht.2
    exact ⟨add_nonneg (mul_nonneg h hu.1) (mul_nonneg ht.1 hv.1), by
      linarith only [mul_le_mul_of_nonneg_left hu.2 h, mul_le_mul_of_nonneg_left hv.2 ht.1]⟩
  rw [← add_zero (profile ρ σ _)]
  apply cost_shift
  intro w
  rw [split_flag _ _ ht, split_flag ρ σ hu, split_flag ρ σ hv, split_flag ρ σ hm]
  ring

end EntanglementCost
end
end


