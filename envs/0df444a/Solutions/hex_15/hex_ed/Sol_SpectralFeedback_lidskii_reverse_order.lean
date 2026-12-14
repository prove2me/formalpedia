-- Prove2me | solution 1 for SpectralFeedback.lidskii_reverse_order
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:59:11.383312+00:00
-- url     : https://prove2.me/submissions/ddb39c88-51bf-44af-a247-3558c469ddcd

import Mathlib
import Definitions.hex_45.hex_6b.Def_SpectralFeedback_eigDesc
import Definitions.hex_3f.hex_25.Def_RetailVariety_Fashion_Majorization

open SpectralFeedback

namespace P2M_15ed1810

open scoped InnerProductSpace
open Finset

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {m : ℕ} (hm : Module.finrank ℂ E = m)

/-- The quadratic form in an orthonormal eigenbasis. -/
lemma quad_eq {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (b : OrthonormalBasis (Fin m) ℂ E)
    (μ : Fin m → ℝ) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (x : E) :
    RCLike.re ⟪x, T x⟫_ℂ = ∑ i, μ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  rw [← b.sum_inner_mul_inner x (T x), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hT (b i) x, hb i, inner_smul_left]
  rw [← inner_conj_symm x (b i), Complex.conj_ofReal]
  have : (starRingEnd ℂ) ⟪b i, x⟫_ℂ * ((μ i : ℂ) * ⟪b i, x⟫_ℂ) =
      ((μ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul']; push_cast; ring
  rw [this]
  rfl

include hm in
/-- Weyl's monotonicity principle for symmetric operators. -/
lemma weyl_mono {T T' : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric)
    (hle : ∀ x, RCLike.re ⟪x, T x⟫_ℂ ≤ RCLike.re ⟪x, T' x⟫_ℂ) (i : Fin m) :
    hT.eigenvalues hm i ≤ hT'.eigenvalues hm i := by
  set b := hT.eigenvectorBasis hm with hb
  set b' := hT'.eigenvectorBasis hm with hb'
  let Φ : E →ₗ[ℂ] ({j : Fin m // j ≠ i} → ℂ) :=
    LinearMap.pi (fun j => if i < j.1 then innerₛₗ ℂ (b j.1) else innerₛₗ ℂ (b' j.1))
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, hm, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
    have := i.isLt
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hx
  have hc : ∀ j, i < j → ⟪b j, x⟫_ℂ = 0 := by
    intro j hj
    have := congrFun hx ⟨j, (ne_of_lt hj).symm⟩
    simpa [Φ, hj] using this
  have hc' : ∀ j, j < i → ⟪b' j, x⟫_ℂ = 0 := by
    intro j hj
    have := congrFun hx ⟨j, ne_of_lt hj⟩
    have hj' : ¬ i < j := not_lt.mpr hj.le
    simpa [Φ, hj'] using this
  have h1 : hT.eigenvalues hm i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
    rw [quad_eq hT b _ (fun j => hT.apply_eigenvectorBasis hm j) x,
      ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : i < j
    · rw [hc j hj]; simp
    · push Not at hj
      exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hm hj) (by positivity)
  have h2 : RCLike.re ⟪x, T' x⟫_ℂ ≤ hT'.eigenvalues hm i * ‖x‖ ^ 2 := by
    rw [quad_eq hT' b' _ (fun j => hT'.apply_eigenvectorBasis hm j) x,
      ← b'.sum_sq_norm_inner_right x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < i
    · rw [hc' j hj]; simp
    · push Not at hj
      exact mul_le_mul_of_nonneg_right (hT'.eigenvalues_antitone hm hj) (by positivity)
  have hpos : 0 < ‖x‖ ^ 2 := by
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    positivity
  have := hle x
  exact le_of_mul_le_mul_right (by linarith) hpos

include hm in
/-- An orthonormal eigenbasis with antitone eigenvalues determines the sorted eigenvalues. -/
lemma eig_unique {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (b : OrthonormalBasis (Fin m) ℂ E)
    (μ : Fin m → ℝ) (hμ : Antitone μ) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) :
    hT.eigenvalues hm = μ := by
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis T =
      Matrix.diagonal (fun i => (μ i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hb,
      OrthonormalBasis.coe_toBasis_repr_apply, map_smul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, b.repr_self]
  have hchar : T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i : ℂ)) := by
    rw [← LinearMap.charpoly_toMatrix T b.toBasis, hmat, Matrix.charpoly_diagonal]
  have h := hT.sort_roots_charpoly_eq_eigenvalues hm
  rw [hchar, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])] at h
  simp only [Polynomial.roots_X_sub_C] at h
  apply List.ofFn_injective
  rw [← h, Multiset.bind_singleton, Multiset.map_map]
  have hfun : ((fun x : ℂ => RCLike.re x) ∘ fun a => (μ a : ℂ)) = μ := by
    funext a; simp
  rw [hfun, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hμ.sortedGE_ofFn

include hm in
lemma eig_neg {T T' : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric) (h : T' = -T)
    (i : Fin m) : hT'.eigenvalues hm i = -(hT.eigenvalues hm (Fin.rev i)) := by
  have := eig_unique hm hT' ((hT.eigenvectorBasis hm).reindex Fin.revPerm)
    (fun j => -(hT.eigenvalues hm (Fin.rev j))) ?_ ?_
  · rw [this]
  · intro a b hab
    simp only [neg_le_neg_iff]
    exact hT.eigenvalues_antitone hm (Fin.rev_le_rev.mpr hab)
  · intro j
    rw [OrthonormalBasis.reindex_apply, h, LinearMap.neg_apply, hT.apply_eigenvectorBasis]
    simp [Fin.revPerm_symm]

include hm in
lemma eig_shift {T T' : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric) (c : ℝ)
    (h : T' = T + (c : ℂ) • LinearMap.id) (i : Fin m) :
    hT'.eigenvalues hm i = hT.eigenvalues hm i + c := by
  have := eig_unique hm hT' (hT.eigenvectorBasis hm) (fun j => hT.eigenvalues hm j + c) ?_ ?_
  · rw [this]
  · intro a b hab
    simp only [add_le_add_iff_right]
    exact hT.eigenvalues_antitone hm hab
  · intro j
    rw [h, LinearMap.add_apply, hT.apply_eigenvectorBasis, LinearMap.smul_apply,
      LinearMap.id_apply]
    push_cast
    exact (add_smul _ _ _).symm

end Operator

section Mat

open Matrix
open scoped ComplexOrder

variable {d : ℕ}

lemma eigDesc_eq' (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (i : ℕ)
    (hi : i < Fintype.card (Fin d)) : eigDesc A i = hA.eigenvalues₀ ⟨i, hi⟩ := by
  unfold eigDesc
  rw [dif_pos ⟨hA, by simpa using hi⟩]

lemma eigDesc_of_ge (A : Matrix (Fin d) (Fin d) ℂ) (i : ℕ) (hi : d ≤ i) : eigDesc A i = 0 := by
  unfold eigDesc
  rw [dif_neg (by omega)]

lemma eigDesc_antitone (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) {i j : ℕ}
    (hij : i ≤ j) (hj : j < d) : eigDesc A j ≤ eigDesc A i := by
  have hc : Fintype.card (Fin d) = d := Fintype.card_fin d
  rw [eigDesc_eq' A hA i (by omega), eigDesc_eq' A hA j (by omega)]
  exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)

lemma eigDesc_mono {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (B - A).PosSemidef) (i : ℕ) : eigDesc A i ≤ eigDesc B i := by
  by_cases hi : i < d
  · have hi' : i < Fintype.card (Fin d) := by simpa using hi
    rw [eigDesc_eq' A hA i hi', eigDesc_eq' B hB i hi']
    have key := weyl_mono (E := EuclideanSpace ℂ (Fin d)) (m := Fintype.card (Fin d))
      finrank_euclideanSpace (isSymmetric_toEuclideanLin_iff.mpr hA)
      (isSymmetric_toEuclideanLin_iff.mpr hB) ?_ ⟨i, hi'⟩
    · exact key
    intro x
    have h := hAB.re_dotProduct_nonneg (WithLp.ofLp x)
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Matrix.ofLp_toLpLin, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.toLin'_apply]
    rw [dotProduct_comm (A *ᵥ _), dotProduct_comm (B *ᵥ _)]
    exact h
  · rw [eigDesc_of_ge A i (by omega), eigDesc_of_ge B i (by omega)]

lemma eigDesc_neg {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (i : ℕ) (hi : i < d) :
    eigDesc (-A) i = -eigDesc A (d - 1 - i) := by
  have hA' : (-A).IsHermitian := hA.neg
  have hc : Fintype.card (Fin d) = d := Fintype.card_fin d
  rw [eigDesc_eq' (-A) hA' i (by omega), eigDesc_eq' A hA (d - 1 - i) (by omega)]
  unfold Matrix.IsHermitian.eigenvalues₀
  rw [eig_neg finrank_euclideanSpace (isSymmetric_toEuclideanLin_iff.mpr hA) _ (map_neg _ _)]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

lemma isHermitian_smul_one (c : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

lemma eigDesc_shift {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (c : ℝ) (i : ℕ)
    (hi : i < d) :
    eigDesc (A + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i = eigDesc A i + c := by
  have hA' : (A + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian :=
    hA.add (isHermitian_smul_one c)
  have hc : Fintype.card (Fin d) = d := Fintype.card_fin d
  rw [eigDesc_eq' _ hA' i (by omega), eigDesc_eq' A hA i (by omega)]
  unfold Matrix.IsHermitian.eigenvalues₀
  rw [eig_shift finrank_euclideanSpace (isSymmetric_toEuclideanLin_iff.mpr hA) _ c]
  rw [map_add, map_smul, Matrix.toLpLin_one]

lemma sum_eigenvalues_comp {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i : Fin d, g (hA.eigenvalues i) = ∑ i : Fin d, g (eigDesc A i) := by
  unfold Matrix.IsHermitian.eigenvalues
  rw [Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun j => g (hA.eigenvalues₀ j))]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (eigDesc A i)) d]
  rw [show ∑ j : Fin (Fintype.card (Fin d)), g (hA.eigenvalues₀ j) =
      ∑ j : Fin (Fintype.card (Fin d)), g (eigDesc A (j : ℕ)) from
    Finset.sum_congr rfl (fun j _ => by rw [eigDesc_eq' A hA j.val j.isLt])]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (eigDesc A i)) (Fintype.card (Fin d)),
    Fintype.card_fin]

lemma sum_eigDesc {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∑ i : Fin d, eigDesc A i = RCLike.re A.trace := by
  rw [hA.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]
  exact (sum_eigenvalues_comp hA id).symm

lemma posPart_exists {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.IsHermitian) (c : ℝ) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, P.PosSemidef ∧ (P - (Y - (c : ℂ) • 1)).PosSemidef ∧
      RCLike.re P.trace = ∑ i : Fin d, max (eigDesc Y i - c) 0 := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hY.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : Y = U * Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues) * star U := by
    conv_lhs => rw [hY.spectral_theorem]
    simp [U]
  set f : Fin d → ℝ := fun i => max (hY.eigenvalues i - c) 0 with hf
  refine ⟨U * Matrix.diagonal (fun i => (f i : ℂ)) * star U, ?_, ?_, ?_⟩
  · have hD : (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      simp only [Pi.zero_apply]
      exact_mod_cast le_max_right _ _
    have := hD.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · have heq : U * Matrix.diagonal (fun i => (f i : ℂ)) * star U - (Y - (c : ℂ) • 1) =
        U * Matrix.diagonal (fun i => ((f i - (hY.eigenvalues i - c) : ℝ) : ℂ)) * star U := by
      have h1 : (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          U * Matrix.diagonal (fun _ => (c : ℂ)) * star U := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, hUU']
      rw [h1]
      conv_lhs => rw [hspec]
      have hD : (Matrix.diagonal fun i => ((f i - (hY.eigenvalues i - c) : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => (f i : ℂ)) - (Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues) -
            Matrix.diagonal (fun _ => (c : ℂ))) := by
        rw [Matrix.diagonal_sub, Matrix.diagonal_sub]
        congr 1
        funext i
        simp
      rw [hD, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    rw [heq]
    have hD : (Matrix.diagonal (fun i => ((f i - (hY.eigenvalues i - c) : ℝ) : ℂ))).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      simp only [Pi.zero_apply]
      have : 0 ≤ f i - (hY.eigenvalues i - c) := by
        simp only [hf]; linarith [le_max_left (hY.eigenvalues i - c) 0]
      exact_mod_cast this
    have := hD.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  · rw [Matrix.trace_mul_cycle, hUU, one_mul, Matrix.trace_diagonal, map_sum]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact sum_eigenvalues_comp hY (fun t => max (t - c) 0)

/-- The Li–Mathias form of Lidskii's inequality. -/
lemma li_mathias {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (J : Finset (Fin d)) (hJ : 1 ≤ J.card) :
    ∑ j ∈ J, eigDesc (X + Y) j ≤ ∑ j ∈ J, eigDesc X j + ∑ t ∈ range J.card, eigDesc Y t := by
  set k := J.card with hk
  have hkd : k ≤ d := by simpa using J.card_le_univ
  set c := eigDesc Y (k - 1) with hc
  obtain ⟨P, hP, hPY, htr⟩ := posPart_exists hY c
  have hXP : (X + P).IsHermitian := hX.add hP.1
  have hXY : (X + Y).IsHermitian := hX.add hY
  have h1 : ∀ j : ℕ, j < d → eigDesc (X + Y) j ≤ eigDesc (X + P) j + c := by
    intro j hj
    rw [← eigDesc_shift hXP c j hj]
    apply eigDesc_mono hXY (hXP.add (isHermitian_smul_one c))
    have : X + P + (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (X + Y) =
        P - (Y - (c : ℂ) • 1) := by abel
    rw [this]; exact hPY
  have h2 : ∀ j : ℕ, eigDesc X j ≤ eigDesc (X + P) j := by
    intro j
    apply eigDesc_mono hX hXP
    have : X + P - X = P := by abel
    rw [this]; exact hP
  have h3 : ∑ j ∈ J, (eigDesc (X + P) j - eigDesc X j) ≤
      ∑ j : Fin d, (eigDesc (X + P) j - eigDesc X j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    intro j _ _; linarith [h2 j]
  have h4 : ∑ j : Fin d, (eigDesc (X + P) j - eigDesc X j) =
      ∑ i : Fin d, max (eigDesc Y i - c) 0 := by
    rw [Finset.sum_sub_distrib, sum_eigDesc hXP, sum_eigDesc hX, ← htr, Matrix.trace_add,
      map_add]
    ring
  have h5 : ∑ i : Fin d, max (eigDesc Y i - c) 0 = ∑ t ∈ range k, (eigDesc Y t - c) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => max (eigDesc Y i - c) 0) d]
    rw [← Finset.sum_range_add_sum_Ico _ hkd]
    rw [Finset.sum_eq_zero (s := Ico k d), add_zero]
    · apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      apply max_eq_left
      have := eigDesc_antitone Y hY (show t ≤ k - 1 by omega) (show k - 1 < d by omega)
      linarith
    · intro t ht
      rw [Finset.mem_Ico] at ht
      apply max_eq_right
      have := eigDesc_antitone Y hY (show k - 1 ≤ t by omega) ht.2
      linarith
  have h6 : ∑ j ∈ J, eigDesc (X + Y) j ≤ ∑ j ∈ J, (eigDesc (X + P) j + c) :=
    Finset.sum_le_sum (fun j _ => h1 j j.isLt)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← hk, nsmul_eq_mul] at h6
  have h7 : ∑ t ∈ range k, (eigDesc Y t - c) = ∑ t ∈ range k, eigDesc Y t - k * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h8 : ∑ j ∈ J, (eigDesc (X + P) j - eigDesc X j) =
      ∑ j ∈ J, eigDesc (X + P) j - ∑ j ∈ J, eigDesc X j := Finset.sum_sub_distrib ..
  linarith [h3, h4, h5, h6, h7, h8]

lemma sum_filter_lt_eq {n : ℕ} (g : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), g i = ∑ j ∈ range k, g j := by
  have : (Finset.univ.filter (fun i : Fin n => i.val < k)).map Fin.valEmbedding = range k := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [← this, Finset.sum_map]
  rfl

end Mat

end P2M_15ed1810

theorem solution (n : ℕ) (H L : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (hL : L.IsHermitian) :
    RetailVariety.Fashion.Majorized
      (fun i : Fin n => eigDesc H (i : ℕ) + eigDesc L (n - 1 - (i : ℕ)))
      (fun i : Fin n => eigDesc (H + L) (i : ℕ)) := by
  open P2M_15ed1810 in
  set z : Fin n → ℝ := fun i => eigDesc H (i : ℕ) + eigDesc L (n - 1 - (i : ℕ)) with hz
  have hHL : (H + L).IsHermitian := hH.add hL
  set σz : Equiv.Perm (Fin n) := Tuple.sort z * Fin.revPerm with hσz
  refine ⟨σz, 1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [Function.comp, σz, Equiv.Perm.mul_apply, Fin.revPerm_apply]
    exact Tuple.monotone_sort z (Fin.rev_le_rev.mpr hab)
  · intro a b hab
    simp only [Function.comp, Equiv.Perm.one_apply]
    exact P2M_15ed1810.eigDesc_antitone (H + L) hHL hab b.isLt
  · rw [Equiv.sum_comp σz z, Equiv.sum_comp (1 : Equiv.Perm (Fin n))
      (fun i : Fin n => eigDesc (H + L) (i : ℕ))]
    simp only [z, Finset.sum_add_distrib]
    have hrev : ∑ i : Fin n, eigDesc L (n - 1 - (i : ℕ)) = ∑ i : Fin n, eigDesc L (i : ℕ) := by
      rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => eigDesc L (i : ℕ))]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 1
      omega
    rw [hrev, P2M_15ed1810.sum_eigDesc hH, P2M_15ed1810.sum_eigDesc hL,
      P2M_15ed1810.sum_eigDesc hHL, Matrix.trace_add, map_add]
  · intro k hk1 hkn
    set S := Finset.univ.filter (fun i : Fin n => i.val < k) with hSdef
    have hS : S.card = k := by
      have := P2M_15ed1810.sum_filter_lt_eq (n := n) (fun _ => (1 : ℝ)) k hkn.le
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] at this
      exact_mod_cast this
    set J := S.map σz.toEmbedding with hJdef
    have hJ : J.card = k := by rw [Finset.card_map, hS]
    have hsumJ : ∑ i ∈ S, z (σz i) = ∑ j ∈ J, z j := by
      rw [Finset.sum_map]; rfl
    rw [hsumJ]
    have hRHS : ∑ i ∈ S, (fun i : Fin n => eigDesc (H + L) (i : ℕ)) ((1 : Equiv.Perm (Fin n)) i) =
        ∑ t ∈ Finset.range k, eigDesc (H + L) t := by
      simp only [Equiv.Perm.one_apply]
      exact P2M_15ed1810.sum_filter_lt_eq (fun t => eigDesc (H + L) t) k hkn.le
    rw [hRHS]
    have hLM := P2M_15ed1810.li_mathias hL.neg hHL J (by omega)
    rw [hJ] at hLM
    have hsum_eq : -L + (H + L) = H := by abel
    rw [hsum_eq] at hLM
    have hneg : ∑ j ∈ J, eigDesc (-L) j = -∑ j ∈ J, eigDesc L (n - 1 - j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact P2M_15ed1810.eigDesc_neg hL j j.isLt
    rw [hneg] at hLM
    simp only [z, Finset.sum_add_distrib]
    linarith
