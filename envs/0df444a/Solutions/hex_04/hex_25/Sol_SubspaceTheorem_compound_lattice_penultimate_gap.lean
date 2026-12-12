-- Prove2me | solution 1 for SubspaceTheorem.compound_lattice_penultimate_gap
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T05:37:53.899999+00:00
-- url     : https://prove2.me/submissions/061b5962-5752-4d9c-9be6-e16a73c8bbcf

import Mathlib
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

/-!
# Comparing the largest subset product with every other product
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- A strictly increasing embedding advances at least as far as its input indices. -/
private theorem embedding_spacing {n r : ℕ} (J : Fin r ↪o Fin n) (a b : Fin r) (hab : a ≤ b) :
    (J a).val + b.val ≤ (J b).val + a.val := by
  cases r with
  | zero => exact a.elim0
  | succ r =>
    let g (t : Fin (r+1)) := (J t).val + (r-t.val)
    have hg : Monotone g := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have h := J.strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.val)
      change (J i.castSucc).val < (J i.succ).val at h
      change (J i.castSucc).val + (r-i.castSucc.val) ≤ (J i.succ).val + (r-i.succ.val)
      have hi := i.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have h := hg hab
    change (J a).val + (r-a.val) ≤ (J b).val + (r-b.val) at h
    have ha := a.isLt
    have hb := b.isLt
    have hab' : a.val ≤ b.val := hab
    omega

/-- The final consecutive embedding gives the largest possible index at every position. -/
theorem embedding_le_compound_top {n k : ℕ} (hkn : k < n) (J : Fin (n-k) ↪o Fin n)
    (t : Fin (n-k)) : J t ≤ compoundTopEmb n k hkn.le t := by
  let e : Fin (n-k) := ⟨n-k-1, by omega⟩
  have ht : t ≤ e := by
    change t.val ≤ n-k-1
    have h := t.isLt
    omega
  have h := embedding_spacing J t e ht
  have he := (J e).isLt
  change (J t).val ≤ k+t.val
  dsimp only [e] at h
  omega

/-- Every embedding other than the top one begins at or below the preceding cutoff. -/
private theorem embedding_first_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (J : Fin (n-k) ↪o Fin n) (hne : J ≠ compoundTopEmb n k hkn.le) :
    (J ⟨0, by omega⟩).val ≤ k-1 := by
  let z : Fin (n-k) := ⟨0, by omega⟩
  by_contra! hbad
  have hz : k ≤ (J z).val := by
    change k-1 < (J z).val at hbad
    omega
  apply hne
  ext t
  have hs := embedding_spacing J z t (show z ≤ t from Nat.zero_le t.val)
  have hu := embedding_le_compound_top hkn J t
  change (J t).val ≤ k+t.val at hu
  change (J t).val = k+t.val
  change (J z).val + t.val ≤ (J t).val + 0 at hs
  omega

/-- Any subset product is bounded by the product of the top consecutive indices. -/
theorem compound_product_le_top {n k : ℕ} (hkn : k < n)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) (hm : Monotone lam)
    (J : Fin (n-k) ↪o Fin n) :
    (∏ t, lam (J t)) ≤ ∏ t, lam (compoundTopEmb n k hkn.le t) :=
  Finset.prod_le_prod (fun _ _ => (hlam _).le)
    (fun t _ => hm (embedding_le_compound_top hkn J t))

/-- Replacing the first top index by its predecessor bounds every other subset product. -/
theorem compound_product_gap {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) (hm : Monotone lam)
    (J : Fin (n-k) ↪o Fin n) (hne : J ≠ compoundTopEmb n k hkn.le) :
    lam ⟨k, hkn⟩ * (∏ t, lam (J t)) ≤
      lam ⟨k-1, by omega⟩ * (∏ t, lam (compoundTopEmb n k hkn.le t)) := by
  classical
  let z : Fin (n-k) := ⟨0, by omega⟩
  let U := (Finset.univ : Finset (Fin (n-k))).erase z
  let T := compoundTopEmb n k hkn.le
  let a : Fin n := ⟨k-1, by omega⟩
  let b : Fin n := ⟨k, hkn⟩
  have hz : J z ≤ a := embedding_first_le hk1 hkn J hne
  have ht : T z = b := by
    apply Fin.ext
    exact Nat.add_zero k
  have hp : (∏ t ∈ U, lam (J t)) ≤ ∏ t ∈ U, lam (T t) :=
    Finset.prod_le_prod (fun _ _ => (hlam _).le)
      (fun t _ => hm (embedding_le_compound_top hkn J t))
  change lam b * (∏ t, lam (J t)) ≤ lam a * (∏ t, lam (T t))
  rw [← Finset.prod_erase_mul Finset.univ (fun t => lam (J t)) (Finset.mem_univ z),
    ← Finset.prod_erase_mul Finset.univ (fun t => lam (T t)) (Finset.mem_univ z), ht]
  calc
    lam b*((∏ t ∈ U, lam (J t))*lam (J z)) ≤
        lam b*((∏ t ∈ U, lam (T t))*lam a) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hp (hm hz) (hlam _).le (Finset.prod_nonneg (fun _ _ => (hlam _).le)))
        (hlam _).le
    _ = lam a*((∏ t ∈ U, lam (T t))*lam b) := by ring

end SubspaceTheorem

/-!
# Ordering compound columns with the top embedding last
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- The subset products can be sorted with the top embedding last and the incoming gap preserved. -/
theorem order_compound_products (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hN : 2 ≤ Fintype.card (Fin (n-k) ↪o Fin n))
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) (hm : Monotone lam) :
    let r := n-k
    let N := Fintype.card (Fin r ↪o Fin n)
    ∃ σ : Fin N ≃ (Fin r ↪o Fin n),
      let μ : Fin N → ℝ := fun j => ∏ t : Fin r, lam (σ j t)
      Monotone μ ∧
      σ ⟨N-1, Nat.sub_lt (show 0 < N from zero_lt_two.trans_le hN) (by decide)⟩ = compoundTopEmb n k hkn.le ∧
      lam ⟨k, hkn⟩ / lam ⟨k-1, by omega⟩ ≤
        μ ⟨N-1, Nat.sub_lt (show 0 < N from zero_lt_two.trans_le hN) (by decide)⟩ /
          μ ⟨N-2, Nat.sub_lt (show 0 < N from zero_lt_two.trans_le hN) (by decide)⟩ := by
  classical
  intro r N
  have hN' : 2 ≤ N := hN
  let T := compoundTopEmb n k hkn.le
  let P (J : Fin r ↪o Fin n) : ℝ := ∏ t, lam (J t)
  let φ : Fin N ≃ (Fin r ↪o Fin n) := (compoundEquiv n r).symm
  let key (i : Fin N) : ℝ ×ₗ Fin 2 := toLex (P (φ i), if φ i = T then 1 else 0)
  let ord := Tuple.sort key
  let σ : Fin N ≃ (Fin r ↪o Fin n) := ord.trans φ
  let last : Fin N := ⟨N-1, by omega⟩
  let prev : Fin N := ⟨N-2, by omega⟩
  have hs : Monotone (key ∘ ord) := Tuple.monotone_sort key
  have hmono : Monotone (fun i => P (σ i)) := Prod.Lex.monotone_fst_ofLex.comp hs
  have hlast : σ last = T := by
    by_contra hne
    have hprev : σ.symm T ≤ last := by
      change (σ.symm T).val ≤ N-1
      have hi := (σ.symm T).isLt
      omega
    have hle := hs hprev
    change toLex (P (σ (σ.symm T)), if σ (σ.symm T) = T then (1 : Fin 2) else 0) ≤
      toLex (P (σ last), if σ last = T then (1 : Fin 2) else 0) at hle
    simp only [Equiv.apply_symm_apply, if_true, if_neg hne] at hle
    apply (not_lt_of_ge hle)
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases lt_or_eq_of_le (compound_product_le_top hkn lam hlam hm (σ last)) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, show (0 : Fin 2) < 1 from by decide⟩
  have hprev : σ prev ≠ T := by
    intro he
    have h := congrArg Fin.val (σ.injective (he.trans hlast.symm))
    change N-2 = N-1 at h
    omega
  refine ⟨σ, hmono, hlast, ?_⟩
  change lam ⟨k, hkn⟩ / lam ⟨k-1, by omega⟩ ≤ P (σ last) / P (σ prev)
  rw [hlast]
  have hp : 0 < P (σ prev) := Finset.prod_pos (fun _ _ => hlam _)
  rw [div_le_div_iff₀ (hlam _) hp]
  simpa only [P, mul_comm] using compound_product_gap hk1 hkn lam hlam hm (σ prev) hprev

end SubspaceTheorem

/-!
# Counting occurrences in increasing tuples

Each ordinary index occurs in exactly the same number of increasing
tuples. The resulting exponent will count diagonal factors and the
number of times each gauge is used.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- The increasing tuples are counted by the corresponding binomial coefficient. -/
theorem compound_index_card {n r : ℕ} :
    Fintype.card (Fin r ↪o Fin n) = Nat.choose n r := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Set.powersetCard.ofFinEmbEquiv :
      (Fin r ↪o Fin n) ≃ Set.powersetCard (Fin n) r), Set.powersetCard.card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A nonempty proper tuple has at least two possible index sets. -/
theorem compound_index_two {n r : ℕ} (hr : 0 < r) (hrn : r < n) :
    2 ≤ Fintype.card (Fin r ↪o Fin n) := by
  rw [compound_index_card]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hr.trans hrn).ne'
  rw [Nat.choose_succ_succ]
  exact Nat.add_le_add (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- The subset of the ordinary index type selected by an increasing tuple. -/
def tuple_set {n r : ℕ} (J : Fin r ↪o Fin n) : Finset (Fin n) :=
  Finset.univ.map J.toEmbedding

/-- Increasing tuples with a given member correspond to subsets containing its singleton. -/
theorem tuple_card {n r : ℕ} (hr : 0 < r) (i : Fin n) :
    (Finset.univ.filter (fun J : Fin r ↪o Fin n => i ∈ tuple_set J)).card =
      Nat.choose (n-1) (r-1) := by
  classical
  let e : (Fin r ↪o Fin n) ≃ Set.powersetCard (Fin n) r :=
    Set.powersetCard.ofFinEmbEquiv
  have he (J) : (e J).val = tuple_set J := rfl
  let U := (Finset.univ.erase i).powersetCard (r-1)
  have hU : U.card = (n-1).choose (r-1) := by
    dsimp only [U]
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  refine Eq.trans ?_ hU
  apply Finset.card_bij (fun J _ => (tuple_set J).erase i)
  · intro J hJ
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hJ).2, ← he]
    exact congrArg (fun z => z-1) (e J).property
  · intro J hJ K hK hjk
    have ht := congrArg (fun s : Finset (Fin n) => insert i s) hjk
    change insert i ((tuple_set J).erase i) = insert i ((tuple_set K).erase i) at ht
    rw [Finset.insert_erase (Finset.mem_filter.mp hJ).2,
      Finset.insert_erase (Finset.mem_filter.mp hK).2] at ht
    exact e.injective (Subtype.ext ht)
  · intro s hs
    obtain ⟨hu, hcard⟩ := Finset.mem_powersetCard.mp hs
    have hi : i ∉ s := fun h => (Finset.notMem_erase i _) (hu h)
    have hsize : (insert i s).card = r := by rw [Finset.card_insert_of_notMem hi, hcard]; omega
    let v : Set.powersetCard (Fin n) r := ⟨insert i s, hsize⟩
    have hv : tuple_set (e.symm v) = insert i s := congrArg Subtype.val (e.apply_symm_apply v)
    refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hv]
      exact Finset.mem_insert_self _ _
    · rw [hv, Finset.erase_insert hi]

/-- Multiplying every tuple product counts every factor with the same multiplicity. -/
theorem compound_prod {M : Type*} [CommMonoid M] {n r : ℕ}
    (hr : 0 < r) (a : Fin n → M) :
    (∏ J : Fin r ↪o Fin n, ∏ t : Fin r, a (J t)) =
      (∏ i : Fin n, a i) ^ Nat.choose (n-1) (r-1) := by
  classical
  let S := fun i : Fin n =>
    Finset.univ.filter (fun J : Fin r ↪o Fin n => i ∈ tuple_set J)
  have he (J : Fin r ↪o Fin n) : (∏ t, a (J t)) = ∏ i ∈ tuple_set J, a i :=
    (Finset.prod_map Finset.univ J.toEmbedding a).symm
  simp_rw [he]
  rw [Finset.prod_comm' (s' := S) (t' := Finset.univ) (f := fun _ i => a i)
    (by intro J i; simp [S]), ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_const, tuple_card hr]

/-- The sum of the tuple weights is the same multiple of the input sum. -/
theorem compound_sum {M : Type*} [AddCommMonoid M] {n r : ℕ}
    (hr : 0 < r) (a : Fin n → M) :
    (∑ J : Fin r ↪o Fin n, ∑ t : Fin r, a (J t)) =
      Nat.choose (n-1) (r-1) • (∑ i : Fin n, a i) := by
  classical
  let S := fun i : Fin n =>
    Finset.univ.filter (fun J : Fin r ↪o Fin n => i ∈ tuple_set J)
  have he (J : Fin r ↪o Fin n) : (∑ t, a (J t)) = ∑ i ∈ tuple_set J, a i :=
    (Finset.sum_map Finset.univ J.toEmbedding a).symm
  simp_rw [he]
  rw [Finset.sum_comm' (s' := S) (t' := Finset.univ) (f := fun _ i => a i)
    (by intro J i; simp [S]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, tuple_card hr]

end SubspaceTheorem

/-!
# Denominators in the exterior basis

Each selected column contributes its own denominator. The product
clears all the minors of these columns at once.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- A family of S-integral vectors has S-integral compound vectors. -/
theorem compound_integral {n r : ℕ} {S : Finset ℕ} {v : Fin n → Fin n → ℚ}
    (h : ∀ j, IsSIntVec S (v j)) (J : Fin r ↪o Fin n) :
    IsSIntVec S (compoundVecFin v J) := by
  choose d hd hpr hz using h
  choose z hz using hz
  refine ⟨∏ t, d (J t), Finset.prod_pos fun t _ => hd (J t), ?_, ?_⟩
  · intro p hp hpd
    obtain ⟨t, _, ht⟩ := hp.prime.exists_mem_finset_dvd hpd
    exact hpr (J t) p hp ht
  intro i
  let I := (compoundEquiv n r).symm i
  let Z : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun s t => z (J t) (I s)
  let A : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun s t => v (J t) (I s)
  refine ⟨Z.det, ?_⟩
  change ((∏ t, d (J t) : ℕ) : ℚ) * A.det = _
  rw [Nat.cast_prod, ← Matrix.det_mul_row (fun t => (d (J t) : ℚ)) A, Int.cast_det]
  congr 1
  ext s t
  exact hz (J t) (I s)

end SubspaceTheorem

/-!
# Compound matrices as exterior power maps

The exterior power basis of the standard function basis is indexed by
the increasing embeddings that also index the compound matrix.
The coordinate pairing evaluates each matrix entry as its minor.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped Matrix

/-- The exterior power map has the minors of the original matrix as its entries. -/
theorem compoundMatrix_eq_toMatrix {R : Type*} [CommRing R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    let e : (Fin r ↪o Fin n) ≃ Set.powersetCard (Fin n) r :=
      Set.powersetCard.ofFinEmbEquiv
    let b := ((Pi.basisFun R (Fin n)).exteriorPower r).reindex e.symm
    compoundMatrix (r := r) A =
      LinearMap.toMatrix b b (exteriorPower.map r A.mulVecLin) := by
  classical
  dsimp only
  ext I J
  rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  change (A.submatrix I J).det = _
  rw [← Matrix.det_transpose (A.submatrix I J)]
  congr 1
  ext u v
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Module.Basis.coord_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply]

/-- Exterior power functoriality gives the product formula for compound matrices. -/
theorem compoundMatrix_mul {R : Type*} [CommRing R] {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    compoundMatrix (r := r) (A * B) =
      compoundMatrix (r := r) A * compoundMatrix (r := r) B := by
  classical
  rw [compoundMatrix_eq_toMatrix (r := r) (A*B),
    compoundMatrix_eq_toMatrix (r := r) A, compoundMatrix_eq_toMatrix (r := r) B,
    Matrix.mulVecLin_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp _ _ _ _ _

/-- The compound of the identity is the identity on exterior coordinates. -/
theorem compoundMatrix_one {R : Type*} [CommRing R] {n r : ℕ} :
    compoundMatrix (r := r) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  rw [compoundMatrix_eq_toMatrix (r := r), Matrix.mulVecLin_one, exteriorPower.map_id,
    LinearMap.toMatrix_id]

end SubspaceTheorem

/-!
# Covariance and independence of compound columns

The compounds of a frame are the columns of its compound matrix.
Matrix multiplication transports the frame and simultaneous
reindexing produces the finite coordinate convention.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Applying a compound matrix to a wedge column applies the original matrix to each factor. -/
theorem compoundVecFin_mulVec {R : Type*} [CommRing R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → Fin n → R) (J : Fin r ↪o Fin n) :
    (compoundMatrixFin (r := r) A).mulVec (compoundVecFin v J) =
      compoundVecFin (fun j => A.mulVec (v j)) J := by
  classical
  let V : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => v j i
  let e := compoundEquiv n r
  have hv : compoundVecFin v J ∘ e = (compoundMatrix (r := r) V).col J := by
    funext I
    change compoundVec v J (e.symm (e I)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change ((compoundMatrix (r := r) A).submatrix e.symm e.symm).mulVec (compoundVecFin v J) =
    compoundVecFin (fun j => A.mulVec (v j)) J
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, hv]
  funext i
  change (compoundMatrix (r := r) A * compoundMatrix (r := r) V) (e.symm i) J =
    compoundMatrix (r := r) (A*V) (e.symm i) J
  rw [compoundMatrix_mul]

/-- The compound columns of an independent square frame remain independent. -/
theorem compoundVecFin_linearIndependent {K : Type*} [Field K] {n r : ℕ}
    (v : Fin n → Fin n → K) (hv : LinearIndependent K v) :
    LinearIndependent K (compoundVecFin (r := r) v) := by
  classical
  let V : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => v j i
  let C : Matrix (Fin n) (Fin n) K →* Matrix (Fin r ↪o Fin n) (Fin r ↪o Fin n) K :=
    { toFun := compoundMatrix (r := r)
      map_one' := compoundMatrix_one
      map_mul' := compoundMatrix_mul }
  have hV : IsUnit V := Matrix.linearIndependent_cols_iff_isUnit.mp
    (show LinearIndependent K V.col from hv)
  have hC : IsUnit (compoundMatrix (r := r) V) := hV.map C
  have hcols := Matrix.linearIndependent_cols_of_isUnit hC
  let e := LinearEquiv.funCongrLeft K K (compoundEquiv n r).symm
  exact hcols.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

end SubspaceTheorem

/-!
# Local bounds for compound columns

Each local form on a compound column evaluates a minor of the
transformed frame. At infinity the determinant is bounded by its
Leibniz sum. At a finite place the ultrametric inequality bounds
that sum by the largest term.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- Rational casting of a compound column commutes with taking its minors. -/
private theorem compoundVecFin_ratCast {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (v : Fin n → Fin n → ℚ) (J : Fin r ↪o Fin n) :
    (fun i => (↑(compoundVecFin v J i) : K)) =
      compoundVecFin (fun j i => (v j i : K)) J := by
  funext i
  unfold compoundVecFin compoundVec
  exact (Rat.castHom K).map_det _

/-- The real Leibniz bound multiplies the row and column bounds and the number of permutations. -/
private theorem compound_abs_det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (a b : Fin r → ℝ) (h : ∀ i j, |M i j| ≤ |a j| * b i) :
    |M.det| ≤ (r.factorial : ℝ) * ((∏ j, |a j|) * ∏ i, b i) := by
  classical
  let F (σ : Equiv.Perm (Fin r)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i
  have hterm (σ : Equiv.Perm (Fin r)) : |F σ| ≤ (∏ j, |a j|) * ∏ i, b i := by
    have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      exact_mod_cast Equiv.Perm.sign_abs σ
    dsimp only [F]
    rw [abs_mul, hs, one_mul, Finset.abs_prod]
    calc
      _ ≤ ∏ i : Fin r, |a i| * b (σ i) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
      _ = _ := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ b]
  rw [Matrix.det_apply']
  change |∑ σ, F σ| ≤ _
  calc
    _ ≤ ∑ σ, |F σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), (∏ j, |a j|) * ∏ i, b i :=
      Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]

/-- Over a p-adic field a uniform bound on the summands also bounds their sum. -/
private theorem compound_padic_sum {ι : Type*} (p : ℕ) [Fact p.Prime]
    (S : Finset ι) (x : ι → ℚ_[p]) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ j ∈ S, ‖x j‖ ≤ B) : ‖∑ j ∈ S, x j‖ ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, norm_zero] using hB
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (Padic.nonarchimedean _ _).trans (max_le
      (hx j (Finset.mem_insert_self _ _)) (ih fun k hk => hx k (Finset.mem_insert_of_mem hk)))

/-- The finite-place determinant bound is the product of row bounds. -/
private theorem compound_padic_det (p : ℕ) [Fact p.Prime] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℚ_[p]) (b : Fin r → ℝ)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i j, ‖M i j‖ ≤ b i) :
    ‖M.det‖ ≤ ∏ i, b i := by
  classical
  rw [Matrix.det_apply']
  apply compound_padic_sum p Finset.univ _ _ (Finset.prod_nonneg fun i _ => hb i)
  intro σ _
  rw [norm_mul, norm_prod]
  calc
    _ ≤ 1 * ∏ i : Fin r, b (σ i) := mul_le_mul (Padic.norm_int_le_one _)
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul, Equiv.prod_comp σ b]

/-- Real compound forms inherit the product of gauge factors with a factorial loss. -/
theorem compound_real_bound {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Q : ℕ) (hQ : 0 < (Q : ℝ))
    (v : Fin n → Fin n → ℚ) (μ e : Fin n → ℝ) (hμ : ∀ j, 0 < μ j)
    (hA : ∀ j i, |A.mulVec (fun s => (v j s : ℝ)) i| ≤ μ j * (Q : ℝ)^(e i))
    (J : Fin r ↪o Fin n) (i : Fin (Fintype.card (Fin r ↪o Fin n))) :
    |(compoundMatrixFin (r := r) A).mulVec (fun s => (↑(compoundVecFin v J s) : ℝ)) i| ≤
      ((r.factorial : ℝ) * ∏ t : Fin r, μ (J t)) * (Q : ℝ)^(compoundWeightReal (r := r) e i) := by
  rw [compoundVecFin_ratCast, compoundVecFin_mulVec]
  let I := (compoundEquiv n r).symm i
  let M : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun u t => A.mulVec (fun s => (v (J t) s : ℝ)) (I u)
  have hentry (u t : Fin r) : |M u t| ≤ |μ (J t)| * (Q : ℝ)^(e (I u)) := by
    rw [abs_of_pos (hμ _)]
    exact hA (J t) (I u)
  have h := compound_abs_det M (fun t => μ (J t)) (fun u => (Q : ℝ)^(e (I u))) hentry
  rw [← Real.rpow_sum_of_pos hQ, ← mul_assoc] at h
  simp only [abs_of_pos (hμ _)] at h
  exact h

/-- Finite-place compound forms inherit the summed weight without a factorial loss. -/
theorem compound_padic_bound {n r : ℕ} (p : ℕ) [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℚ_[p]) (Q : ℕ) (hQ : 0 < (Q : ℝ))
    (v : Fin n → Fin n → ℚ) (b : Fin n → ℚ)
    (hA : ∀ j i, ‖A.mulVec (fun s => (v j s : ℚ_[p])) i‖ ≤ (Q : ℝ)^(b i : ℝ))
    (J : Fin r ↪o Fin n) (i : Fin (Fintype.card (Fin r ↪o Fin n))) :
    ‖(compoundMatrixFin (r := r) A).mulVec (fun s => (↑(compoundVecFin v J s) : ℚ_[p])) i‖ ≤
      (Q : ℝ)^(compoundWeightRat (r := r) b i : ℝ) := by
  rw [compoundVecFin_ratCast, compoundVecFin_mulVec]
  let I := (compoundEquiv n r).symm i
  let M : Matrix (Fin r) (Fin r) ℚ_[p] :=
    Matrix.of fun u t => A.mulVec (fun s => (v (J t) s : ℚ_[p])) (I u)
  have h := compound_padic_det p M (fun u => (Q : ℝ)^(b (I u) : ℝ))
    (fun _ => Real.rpow_nonneg hQ.le _) (fun u t => hA (J t) (I u))
  rw [← Real.rpow_sum_of_pos hQ] at h
  rw [compoundWeightRat, Rat.cast_sum]
  exact h

end SubspaceTheorem

/-!
# Lifting a gap to the compound frame
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Ordered compound columns preserve a penultimate gap and all local linear bounds. -/
theorem compound_gap_lift
    (n : ℕ) (_hn : 2 ≤ n)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_tilde : Fin n → ℝ) (e_p : ℕ → Fin n → ℚ)
    (htilde_sum : (∑ i : Fin n, e_tilde i) + (∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ)) = 0)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (_hδ1 : 0 < δ1) :
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    let E_inf : Fin N → ℝ := compoundWeightReal e_tilde
    let E_p : ℕ → Fin N → ℚ := fun p => compoundWeightRat (e_p p)
    ((∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0) ∧
    ∃ (hN : 2 ≤ N) (Q_sep : ℕ) (C0' c1' : ℝ),
      2 ≤ Q_sep ∧ 0 < C0' ∧ 0 < c1' ∧
      ∀ (Q : ℕ), Q_sep ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
        LinearIndependent ℚ v →
        (∀ j : Fin n, 0 < lam j) →
        Monotone lam →
        (∏ j : Fin n, lam j ≤ C0) →
        (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
        (∀ j : Fin n, IsSIntVec S (v j)) →
        (∀ j i : Fin n, |L_inf.mulVec (fun s => (v j s : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin n, ‖(L_p p).mulVec (fun s => (v j s : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        ∃ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
          LinearIndependent ℚ w ∧
          (∀ j : Fin N, 0 < μ j) ∧
          Monotone μ ∧
          (∏ j : Fin N, μ j ≤ C0') ∧
          (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) ∧
          (∀ j : Fin N, IsSIntVec S (w j)) ∧
          (∀ j i : Fin N, |(compoundMatrixFin (r := r) L_inf).mulVec (fun s => (w j s : ℝ)) i| ≤
            μ j * (Q : ℝ) ^ (E_inf i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin N, ‖(compoundMatrixFin (r := r) (L_p p)).mulVec (fun s => (w j s : ℚ_[p])) i‖ ≤
              (Q : ℝ) ^ (E_p p i : ℝ)) ∧
          Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) = compoundHyperplaneFin hkn v := by
  classical
  intro r N E_inf E_p
  have hr : 0 < r := by dsimp only [r]; omega
  have hrn : r < n := by dsimp only [r]; omega
  have hN : 2 ≤ N := compound_index_two hr hrn
  let e := Nat.choose (n-1) (r-1)
  let F : ℝ := r.factorial
  have hF : 0 < F := by
    dsimp only [F]
    exact_mod_cast Nat.factorial_pos r
  have hweight {A : Type} [AddCommMonoid A] (a : Fin n → A) :
      (∑ i : Fin N, ∑ t : Fin r, a ((compoundEquiv n r).symm i t)) =
        e • ∑ i, a i :=
    (Equiv.sum_comp (compoundEquiv n r).symm (fun J => ∑ t, a (J t))).trans
      (compound_sum hr a)
  have hreal_weight : (∑ i : Fin N, E_inf i) = e • ∑ i, e_tilde i := hweight e_tilde
  have hpadic_weight (p : ℕ) :
      (∑ i : Fin N, (E_p p i : ℝ)) = e • ∑ i, (e_p p i : ℝ) := by
    simpa only [E_p, compoundWeightRat, Rat.cast_sum] using
      hweight (fun i => (e_p p i : ℝ))
  constructor
  · rw [hreal_weight]
    simp_rw [hpadic_weight]
    rw [← Finset.smul_sum, ← smul_add, htilde_sum, smul_zero]
  · refine ⟨hN, 2, F^N*C0^e, c1, le_rfl, by positivity, hc1, ?_⟩
    intro Q hQ v lam hv hlam hlmono hlprod hgap hint hinf hpadic
    have hQpos : 0 < (Q : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hQ)
    obtain ⟨σ, hmono, hlast, hratio⟩ := order_compound_products n k hk1 hkn hN lam hlam hlmono
    let P (j : Fin N) : ℝ := ∏ t : Fin r, lam (σ j t)
    let w : Fin N → Fin N → ℚ := fun j => compoundVecFin v (σ j)
    let μ (j : Fin N) : ℝ := F*P j
    let last : Fin N := ⟨N-1, by omega⟩
    let prev : Fin N := ⟨N-2, by omega⟩
    have hp (j : Fin N) : 0 < P j := Finset.prod_pos fun _ _ => hlam _
    have hprod : (∏ j, P j) = (∏ i, lam i)^e :=
      (Equiv.prod_comp σ (fun J => ∏ t, lam (J t))).trans (compound_prod hr lam)
    have hwprod : (∏ j, μ j) ≤ F^N*C0^e := by
      calc
        (∏ j, μ j) = F^N*(∏ j, P j) := by
          simp only [μ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = F^N*(∏ i, lam i)^e := by rw [hprod]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => (hlam _).le)) hlprod _) (by positivity)
    have hwgap : c1*(Q : ℝ)^δ1 ≤ μ last / μ prev := by
      change c1*(Q:ℝ)^δ1 ≤ (F*P last)/(F*P prev)
      rw [mul_div_mul_left _ _ hF.ne']
      exact hgap.trans hratio
    refine ⟨w, μ, (compoundVecFin_linearIndependent v hv).comp σ σ.injective,
      fun j => mul_pos hF (hp j), fun _ _ h => mul_le_mul_of_nonneg_left (hmono h) hF.le,
      hwprod, hwgap, fun j => compound_integral hint (σ j), ?_, ?_, ?_⟩
    · intro j i
      exact compound_real_bound L_inf Q hQpos v lam e_tilde hlam hinf (σ j) i
    · intro p hp'
      let : Fact p.Prime := ⟨hS p hp'⟩
      intro j i
      exact compound_padic_bound p (L_p p) Q hQpos v (e_p p) (hpadic p hp') (σ j) i
    · unfold compoundHyperplaneFin
      congr 1
      ext u
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨σ j, ?_, rfl⟩
        intro he
        have h := congrArg Fin.val (σ.injective (he.trans hlast.symm))
        change j.val = N-1 at h
        change j.val < N-1 at hj
        omega
      · rintro ⟨J, hJ, rfl⟩
        let j := σ.symm J
        have he : σ j = J := σ.apply_symm_apply J
        refine ⟨j, ?_, congrArg (compoundVecFin v) he⟩
        change j.val < N-1
        by_contra! hbad
        have hlt : j.val < N := j.isLt
        have hj : j = last := by
          apply Fin.ext
          change j.val = N-1
          omega
        exact hJ (he.symm.trans ((congrArg σ hj).trans hlast))

end SubspaceTheorem

open SubspaceTheorem

theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_tilde : Fin n → ℝ) (e_p : ℕ → Fin n → ℚ)
    (htilde_sum : (∑ i : Fin n, e_tilde i) + (∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ)) = 0)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    let E_inf : Fin N → ℝ := compoundWeightReal e_tilde
    let E_p : ℕ → Fin N → ℚ := fun p => compoundWeightRat (e_p p)
    ((∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0) ∧
    ∃ (hN : 2 ≤ N) (Q_sep : ℕ) (C0' c1' : ℝ),
      2 ≤ Q_sep ∧ 0 < C0' ∧ 0 < c1' ∧
      ∀ (Q : ℕ), Q_sep ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
        LinearIndependent ℚ v →
        (∀ j : Fin n, 0 < lam j) →
        Monotone lam →
        (∏ j : Fin n, lam j ≤ C0) →
        (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
        (∀ j : Fin n, IsSIntVec S (v j)) →
        (∀ j i : Fin n, |L_inf.mulVec (fun s => (v j s : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin n, ‖(L_p p).mulVec (fun s => (v j s : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        ∃ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
          LinearIndependent ℚ w ∧
          (∀ j : Fin N, 0 < μ j) ∧
          Monotone μ ∧
          (∏ j : Fin N, μ j ≤ C0') ∧
          (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) ∧
          (∀ j : Fin N, IsSIntVec S (w j)) ∧
          (∀ j i : Fin N, |(compoundMatrixFin (r := r) L_inf).mulVec (fun s => (w j s : ℝ)) i| ≤
            μ j * (Q : ℝ) ^ (E_inf i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin N, ‖(compoundMatrixFin (r := r) (L_p p)).mulVec (fun s => (w j s : ℚ_[p])) i‖ ≤
              (Q : ℝ) ^ (E_p p i : ℝ)) ∧
          Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) = compoundHyperplaneFin hkn v := by
  exact SubspaceTheorem.compound_gap_lift n hn k hk1 hkn S hS L_inf hL_inf_det L_p hL_p_det
    e_tilde e_p htilde_sum C0 c1 δ1 hC0 hc1 hδ1
