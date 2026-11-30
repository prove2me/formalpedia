-- Prove2me | Definitions.hex_98.hex_35.Def_CommutativeRankNC_Approximation_AlgZLib
-- name    : CommutativeRankNC_Approximation_AlgZLib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:07:57.1574+00:00
-- url     : https://prove2.me/theorems/98355ebc-215e-5bcb-b652-82783400642a
-- title:
--   Integer form of the boosting algorithm
-- statement:
--   The boosting algorithm of Section 5 run with integer data: generators are multiplied by the product of all denominators, $B^{\mathbb Z}_i=(\prod\mathrm{den})\cdot B_i$, the state is an integer coefficient vector together with an integer scale, and every round picks the first candidate of maximal rank exactly as `iterateMatrix` does.
--
--   Proved facts:
--   1. (bridge) after $T$ rounds the integer matrix is a nonzero rational multiple of the $T$-th iterate of the paper's algorithm;
--   2. for an integer matrix $M$, the coefficient of $X^d$ in $\det(I-XM^{\mathsf T}M)$ is nonzero iff $d\le\operatorname{rank}M$;
--   3. (bounds) for inputs of encoding length $N$, all such coefficients for all examined candidates and all output entries fit in $W=2^{8k+8}(N+2)^2$ bits.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_ec.hex_be.Def_CommutativeRankNC_Approximation_Boosting
import Definitions.hex_1d.hex_3f.Def_CommutativeRankNC_Approximation_RationalInput
import Mathlib
section
noncomputable section
namespace CommutativeRankNC.Approximation
namespace Z
def denProd {n m : ℕ} (B : Fin m → QMatrix n) : ℕ := ∏ i, ∏ u, ∏ v, (B i u v).den
def Bint {n m : ℕ} (B : Fin m → QMatrix n) (i : Fin m) : Matrix (Fin n) (Fin n) ℤ :=
  fun u v => (B i u v).num * ((denProd B / (B i u v).den : ℕ) : ℤ)
def zmat {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ i, a i • Bint B i
def zrank {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℤ) : ℕ :=
  ((zmat B a).map (Int.cast : ℤ → ℚ)).rank
def firstMax {α : Type} (r : α → ℕ) (d : α) : List α → α
  | [] => d
  | x :: xs => xs.foldl (fun best c => if r best < r c then c else best) x
def initCands (m : ℕ) : List (Fin m → ℤ) :=
  (signList m 4).map fun e i => if e i then -1 else 1
def dirInt (k m : ℕ) : List (ℤ × (Fin m → ℤ)) :=
  (List.range (seedCard (m+1) 4 ^ k)).flatMap fun tuple =>
    (List.range (2 ^ k)).map fun subset =>
      let bt := subsetSignSum k (m+1) tuple subset
      (if bt 0 = 0 then 1 else bt 0, fun i => bt i.succ)
abbrev St (m : ℕ) := (Fin m → ℤ) × ℤ
def initSt {n m : ℕ} (B : Fin m → QMatrix n) : St m :=
  (firstMax (zrank B) 0 (initCands m), 1)
def stepCands (k : ℕ) {n m : ℕ} (st : St m) : List (St m) :=
  (dirInt k m).flatMap fun db => (List.range (n+1)).map fun l =>
    (fun i => db.1 * st.1 i + (l : ℤ) * st.2 * db.2 i, st.2 * db.1)
def stepSt (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (st : St m) : St m :=
  firstMax (fun c => zrank B c.1) st (stepCands k (n := n) st)
def stAt (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) : ℕ → St m
  | 0 => initSt B
  | j+1 => stepSt k B (stAt k B j)
def outZ (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (T : ℕ) : QMatrix n :=
  (zmat B (stAt k B T).1).map (Int.cast : ℤ → ℚ)
def candsAt (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) : ℕ → List (St m)
  | 0 => (initCands m).map fun a => (a, 1)
  | j+1 => stepCands k (n := n) (stAt k B j)
def gram {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (zmat B a).transpose * zmat B a
def Wfun (k N : ℕ) : ℕ := 2 ^ (8 * k + 8) * (N + 2) ^ 2
end Z
end CommutativeRankNC.Approximation
end
end
section
namespace CommutativeRankNC.Approximation
namespace ZR
open Matrix Polynomial
theorem rank_map_field {K L : Type*} [Field K] [Field L] (f : K →+* L) {m : Type*} [Fintype m]
    [DecidableEq m] (M : Matrix m m K) : (M.map f).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form M
  have hV' : IsUnit (V.map f).det := by
    rw [isUnit_iff_isUnit_det] at hV
    have := RingHom.map_det f V
    simp only [RingHom.mapMatrix_apply] at this
    rw [← this]; exact hV.map f
  have hU' : IsUnit (U.map f).det := by
    rw [isUnit_iff_isUnit_det] at hU
    have := RingHom.map_det f U
    simp only [RingHom.mapMatrix_apply] at this
    rw [← this]; exact hU.map f
  have hmap : (V.map f) * (M.map f) * (U.map f) =
      (fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) L) 0 0 0).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    ext i j
    simp only [map_apply, submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;>
      simp [fromBlocks, one_apply, apply_ite f]
  have h1 : (M.map f).rank = ((V.map f) * (M.map f) * (U.map f)).rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ hU', rank_mul_eq_right_of_isUnit_det _ _ hV']
  rw [h1, hmap, rank_submatrix]
  rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, rank_diagonal]
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun i : Fin M.rank ⊕ Fin (Fintype.card m - M.rank) =>
      Sum.elim (fun _ => (1 : L)) (fun _ => (0 : L)) i ≠ 0) = Finset.univ.map Function.Embedding.inl := by
    ext i; rcases i with a | a <;> simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
theorem rank_map_intCast_real {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).rank = (M.map (Int.cast : ℤ → ℚ)).rank := by
  have : M.map (Int.cast : ℤ → ℝ) = (M.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) := by
    ext i j; simp
  rw [this, rank_map_field]
theorem exists_cols {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (d : ℕ) (hd : d = A.rank) :
    ∃ c : Fin d → n, Function.Injective c ∧ (A.submatrix id c).rank = d := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent K (Set.range A.col)
  have hfin : b.Finite := (Set.finite_range _).subset hb
  have : Fintype b := hfin.fintype
  have hcard : b.toFinset.card = d := by
    rw [hd, rank_eq_finrank_span_cols, ← hspan, finrank_span_set_eq_card]
    exact hli
  have hcb : Fintype.card b = d := by rw [← hcard, Set.toFinset_card]
  let eqv : Fin d ≃ b := (Fintype.equivFinOfCardEq hcb).symm
  have hex : ∀ x : b, ∃ j, A.col j = x.1 := fun x => hb x.2
  choose g hg using hex
  refine ⟨fun i => g (eqv i), ?_, ?_⟩
  · intro i j hij
    have : (eqv i).1 = (eqv j).1 := by
      simp only at hij; rw [← hg (eqv i), ← hg (eqv j), hij]
    exact eqv.injective (Subtype.ext this)
  · rw [rank_eq_finrank_span_cols]
    have hr : Set.range (A.submatrix id fun i => g (eqv i)).col = b := by
      ext v; constructor
      · rintro ⟨i, rfl⟩
        have := hg (eqv i)
        have h2 : (A.submatrix id fun i => g (eqv i)).col i = A.col (g (eqv i)) := by
          ext r; simp [col_apply]
        rw [h2, this]; exact (eqv i).2
      · intro hv
        refine ⟨eqv.symm ⟨v, hv⟩, ?_⟩
        ext r
        have := congrFun (hg ⟨v, hv⟩) r
        simpa [col_apply] using this
    rw [hr, finrank_span_set_eq_card hli, hcard]
theorem det_ne_zero_of_rank_eq {K : Type*} [Field K] {d : ℕ} (S : Matrix (Fin d) (Fin d) K)
    (h : S.rank = d) : S.det ≠ 0 := by
  have hsurj : Function.Surjective S.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.rank] at h; rw [h]; simp
  have hu : IsUnit S := mulVec_surjective_iff_isUnit.1 hsurj
  exact ((isUnit_iff_isUnit_det S).1 hu).ne_zero
theorem exists_minor {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ rows cols : Fin A.rank → Fin n, Function.Injective rows ∧ Function.Injective cols ∧
      (A.submatrix rows cols).det ≠ 0 := by
  obtain ⟨c, hc, hrc⟩ := exists_cols A A.rank rfl
  set A' := A.submatrix id c
  have ht : A'ᵀ.rank = A.rank := by rw [rank_transpose, hrc]
  obtain ⟨r, hr, hrr⟩ := exists_cols A'ᵀ A.rank ht.symm
  refine ⟨r, c, hr, hc, ?_⟩
  have : (A'ᵀ.submatrix id r) = (A.submatrix r c)ᵀ := by ext i j; rfl
  rw [this] at hrr
  rw [← det_transpose]
  apply det_ne_zero_of_rank_eq
  exact hrr
theorem rank_ge_of_minor {K : Type*} [Field K] {n d : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (rows cols : Fin d → Fin n) (h : (A.submatrix rows cols).det ≠ 0) : d ≤ A.rank := by
  have := rank_submatrix_le A rows cols
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at this
  exact this
theorem foldl_max_eq (l : List ℕ) (r a : ℕ) (har : a ≤ r) (hl : ∀ x ∈ l, x ≤ r) (hr : r ∈ l ∨ a = r) :
    l.foldl max a = r := by
  induction l generalizing a with
  | nil => simp at hr ⊢; omega
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : x ≤ r := hl x (by simp)
    apply ih
    · exact max_le har hx
    · intro y hy; exact hl y (by simp [hy])
    · rcases hr with h | h
      · rcases List.mem_cons.1 h with h | h
        · right; subst h; exact max_eq_right har
        · left; exact h
      · right; subst h; exact max_eq_left hx
end ZR
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace ZR
open Matrix Polynomial
theorem crev_coeff {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (G : Matrix (Fin n) (Fin n) R)
    (d : ℕ) : G.charpolyRev.coeff d = G.charpoly.coeff (revAt n d) := by
  rw [← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem crev_coeff_map {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    ((G.charpolyRev.coeff d : ℤ) : ℝ) = (G.map (Int.cast : ℤ → ℝ)).charpolyRev.coeff d := by
  rw [crev_coeff, crev_coeff]
  have : G.map (Int.cast : ℤ → ℝ) = G.map (Int.castRingHom ℝ) := rfl
  rw [this, charpoly_map, coeff_map]; rfl
theorem crev_coeff_herm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsHermitian) (d : ℕ) :
    G.charpolyRev.coeff d =
      (-1) ^ d * ∑ t ∈ Finset.powersetCard d Finset.univ, ∏ i ∈ t, hG.eigenvalues i := by
  rw [crev_coeff, hG.charpoly_eq]
  have hprod : (∏ i, (X - C ((hG.eigenvalues i : ℝ) : ℝ))) =
      ((Finset.univ.val.map hG.eigenvalues).map (fun t => X - C t)).prod := by
    rw [Multiset.map_map]; rfl
  simp only [RCLike.ofReal_real_eq_id, id] at hprod ⊢
  rw [hprod]
  by_cases hd : d ≤ n
  · rw [revAt_le hd, Multiset.prod_X_sub_C_coeff]
    · simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
      rw [Nat.sub_sub_self hd, Finset.esymm_map_val]
    · simp
  · push Not at hd
    have hrev : revAt n d = d := revAt_eq_self_of_lt hd
    rw [hrev, Finset.powersetCard_eq_empty.2 (by simpa using hd), Finset.sum_empty, mul_zero]
    apply coeff_eq_zero_of_natDegree_lt
    rw [← hprod]
    have := charpoly_natDegree_eq_dim G
    rw [hG.charpoly_eq] at this
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [this, Fintype.card_fin]; exact hd
section gram
variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
theorem gram_real_eq : (M.transpose * M).map (Int.cast : ℤ → ℝ) =
    (M.map (Int.cast : ℤ → ℝ))ᴴ * M.map (Int.cast : ℤ → ℝ) := by
  rw [conjTranspose_eq_transpose_of_trivial]
  have : (Mᵀ * M).map (Int.cast : ℤ → ℝ) = (Mᵀ * M).map (Int.castRingHom ℝ) := rfl
  rw [this, Matrix.map_mul, transpose_map]; rfl
theorem gram_psd : ((M.transpose * M).map (Int.cast : ℤ → ℝ)).PosSemidef := by
  rw [gram_real_eq]; exact posSemidef_conjTranspose_mul_self _
theorem rank_iff_crev (d : ℕ) :
    (M.transpose * M).charpolyRev.coeff d ≠ 0 ↔ d ≤ (M.map (Int.cast : ℤ → ℚ)).rank := by
  classical
  set G := (M.transpose * M).map (Int.cast : ℤ → ℝ)
  have hP := gram_psd M
  have hH : G.IsHermitian := hP.isHermitian
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hP.eigenvalues_nonneg i
  have hcast : (M.transpose * M).charpolyRev.coeff d ≠ 0 ↔
      ((M.transpose * M).charpolyRev.coeff d : ℝ) ≠ 0 := by
    rw [Int.cast_ne_zero]
  rw [hcast, crev_coeff_map, crev_coeff_herm G hH d]
  have hrank : (M.map (Int.cast : ℤ → ℚ)).rank =
      (Finset.univ.filter fun i => hH.eigenvalues i ≠ 0).card := by
    rw [← rank_map_intCast_real, ← rank_transpose_mul_self, ← Fintype.card_subtype,
      ← hH.rank_eq_card_non_zero_eigs]
    congr 1
    show _ = (Mᵀ * M).map (Int.castRingHom ℝ)
    rw [Matrix.map_mul, transpose_map]; rfl
  rw [hrank, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (by norm_num))]
  constructor
  · intro h
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_powersetCard] at ht
    rw [← ht.2]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.prod_ne_zero_iff.1 hne i hi
  · intro h
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h
    have hpos : 0 < ∏ i ∈ t, hH.eigenvalues i := by
      apply Finset.prod_pos
      intro i hi
      have := hts hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact lt_of_le_of_ne (hnn i) (Ne.symm this)
    apply ne_of_gt
    refine lt_of_lt_of_le hpos ?_
    apply Finset.single_le_sum (f := fun t => ∏ i ∈ t, hH.eigenvalues i)
    · intro s _; exact Finset.prod_nonneg fun i _ => hnn i
    · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, htc⟩
theorem crev_bound (d : ℕ) :
    |(M.transpose * M).charpolyRev.coeff d| ≤ (1 + (M.transpose * M).trace) ^ n := by
  classical
  set G := (M.transpose * M).map (Int.cast : ℤ → ℝ)
  have hP := gram_psd M
  have hH : G.IsHermitian := hP.isHermitian
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hP.eigenvalues_nonneg i
  have htr : (((M.transpose * M).trace : ℤ) : ℝ) = ∑ i, hH.eigenvalues i := by
    have := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this]
    simp only [G, Matrix.trace, diag, map_apply]; push_cast; rfl
  have key : (|(M.transpose * M).charpolyRev.coeff d| : ℝ) ≤ (1 + ∑ i, hH.eigenvalues i) ^ n := by
    rw [crev_coeff_map, crev_coeff_herm G hH d, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    have hE : 0 ≤ ∑ t ∈ Finset.powersetCard d Finset.univ, ∏ i ∈ t, hH.eigenvalues i :=
      Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun i _ => hnn i
    rw [abs_of_nonneg hE]
    calc ∑ t ∈ Finset.powersetCard d Finset.univ, ∏ i ∈ t, hH.eigenvalues i
        ≤ ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ t, hH.eigenvalues i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 ht).1)
          intro s _ _; exact Finset.prod_nonneg fun i _ => hnn i
      _ = ∏ i, (1 + hH.eigenvalues i) := (Finset.prod_one_add _).symm
      _ ≤ ∏ _i : Fin n, (1 + ∑ i, hH.eigenvalues i) := by
          apply Finset.prod_le_prod
          · intro i _; linarith [hnn i]
          · intro i _
            have := Finset.single_le_sum (f := hH.eigenvalues) (fun j _ => hnn j)
              (Finset.mem_univ i)
            linarith
      _ = (1 + ∑ i, hH.eigenvalues i) ^ n := by simp
  rw [← htr] at key
  exact_mod_cast key
end gram
end ZR
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace Z
open Matrix
theorem minorRank_eq_rank {n : ℕ} (A : QMatrix n) : minorRank A = A.rank := by
  classical
  unfold minorRank
  have hle : A.rank ≤ n := by
    have := Matrix.rank_le_card_width A; simpa using this
  apply ZR.foldl_max_eq _ _ _ (Nat.zero_le _)
  · intro x hx
    rw [List.mem_filter, decide_eq_true_iff] at hx
    obtain ⟨r, c, -, -, h⟩ := hx.2
    exact ZR.rank_ge_of_minor A r c h
  · left
    rw [List.mem_filter, decide_eq_true_iff, List.mem_range]
    exact ⟨by omega, ZR.exists_minor A⟩
theorem rank_smul_ne {n : ℕ} (c : ℚ) (hc : c ≠ 0) (A : QMatrix n) : (c • A).rank = A.rank := by
  have : c • A = (c • (1 : QMatrix n)) * A := by rw [smul_mul_assoc, one_mul]
  rw [this, rank_mul_eq_right_of_isUnit_det]
  rw [det_smul, det_one, mul_one]
  exact (pow_ne_zero _ hc).isUnit
theorem denProd_pos {n m : ℕ} (B : Fin m → QMatrix n) : 0 < denProd B := by
  unfold denProd
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun u _ => Finset.prod_pos fun v _ =>
    (B i u v).den_pos
theorem den_dvd {n m : ℕ} (B : Fin m → QMatrix n) (i : Fin m) (u v : Fin n) :
    (B i u v).den ∣ denProd B := by
  unfold denProd
  exact (Finset.dvd_prod_of_mem (fun v => (B i u v).den) (Finset.mem_univ v)).trans
    ((Finset.dvd_prod_of_mem (fun u => ∏ v, (B i u v).den) (Finset.mem_univ u)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ u, ∏ v, (B i u v).den) (Finset.mem_univ i)))
theorem Bint_cast {n m : ℕ} (B : Fin m → QMatrix n) (i : Fin m) :
    (Bint B i).map (Int.cast : ℤ → ℚ) = (denProd B : ℚ) • B i := by
  ext u v
  simp only [map_apply, Bint, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨c, hc⟩ := den_dvd B i u v
  rw [hc, Nat.mul_div_cancel_left _ (B i u v).den_pos]
  push_cast
  rw [show ((B i u v).den : ℚ) * (c : ℚ) * B i u v = c * (B i u v * (B i u v).den) by ring,
    Rat.mul_den_eq_num]
  ring
theorem zmat_cast {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℤ) :
    (zmat B a).map (Int.cast : ℤ → ℚ) = (denProd B : ℚ) • pencilEval B (fun i => (a i : ℚ)) := by
  unfold zmat pencilEval
  ext u v
  simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun (congrFun (Bint_cast B i) u) v
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]; ring
def Phi {n m : ℕ} (B : Fin m → QMatrix n) (st : St m) (A : QMatrix n) : Prop :=
  st.2 ≠ 0 ∧ pencilEval B (fun i => (st.1 i : ℚ)) = (st.2 : ℚ) • A
theorem zrank_of_Phi {n m : ℕ} (B : Fin m → QMatrix n) (st : St m) (A : QMatrix n)
    (h : Phi B st A) : zrank B st.1 = minorRank A := by
  unfold zrank
  rw [zmat_cast, h.2, smul_smul, rank_smul_ne, minorRank_eq_rank]
  exact mul_ne_zero (by exact_mod_cast (denProd_pos B).ne') (by exact_mod_cast h.1)
theorem zrank_of_Phi' {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℤ) (s : ℤ) (A : QMatrix n)
    (h : Phi B (a, s) A) : zrank B a = minorRank A := zrank_of_Phi B (a, s) A h
theorem fold_rel {α β : Type} (ra : α → ℕ) (rb : β → ℕ) (R : α → β → Prop)
    (hR : ∀ x y, R x y → ra x = rb y) (la : List α) (lb : List β) (hl : List.Forall₂ R la lb) :
    ∀ x y, R x y → R (la.foldl (fun best c => if ra best < ra c then c else best) x)
      (lb.foldl (fun best c => if rb best < rb c then c else best) y) := by
  induction hl with
  | nil => intro x y h; exact h
  | @cons a b la lb hab _ ih =>
    intro x y h
    simp only [List.foldl_cons]
    apply ih
    rw [hR x y h, hR a b hab]
    split_ifs
    · exact hab
    · exact h
theorem firstMax_rel {n m : ℕ} (B : Fin m → QMatrix n) {α : Type} (ra : α → ℕ)
    (R : α → QMatrix n → Prop) (hR : ∀ x y, R x y → ra x = minorRank y)
    (la : List α) (lb : List (QMatrix n)) (hl : List.Forall₂ R la lb) (d : α)
    (hd : lb = [] → R d 0) :
    R (firstMax ra d la) (firstMaxRank lb) := by
  cases hl with
  | nil => exact hd rfl
  | cons hab ht =>
    unfold firstMax firstMaxRank
    exact fold_rel ra minorRank R hR _ _ ht _ _ hab
theorem forall₂_flatMap {α β γ δ : Type} (R : α → β → Prop) (S : γ → δ → Prop)
    (f : α → List γ) (g : β → List δ) (l1 : List α) (l2 : List β) (h : List.Forall₂ R l1 l2)
    (hfg : ∀ x y, R x y → List.Forall₂ S (f x) (g y)) :
    List.Forall₂ S (l1.flatMap f) (l2.flatMap g) := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (hfg _ _ hab) ih
theorem range_bind_cast {R : Type} [NatCast R] (l : List ℕ) :
    (l >>= fun a => pure (a : R)) = l.map (fun a => (a : R)) := by simp
theorem forall₂_map_map {α β γ : Type} (R : β → γ → Prop) (f : α → β) (g : α → γ) (l : List α)
    (h : ∀ x ∈ l, R (f x) (g x)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons]
    exact List.Forall₂.cons (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem forall₂_range_cast {β γ : Type} (R : β → γ → Prop) (f : ℤ → β) (g : ℚ → γ) (l : List ℕ)
    (h : ∀ x ∈ l, R (f x) (g x)) :
    List.Forall₂ R (List.map f (l >>= fun a => pure (a : ℤ)))
      (List.map g (l >>= fun a => pure (a : ℚ))) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    show List.Forall₂ R (f a :: List.map f (l >>= fun a => pure (a : ℤ)))
      (g a :: List.map g (l >>= fun a => pure (a : ℚ)))
    exact List.Forall₂.cons (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem range_bind_ne_nil {γ : Type} (g : ℚ → γ) (n : ℕ) :
    List.map g (List.range (n+1) >>= fun a => pure (a : ℚ)) ≠ [] := by
  rw [List.range_succ_eq_map]
  exact List.cons_ne_nil _ _
def Rd {m : ℕ} (db : ℤ × (Fin m → ℤ)) (b : Fin m → ℚ) : Prop :=
  db.1 ≠ 0 ∧ ∀ i, b i = (db.2 i : ℚ) / (db.1 : ℚ)
theorem dir_rel (k m : ℕ) : List.Forall₂ Rd (dirInt k m) (directionList k m) := by
  unfold dirInt directionList
  apply forall₂_flatMap (· = ·) _ _ _ _ _ (List.forall₂_same.2 fun _ _ => rfl)
  rintro x y rfl
  apply forall₂_map_map
  intro s _
  dsimp only
  refine ⟨by split_ifs with h <;> simp_all, fun i => ?_⟩
  unfold directionFromSum
  split_ifs with h <;> simp [h]
theorem Phi_init {n m : ℕ} (B : Fin m → QMatrix n) : Phi B (initSt B) (initialMatrix B) := by
  unfold initSt initialMatrix
  have := firstMax_rel B (zrank B) (fun a A => Phi B (a, 1) A)
    (fun x y h => zrank_of_Phi' B x 1 y h) (initCands m)
    ((signList m 4).map fun e => pencilEval B (fun i => signValue (e i))) ?_ 0 ?_
  · exact this
  · unfold initCands
    apply forall₂_map_map
    intro e _
    refine ⟨one_ne_zero, ?_⟩
    simp only [Int.cast_one, one_smul]
    congr 1; funext i
    unfold signValue; split_ifs <;> simp
  · intro _
    refine ⟨one_ne_zero, ?_⟩
    simp [pencilEval]
theorem Phi_step (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (st : St m) (A : QMatrix n)
    (h : Phi B st A) : Phi B (stepSt k B st) (updateMatrix k B A) := by
  unfold stepSt updateMatrix
  refine firstMax_rel B (fun c : St m => zrank B c.1) (Phi B) (fun x y h => zrank_of_Phi B x y h)
    _ _ ?_ st ?_
  · unfold stepCands
    apply forall₂_flatMap Rd _ _ _ _ _ (dir_rel k m)
    rintro ⟨dd, bb⟩ b ⟨hdd, hb⟩
    apply forall₂_range_cast
    intro l _
    refine ⟨mul_ne_zero h.1 hdd, ?_⟩
    have hb' : b = fun i => (bb i : ℚ) / (dd : ℚ) := funext hb
    have hd : (dd : ℚ) ≠ 0 := by exact_mod_cast hdd
    simp only [pencilEval] at h ⊢
    have h2 := h.2
    simp only [hb', Finset.smul_sum, smul_add, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      add_smul, Finset.sum_add_distrib, smul_smul]
    have h2' : ∑ i, (st.1 i : ℚ) • B i = (st.2 : ℚ) • A := h2
    rw [show ∑ x, ((dd : ℚ) * (st.1 x : ℚ)) • B x = (dd : ℚ) • ∑ x, (st.1 x : ℚ) • B x by
      rw [Finset.smul_sum]; simp_rw [smul_smul]]
    rw [h2', smul_smul]
    congr 1
    · rw [mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; field_simp
  · intro hnil
    exfalso
    have hdir : directionList k m ≠ [] := by
      unfold directionList
      rw [Ne, List.flatMap_eq_nil_iff]; push Not
      refine ⟨0, List.mem_range.2 (pow_pos (by unfold seedCard fieldCard; positivity) _), ?_⟩
      simp
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hdir
    rw [List.flatMap_eq_nil_iff] at hnil
    exact range_bind_ne_nil _ n (hnil b hb)
theorem Phi_stAt (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (j : ℕ) :
    Phi B (stAt k B j) (iterateMatrix k B j) := by
  induction j with
  | zero => exact Phi_init B
  | succ j ih => exact Phi_step k B _ _ ih
theorem bridge_aux (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (T : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ outZ k B T = s • iterateMatrix k B T := by
  have h := Phi_stAt k B T
  refine ⟨(denProd B : ℚ) * (stAt k B T).2, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast (denProd_pos B).ne') (by exact_mod_cast h.1)
  · unfold outZ
    rw [zmat_cast, h.2, smul_smul]
end Z
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace Z
open Matrix QAlgorithms.LocalHamiltonian
def bsz {n m : ℕ} (B : Fin m → QMatrix n) : ℕ :=
  ∑ i, ∑ u, ∑ v, ((B i u v).num.natAbs.size + (B i u v).den.size)
theorem encBin_length (x : ℕ) : (encBin x).length = 2 * x.size + 2 := by
  unfold encBin
  rw [List.length_append, List.length_flatMap, ← Nat.size_eq_bits_len]
  simp only [List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]; ring
theorem encRat_length_ge (q : ℚ) : q.num.natAbs.size + q.den.size ≤ (encRat q).length := by
  unfold encRat encInt
  simp only [List.length_append, encBin_length]
  split_ifs <;> simp <;> omega
theorem list_sum_finRange {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm
theorem bsz_le {n m : ℕ} (B : Fin m → QMatrix n) :
    bsz B + n + m + 2 ≤ (encodeInput B).length := by
  unfold encodeInput encodeEntries bsz
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.length_flatMap, list_sum_finRange]
  have : ∑ i : Fin m, ∑ u : Fin n, ∑ v : Fin n,
      ((B i u v).num.natAbs.size + (B i u v).den.size) ≤
      ∑ i : Fin m, ∑ u : Fin n, ∑ v : Fin n, (encRat (B i u v)).length :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      encRat_length_ge _
  omega
theorem le_triple {n m : ℕ} (f : Fin m → Fin n → Fin n → ℕ) (i : Fin m) (u v : Fin n) :
    f i u v ≤ ∑ i, ∑ u, ∑ v, f i u v :=
  (Finset.single_le_sum (f := fun v => f i u v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
    ((Finset.single_le_sum (f := fun u => ∑ v, f i u v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans
      (Finset.single_le_sum (f := fun i => ∑ u, ∑ v, f i u v) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)))
theorem denProd_le {n m : ℕ} (B : Fin m → QMatrix n) :
    denProd B ≤ 2 ^ ∑ i, ∑ u, ∑ v, (B i u v).den.size := by
  unfold denProd
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod' ; intro i _
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod' ; intro u _
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod' ; intro v _
  exact (Nat.lt_size_self _).le
theorem Bint_bound {n m : ℕ} (B : Fin m → QMatrix n) (i : Fin m) (u v : Fin n) :
    |Bint B i u v| ≤ 2 ^ bsz B := by
  have h1 : (B i u v).num.natAbs ≤ 2 ^ (B i u v).num.natAbs.size := (Nat.lt_size_self _).le
  have h2 : denProd B / (B i u v).den ≤ 2 ^ ∑ i, ∑ u, ∑ v, (B i u v).den.size :=
    (Nat.div_le_self _ _).trans (denProd_le B)
  have h3 : (B i u v).num.natAbs.size + ∑ i, ∑ u, ∑ v, (B i u v).den.size ≤ bsz B := by
    unfold bsz
    have := le_triple (fun i u v => (B i u v).num.natAbs.size) i u v
    simp only [Finset.sum_add_distrib]
    omega
  have hn : (B i u v).num.natAbs * (denProd B / (B i u v).den) ≤ 2 ^ bsz B := by
    calc _ ≤ 2 ^ (B i u v).num.natAbs.size * 2 ^ ∑ i, ∑ u, ∑ v, (B i u v).den.size :=
          Nat.mul_le_mul h1 h2
      _ = 2 ^ ((B i u v).num.natAbs.size + ∑ i, ∑ u, ∑ v, (B i u v).den.size) := by
          rw [pow_add]
      _ ≤ 2 ^ bsz B := Nat.pow_le_pow_right (by norm_num) h3
  unfold Bint
  rw [abs_mul, Int.abs_natCast, ← Int.natCast_natAbs]
  exact_mod_cast hn
def Inv (k n j : ℕ) {m : ℕ} (st : St m) : Prop :=
  |st.2| ≤ (k : ℤ) ^ j ∧ ∀ i, |st.1 i| ≤ (1 + (j : ℤ) * n) * (k : ℤ) ^ j
theorem subsetSignSum_abs (k s t sub : ℕ) (i : Fin s) : |subsetSignSum k s t sub i| ≤ k := by
  unfold subsetSignSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ Finset.range k, |(if sub.testBit j then
      (if signSeed s 4 ((t / seedCard s 4 ^ j) % seedCard s 4) i then (-1 : ℤ) else 1) else 0)| ≤ 1 := by
    intro j _; split_ifs <;> simp
  refine (Finset.sum_le_sum this).trans ?_
  simp
theorem dirInt_bound (k m : ℕ) (hk : 1 ≤ k) (db : ℤ × (Fin m → ℤ)) (h : db ∈ dirInt k m) :
    |db.1| ≤ k ∧ ∀ i, |db.2 i| ≤ k := by
  simp [dirInt] at h
  obtain ⟨a, -, b, -, rfl⟩ := h
  refine ⟨?_, fun i => subsetSignSum_abs _ _ _ _ _⟩
  dsimp only
  split_ifs
  · simp; exact_mod_cast hk
  · exact subsetSignSum_abs _ _ _ _ _
theorem Inv_step (k : ℕ) (hk : 1 ≤ k) {n m : ℕ} (j : ℕ) (st : St m) (h : Inv k n j st) :
    ∀ c ∈ stepCands k (n := n) st, Inv k n (j+1) c := by
  intro c hc
  simp [stepCands] at hc
  obtain ⟨a, b, hab, l, hl, rfl⟩ := hc
  obtain ⟨ha, hb⟩ := dirInt_bound k m hk _ hab
  simp only at ha hb
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hkj : (0 : ℤ) ≤ (k : ℤ) ^ j := by positivity
  constructor
  · dsimp only
    rw [abs_mul, pow_succ]
    exact mul_le_mul h.1 ha (abs_nonneg _) hkj
  · intro i
    dsimp only
    have h1 : |a * st.1 i| ≤ k * ((1 + (j : ℤ) * n) * (k : ℤ) ^ j) := by
      rw [abs_mul]; exact mul_le_mul ha (h.2 i) (abs_nonneg _) hk0
    have h2 : |(l : ℤ) * st.2 * b i| ≤ n * (k : ℤ) ^ j * k := by
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have : (l : ℤ) ≤ n := by exact_mod_cast hl
      exact mul_le_mul (mul_le_mul this h.1 (abs_nonneg _) (by positivity)) (hb i) (abs_nonneg _)
        (by positivity)
    calc |a * st.1 i + (l : ℤ) * st.2 * b i| ≤ |a * st.1 i| + |(l : ℤ) * st.2 * b i| :=
          abs_add_le _ _
      _ ≤ k * ((1 + (j : ℤ) * n) * (k : ℤ) ^ j) + n * (k : ℤ) ^ j * k := add_le_add h1 h2
      _ = (1 + ((j + 1 : ℕ) : ℤ) * n) * (k : ℤ) ^ (j + 1) := by push_cast; ring
theorem Inv_mono (k : ℕ) (hk : 1 ≤ k) {n m : ℕ} (j j' : ℕ) (hj : j ≤ j') (st : St m)
    (h : Inv k n j st) : Inv k n j' st := by
  have hkk : (k : ℤ) ^ j ≤ (k : ℤ) ^ j' := pow_le_pow_right₀ (by exact_mod_cast hk) hj
  have hjj : (1 + (j : ℤ) * n) ≤ 1 + (j' : ℤ) * n := by
    have : (j : ℤ) ≤ j' := by exact_mod_cast hj
    nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n)]
  refine ⟨h.1.trans hkk, fun i => (h.2 i).trans ?_⟩
  exact mul_le_mul hjj hkk (by positivity) (by positivity)
theorem foldl_mem {α : Type} (r : α → ℕ) (xs : List α) (x : α) :
    xs.foldl (fun best c => if r best < r c then c else best) x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    by_cases h : r x < r y
    · rw [if_pos h]
      rcases List.mem_cons.1 (ih y) with h' | h' <;> simp [h']
    · rw [if_neg h]
      rcases List.mem_cons.1 (ih x) with h' | h' <;> simp [h']
theorem firstMax_mem {α : Type} (r : α → ℕ) (d : α) (l : List α) :
    firstMax r d l = d ∨ firstMax r d l ∈ l := by
  cases l with
  | nil => left; rfl
  | cons x xs => right; exact foldl_mem r xs x
theorem initCands_bound (m : ℕ) (a : Fin m → ℤ) (h : a ∈ initCands m) (i : Fin m) : |a i| ≤ 1 := by
  simp [initCands] at h
  obtain ⟨e, -, rfl⟩ := h
  dsimp only
  split_ifs <;> simp
theorem Inv_stAt (k : ℕ) (hk : 1 ≤ k) {n m : ℕ} (B : Fin m → QMatrix n) :
    ∀ j, Inv k n j (stAt k B j) := by
  intro j
  induction j with
  | zero =>
    refine ⟨by simp [stAt, initSt], fun i => ?_⟩
    simp only [stAt, initSt, CharP.cast_eq_zero, zero_mul, add_zero, pow_zero, mul_one]
    rcases firstMax_mem (zrank B) 0 (initCands m) with h | h
    · rw [h]; simp
    · exact initCands_bound m _ h i
  | succ j ih =>
    show Inv k n (j+1) (stepSt k B (stAt k B j))
    unfold stepSt
    rcases firstMax_mem (fun c : St m => zrank B c.1) (stAt k B j) (stepCands k (n := n) (stAt k B j))
      with h | h
    · rw [h]; exact Inv_mono k hk j (j+1) (by omega) _ ih
    · exact Inv_step k hk j _ ih _ h
theorem Inv_candsAt (k : ℕ) (hk : 1 ≤ k) {n m : ℕ} (B : Fin m → QMatrix n) :
    ∀ j, ∀ c ∈ candsAt k B j, Inv k n j c := by
  intro j c hc
  cases j with
  | zero =>
    simp only [candsAt, List.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    refine ⟨by simp, fun i => ?_⟩
    simpa using initCands_bound m a ha i
  | succ j => exact Inv_step k hk j _ (Inv_stAt k hk B j) c hc
theorem zmat_bound {n m : ℕ} (B : Fin m → QMatrix n) (a : Fin m → ℤ) (X : ℤ)
    (ha : ∀ i, |a i| ≤ X) (u v : Fin n) : |zmat B a u v| ≤ m * X * 2 ^ bsz B := by
  unfold zmat
  rw [Matrix.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Finset.univ, |(a i • Bint B i) u v| ≤ X * 2 ^ bsz B := by
    intro i _
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul (ha i) (Bint_bound B i u v) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]
theorem trace_gram_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (Y : ℤ) (hY : ∀ u v, |M u v| ≤ Y) :
    (M.transpose * M).trace ≤ n * n * Y ^ 2 ∧ 0 ≤ (M.transpose * M).trace := by
  have hd : ∀ u, (M.transpose * M) u u = ∑ w, M w u ^ 2 := by
    intro u; simp [Matrix.mul_apply, sq]
  unfold Matrix.trace
  simp only [Matrix.diag, hd]
  constructor
  · have : ∀ u ∈ Finset.univ, ∑ w, M w u ^ 2 ≤ ∑ _w : Fin n, Y ^ 2 := by
      intro u _
      apply Finset.sum_le_sum; intro w _
      have := hY w u
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine (Finset.sum_le_sum this).trans ?_
    simp; ring_nf; rfl
  · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => sq_nonneg _
end Z
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace Z
theorem num_bound (k N n : ℕ) (hk : 1 ≤ k) (hn : n ≤ N) :
    n * (2 * n + 2 * (N + (k + 1) * roundSchedule k N) + 1) < Wfun k N ∧
      N + (k + 1) * roundSchedule k N + 1 < Wfun k N := by
  set T := roundSchedule k N with hTdef
  set P := 2 ^ (8 * k) with hPdef
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hW : Wfun k N = 256 * P * (N + 2) ^ 2 := by
    unfold Wfun; rw [hPdef, pow_add]; ring
  have h50 : 50 ^ k ≤ 2 ^ (6 * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
  have hlog : Nat.log2 (k * N + 1) + 1 ≤ k * (N + 2) := by
    have := Nat.log2_le_self (k * N + 1)
    nlinarith
  have hkk : k * (k + 1) ≤ 2 ^ (2 * k) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul h1.le h1
  have hT : (k + 1) * T ≤ 2 * P * (N + 2) := by
    rw [hTdef]; unfold roundSchedule
    calc (k + 1) * (2 * 50 ^ k * (Nat.log2 (k * N + 1) + 1))
        ≤ (k + 1) * (2 * 2 ^ (6 * k) * (k * (N + 2))) := by gcongr
      _ = 2 * (k * (k + 1)) * 2 ^ (6 * k) * (N + 2) := by ring
      _ ≤ 2 * 2 ^ (2 * k) * 2 ^ (6 * k) * (N + 2) := by gcongr
      _ = 2 * P * (N + 2) := by rw [hPdef, mul_assoc 2, ← pow_add]; ring_nf
  rw [hW]
  constructor
  · calc n * (2 * n + 2 * (N + (k + 1) * T) + 1)
        ≤ N * (2 * N + 2 * (N + 2 * P * (N + 2)) + 1) := by
          apply Nat.mul_le_mul hn; omega
      _ < 256 * P * (N + 2) ^ 2 := by
          nlinarith [Nat.mul_le_mul_right ((N + 2) * (N + 2)) hP1]
  · nlinarith [Nat.mul_le_mul_right ((N + 2) * (N + 2)) hP1]
theorem bounds_proof (k : ℕ) (hk : 0 < k) {n m : ℕ} (B : Fin m → QMatrix n) :
    let N := (encodeInput B).length
    let W := Wfun k N
    (∀ j ≤ roundSchedule k N, ∀ c ∈ candsAt k B j, ∀ d,
        |(gram B c.1).charpolyRev.coeff d| < 2 ^ W) ∧
    (∀ u v, 2 * |zmat B (stAt k B (roundSchedule k N)).1 u v| < 2 ^ W) := by
  intro N W
  have hk1 : 1 ≤ k := hk
  set T := roundSchedule k N with hTdef
  set S := bsz B with hSdef
  have hNS : S + n + m + 2 ≤ N := bsz_le B
  set e := N + (k + 1) * T with hedef
  obtain ⟨hnum1, hnum2⟩ := num_bound k N n hk1 (by omega)
  set Ynat : ℕ := m * ((1 + T * n) * k ^ T) * 2 ^ S with hYdef
  have hYe : Ynat ≤ 2 ^ e := by
    have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    have h2 : 1 + T * n ≤ 2 ^ T * 2 ^ n := by
      have a1 : 1 + T ≤ 2 ^ T := by have := @Nat.lt_two_pow_self T; omega
      have a2 : 1 + n ≤ 2 ^ n := by have := @Nat.lt_two_pow_self n; omega
      calc 1 + T * n ≤ (1 + T) * (1 + n) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul a1 a2
    have h3 : k ^ T ≤ 2 ^ (k * T) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le T
    calc Ynat ≤ 2 ^ m * ((2 ^ T * 2 ^ n) * 2 ^ (k * T)) * 2 ^ S := by
          rw [hYdef]; gcongr
      _ = 2 ^ (m + T + n + k * T + S) := by simp only [pow_add]; ring
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by rw [hedef]; nlinarith)
  have hzb : ∀ a : Fin m → ℤ, (∀ i, |a i| ≤ (1 + (T : ℤ) * n) * (k : ℤ) ^ T) →
      ∀ u v, |zmat B a u v| ≤ (Ynat : ℤ) := by
    intro a ha u v
    have := zmat_bound B a _ ha u v
    rw [hYdef]; push_cast; exact this
  constructor
  · intro j hj c hc d
    have hinv := Inv_mono k hk1 j T hj c (Inv_candsAt k hk1 B j c hc)
    have hY := hzb c.1 hinv.2
    obtain ⟨htr, htr0⟩ := trace_gram_bound (zmat B c.1) (Ynat : ℤ) hY
    have hc1 := ZR.crev_bound (zmat B c.1) d
    have hpow : (1 + ((zmat B c.1).transpose * zmat B c.1).trace) ^ n ≤
        ((2 : ℤ) ^ (2 * n + 2 * e + 1)) ^ n := by
      apply pow_le_pow_left₀ (by linarith)
      have hnn : n * n ≤ 2 ^ (2 * n) := by
        rw [two_mul, pow_add]; exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      have hY2 : Ynat ^ 2 ≤ 2 ^ (2 * e) := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hYe 2
      have : 1 + n * n * Ynat ^ 2 ≤ 2 ^ (2 * n + 2 * e + 1) := by
        have h0 : n * n * Ynat ^ 2 ≤ 2 ^ (2 * n) * 2 ^ (2 * e) := Nat.mul_le_mul hnn hY2
        have h1 : 1 ≤ 2 ^ (2 * n) * 2 ^ (2 * e) := Nat.one_le_iff_ne_zero.2 (by positivity)
        calc 1 + n * n * Ynat ^ 2 ≤ 2 ^ (2 * n) * 2 ^ (2 * e) + 2 ^ (2 * n) * 2 ^ (2 * e) := by
              linarith
          _ = 2 ^ (2 * n + 2 * e + 1) := by rw [pow_succ, pow_add]; ring
      have hc : ((1 + n * n * Ynat ^ 2 : ℕ) : ℤ) ≤ ((2 ^ (2 * n + 2 * e + 1) : ℕ) : ℤ) := by
        exact_mod_cast this
      push_cast at hc
      unfold gram at *
      linarith
    have hfin : ((2 : ℤ) ^ (2 * n + 2 * e + 1)) ^ n < 2 ^ W := by
      rw [← pow_mul]
      apply pow_lt_pow_right₀ (by norm_num)
      rw [mul_comm]; exact hnum1
    unfold gram
    exact lt_of_le_of_lt (hc1.trans hpow) hfin
  · intro u v
    have hinv := Inv_stAt k hk1 B T
    have hY := hzb _ hinv.2 u v
    have : (2 : ℤ) * Ynat ≤ 2 ^ (e + 1) := by
      rw [pow_succ, mul_comm]; exact_mod_cast Nat.mul_le_mul_right 2 hYe
    have hlt : (2 : ℤ) ^ (e + 1) < 2 ^ W := pow_lt_pow_right₀ (by norm_num) hnum2
    linarith
theorem bridge_proof (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (T : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ outZ k B T = s • iterateMatrix k B T := bridge_aux k B T
theorem rank_iff_charpolyRev_proof {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    (M.transpose * M).charpolyRev.coeff d ≠ 0 ↔ d ≤ (M.map (Int.cast : ℤ → ℚ)).rank :=
  ZR.rank_iff_crev M d
end Z
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.Z

theorem bridge (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (T : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ outZ k B T = s • iterateMatrix k B T  :=
  @CommutativeRankNC.Approximation.Z.bridge_proof k n m B T
theorem rank_iff_charpolyRev {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) :
    (M.transpose * M).charpolyRev.coeff d ≠ 0 ↔ d ≤ (M.map (Int.cast : ℤ → ℚ)).rank  :=
  @CommutativeRankNC.Approximation.Z.rank_iff_charpolyRev_proof n M d
theorem bounds (k : ℕ) (hk : 0 < k) {n m : ℕ} (B : Fin m → QMatrix n) :
    let N := (encodeInput B).length
    let W := Wfun k N
    (∀ j ≤ roundSchedule k N, ∀ c ∈ candsAt k B j, ∀ d,
        |(gram B c.1).charpolyRev.coeff d| < 2 ^ W) ∧
    (∀ u v, 2 * |zmat B (stAt k B (roundSchedule k N)).1 u v| < 2 ^ W)  :=
  @CommutativeRankNC.Approximation.Z.bounds_proof k hk n m B
end CommutativeRankNC.Approximation.Z
end


