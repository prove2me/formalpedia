-- Prove2me | solution 1 for RandProdExp.TwoSided.lemma_6_16
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:17:35.350915+00:00
-- url     : https://prove2.me/submissions/97b29901-3ee6-43e1-a222-db6e0b00f95a

import Mathlib
import Definitions.hex_01.hex_2d.Def_RandProdExp_TwoSided_Grid
import Definitions.hex_2f.hex_20.Def_RandProdExp_TwoSided_Codes
import Definitions.hex_f4.hex_8e.Def_RandProdExp_TwoSided_Diagram

open RandProdExp.TwoSided

namespace P2M_00276b50
open RandProdExp.TwoSided

variable {D n : ℕ}

theorem exists_ne_fin (hn : 2 ≤ n) (c : Fin n) : ∃ c' : Fin n, c' ≠ c := by
  by_cases h : c.val = 0
  · exact ⟨⟨1, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩

theorem fill_mem (p : PlaneIdx D n) (d : Fin D → Fin n) :
    (fun j => (p j).getD (d j)) ∈ planeOf p := by
  intro j c h
  simp [h]

theorem idx_of_subset (hn : 2 ≤ n) {p q : PlaneIdx D n} (h : planeOf p ⊆ planeOf q)
    {j : Fin D} {c : Fin n} (hq : q j = some c) : p j = some c := by
  obtain ⟨c', hc'⟩ := exists_ne_fin hn c
  have hm := h (fill_mem p (fun _ => c')) j c hq
  cases hpj : p j with
  | none => simp [hpj] at hm; exact absurd hm hc'
  | some c'' => simp [hpj] at hm; rw [hm]

open Classical in
theorem insCoeff_eq {R : Type} [CommRing R] {k : Fin D → ℕ}
    (G : (i : Fin D) → Matrix (Fin (k i)) (Fin n) R) (p q : PlaneIdx D n) (w v : TensorIdx k) :
    insCoeff G p q w v = ∏ j, ((if p j = none → w j = v j then 1 else 0) *
      (if q j = none ∧ p j ≠ none then colEntry G j (w j) (p j) else 1)) := by
  unfold insCoeff
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases hall : ∀ i, p i = none → w i = v i
  · rw [if_pos hall]; symm; exact Finset.prod_eq_one (fun i _ => if_pos (hall i))
  · rw [if_neg hall]; push Not at hall; obtain ⟨i, hi⟩ := hall
    symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (fun h => hi.2 (h hi.1)))

theorem sum_tensor {R : Type} [CommSemiring R] {k : Fin D → ℕ}
    (g : (j : Fin D) → Option (Fin (k j)) → R) :
    ∑ v : TensorIdx k, ∏ j, g j (v j) = ∏ j, ∑ o, g j o := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

open Classical in
theorem fiber_sum {R : Type} [CommSemiring R] {k : Fin D → ℕ} (M : Set (Fin D → Fin n))
    {q : PlaneIdx D n} (hq : q ∈ capIdx M) (φ : (j : Fin D) → Option (Fin (k j)) → R) :
    ∑ y : UIdx M k, (if y.1.1 = q then ∏ j, φ j (y.1.2 j) else 0) =
      ∏ j, (if q j = none then ∑ r, φ j (some r) else φ j none) := by
  have hR : ∏ j, (if q j = none then ∑ r, φ j (some r) else φ j none) =
      ∑ v : TensorIdx k, ∏ j, (if ((v j).isSome = true ↔ q j = none) then φ j (v j) else 0) := by
    rw [sum_tensor (fun j o => if (o.isSome = true ↔ q j = none) then φ j o else 0)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_option]
    by_cases hj : q j = none <;> simp [hj]
  rw [hR]
  have hR2 : ∀ v : TensorIdx k,
      ∏ j, (if ((v j).isSome = true ↔ q j = none) then φ j (v j) else 0) =
        if Compat k q v then ∏ j, φ j (v j) else 0 := by
    intro v
    by_cases hc : Compat k q v
    · rw [if_pos hc]
      exact Finset.prod_congr rfl (fun j _ => if_pos (hc j))
    · rw [if_neg hc]
      simp only [Compat, not_forall] at hc
      obtain ⟨j, hj⟩ := hc
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp_rw [hR2]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun y _ => y.1.2) (fun v hv => ⟨(q, v), hq, (Finset.mem_filter.mp hv).2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h2 := y.2.2
    rw [this] at h2
    exact h2
  · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · intro y hy
    have := (Finset.mem_filter.mp hy).2
    apply Subtype.ext
    exact Prod.ext this.symm rfl
  · intro v hv; rfl
  · intro y hy; rfl

theorem card_UIdx {k : Fin D → ℕ} (M : Set (Fin D → Fin n)) :
    Fintype.card (UIdx M k) = dimUM M k := by
  classical
  rw [Fintype.card_eq_sum_ones]
  calc ∑ y : UIdx M k, (1:ℕ)
      = ∑ y : UIdx M k, ∑ q ∈ capIdx M, (if y.1.1 = q then ∏ _j : Fin D, (1:ℕ) else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_ite_eq]
        simp [y.2.1]
    _ = ∑ q ∈ capIdx M, ∑ y : UIdx M k, (if y.1.1 = q then ∏ _j : Fin D, (1:ℕ) else 0) :=
        Finset.sum_comm
    _ = ∑ q ∈ capIdx M, ∏ i ∈ freeCoords q, k i := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [fiber_sum M hq (fun _ _ => (1:ℕ))]
        rw [freeCoords, Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> simp

theorem beta_mul_alpha (hn : 2 ≤ n) {R : Type} [CommRing R] {k : Fin D → ℕ}
    (M : Set (Fin D → Fin n)) (G : (i : Fin D) → Matrix (Fin (k i)) (Fin n) R) :
    betaMat M G * alphaMat M G = 0 := by
  classical
  refine Matrix.ext fun w e => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [alphaMat, mul_sub, Finset.sum_sub_distrib]
  obtain ⟨⟨P, Q, v⟩, hP, hQ, hPQ, hv⟩ := e
  have h1 : ∑ y : UIdx M k, betaMat M G w y * (if y.1.1 = P ∧ y.1.2 = v then 1 else 0) =
      insCoeff G P (fun _ => none) (fun i => some (w i)) v := by
    rw [Finset.sum_eq_single ⟨(P, v), hP, hv⟩]
    · simp [betaMat]
    · intro y _ hy
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hy (Subtype.ext (Prod.ext h1 h2))
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ y : UIdx M k, betaMat M G w y *
      (if y.1.1 = Q then insCoeff G P Q y.1.2 v else 0) =
      insCoeff G P (fun _ => none) (fun i => some (w i)) v := by
    have hy : ∀ y : UIdx M k, betaMat M G w y * (if y.1.1 = Q then insCoeff G P Q y.1.2 v else 0)
        = if y.1.1 = Q then ∏ j, (((if Q j = none → some (w j) = y.1.2 j then 1 else 0) *
            (if (none : Option (Fin n)) = none ∧ Q j ≠ none then
              colEntry G j (some (w j)) (Q j) else 1)) *
          ((if P j = none → y.1.2 j = v j then 1 else 0) *
            (if Q j = none ∧ P j ≠ none then colEntry G j (y.1.2 j) (P j) else 1))) else 0 := by
      intro y
      by_cases hyQ : y.1.1 = Q
      · rw [if_pos hyQ, if_pos hyQ, betaMat, hyQ, insCoeff_eq, insCoeff_eq,
          ← Finset.prod_mul_distrib]
      · rw [if_neg hyQ, if_neg hyQ, mul_zero]
    have hQ' : Q ∈ capIdx M := hQ
    rw [Finset.sum_congr rfl (fun y _ => hy y)]
    refine (fiber_sum (R := R) (k := k) M hQ' (fun j o =>
      ((if Q j = none → some (w j) = o then 1 else 0) *
            (if (none : Option (Fin n)) = none ∧ Q j ≠ none then
              colEntry G j (some (w j)) (Q j) else 1)) *
          ((if P j = none → o = v j then 1 else 0) *
            (if Q j = none ∧ P j ≠ none then colEntry G j o (P j) else 1)))).trans ?_
    rw [insCoeff_eq]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hQj : Q j = none
    · rw [if_pos hQj, Finset.sum_eq_single (w j)]
      · simp [hQj]
      · intro r _ hr
        simp [hQj, Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hQj]
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hQj
      have hPj : P j = some c := idx_of_subset hn hPQ.subset hc
      simp [hc, hPj]
  rw [h1, h2, sub_self]

noncomputable def bigMat {R : Type} [CommRing R] {k : Fin D → ℕ} (M : Set (Fin D → Fin n))
    (G : (i : Fin D) → Matrix (Fin (k i)) (Fin n) R) :
    Matrix (UIdx M k) (EIdx M k ⊕ ((i : Fin D) → Fin (k i))) R :=
  Matrix.of fun y j => Sum.elim (fun e => alphaMat M G y e) (fun w => betaMat M G w y) j

theorem colEntry_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : Fin D → ℕ}
    (G : (i : Fin D) → Matrix (Fin (k i)) (Fin n) R) (j : Fin D) (a : Option (Fin (k j)))
    (b : Option (Fin n)) :
    φ (colEntry G j a b) = colEntry (fun i => (G i).map φ) j a b := by
  cases a <;> cases b <;> simp [colEntry]

theorem insCoeff_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : Fin D → ℕ}
    (G : (i : Fin D) → Matrix (Fin (k i)) (Fin n) R) (p q : PlaneIdx D n) (w v : TensorIdx k) :
    φ (insCoeff G p q w v) = insCoeff (fun i => (G i).map φ) p q w v := by
  unfold insCoeff
  rw [map_mul, map_prod]
  congr 1
  · split_ifs <;> simp
  · refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [colEntry_map]

theorem bigMat_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : Fin D → ℕ}
    (M : Set (Fin D → Fin n)) (G : (i : Fin D) → Matrix (Fin (k i)) (Fin n) R) :
    (bigMat M G).map φ = bigMat M (fun i => (G i).map φ) := by
  refine Matrix.ext fun y j => ?_
  cases j with
  | inl e =>
    simp only [Matrix.map_apply, bigMat, Matrix.of_apply, Sum.elim_inl, alphaMat]
    simp only [map_sub, apply_ite φ, map_one, map_zero, insCoeff_map]
  | inr w =>
    simp only [Matrix.map_apply, bigMat, Matrix.of_apply, Sum.elim_inr, betaMat]
    simp only [insCoeff_map]

theorem formal_map {K : Type} [CommRing K] {k : Fin D → ℕ}
    (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K) :
    (fun i => (formalMatrix k n i).map
      (MvPolynomial.eval₂Hom (Int.castRingHom K) (fun v : Var k n => x v.1 v.2.1 v.2.2))) = x := by
  funext i
  refine Matrix.ext fun r c => ?_
  simp [formalMatrix]

theorem specialize_det {K : Type} [CommRing K] {k : Fin D → ℕ} (M : Set (Fin D → Fin n))
    (a : UIdx M k → EIdx M k ⊕ ((i : Fin D) → Fin (k i)))
    (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K) :
    specialize x ((bigMat M (formalMatrix k n)).submatrix id a).det =
      ((bigMat M x).submatrix id a).det := by
  have : specialize x ((bigMat M (formalMatrix k n)).submatrix id a).det =
      MvPolynomial.eval₂Hom (Int.castRingHom K) (fun v : Var k n => x v.1 v.2.1 v.2.2)
        ((bigMat M (formalMatrix k n)).submatrix id a).det := rfl
  rw [this, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, bigMat_map,
    formal_map]

theorem totalDegree_colEntry_formal {k : Fin D → ℕ} (j : Fin D) (a : Option (Fin (k j)))
    (b : Option (Fin n)) : (colEntry (formalMatrix k n) j a b).totalDegree ≤ 1 := by
  cases a <;> cases b <;> simp [colEntry, formalMatrix, MvPolynomial.totalDegree_X]

theorem totalDegree_insCoeff_formal {k : Fin D → ℕ} (p q : PlaneIdx D n) (w v : TensorIdx k) :
    (insCoeff (formalMatrix k n) p q w v).totalDegree ≤ D := by
  unfold insCoeff
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  calc _ ≤ 0 + D := by
        refine add_le_add ?_ ?_
        · split_ifs <;> simp
        · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          calc _ ≤ ∑ _j : Fin D, 1 := Finset.sum_le_sum fun j _ => by
                split_ifs
                · exact totalDegree_colEntry_formal _ _ _
                · simp
            _ = D := by simp
    _ = D := zero_add D

theorem totalDegree_bigMat_formal {k : Fin D → ℕ} (M : Set (Fin D → Fin n)) (y : UIdx M k)
    (j : EIdx M k ⊕ ((i : Fin D) → Fin (k i))) :
    (bigMat M (formalMatrix k n) y j).totalDegree ≤ D := by
  cases j with
  | inl e =>
    simp only [bigMat, Matrix.of_apply, Sum.elim_inl, alphaMat]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact totalDegree_insCoeff_formal _ _ _ _
      · simp
  | inr w =>
    simp only [bigMat, Matrix.of_apply, Sum.elim_inr, betaMat]
    exact totalDegree_insCoeff_formal _ _ _ _

theorem totalDegree_det_le {ι σ' : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ' ℤ)) (d : ℕ)
    (h : ∀ i j, (A i j).totalDegree ≤ d) : A.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card ι * d := by simp

theorem hadamard_fin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (N : ℝ) ^ ((N : ℝ) / 2) := by
  classical
  let f : Fin N → EuclideanSpace ℝ (Fin N) := fun j => WithLp.toLp 2 (fun i => A i j)
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis h f
  let s := EuclideanSpace.basisFun (Fin N) ℝ
  have hdet : A.det = s.toBasis.det f := by
    rw [Module.Basis.det_apply]
    congr 1
  have hmul : s.toBasis.det f = s.toBasis.det b * b.toBasis.det f := by
    have e1 : (⇑b : Fin N → EuclideanSpace ℝ (Fin N)) = ⇑b.toBasis :=
      (OrthonormalBasis.coe_toBasis b).symm
    rw [e1, Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply,
      ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
  have hs : |s.toBasis.det b| = 1 := by
    have := s.det_to_matrix_orthonormalBasis b
    rwa [Real.norm_eq_abs] at this
  have hb : b.toBasis.det f = ∏ i, inner ℝ (b i) (f i) := InnerProductSpace.gramSchmidtOrthonormalBasis_det h f
  have hnorm : ∀ j, ‖f j‖ ≤ Real.sqrt N := by
    intro j
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖f j i‖ ^ 2 ≤ ∑ _i : Fin N, (1:ℝ) := Finset.sum_le_sum fun i _ => by
          have : ‖f j i‖ = |A i j| := by simp [f]
          rw [this]
          have h0 := abs_nonneg (A i j)
          nlinarith [hA i j]
      _ = N := by simp
  rw [hdet, hmul, abs_mul, hs, one_mul, hb, Finset.abs_prod]
  calc ∏ i, |inner ℝ (b i) (f i)| ≤ ∏ i, ‖f i‖ := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
        calc |inner ℝ (b i) (f i)| ≤ ‖b i‖ * ‖f i‖ := abs_real_inner_le_norm _ _
          _ = ‖f i‖ := by rw [b.orthonormal.1 i, one_mul]
    _ ≤ ∏ _i : Fin N, Real.sqrt N :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hnorm i)
    _ = (N : ℝ) ^ ((N : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; ring

theorem hadamard {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (Fintype.card ι : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
  have := hadamard_fin (Matrix.reindex (Fintype.equivFin ι) (Fintype.equivFin ι) A)
    (fun i j => by simp [hA])
  rwa [Matrix.det_reindex_self] at this

section Tau
variable {K : Type} [Field K] {k : Fin D → ℕ}

def pf (o : Option (Fin n)) (s : Fin n) : K :=
  match o with
  | some c => if s = c then 1 else 0
  | none => 1

theorem line_word_mem (M : Set (Fin D → Fin n)) (C : Fin D → Submodule K (Fin n → K))
    {q : PlaneIdx D n} (hqM : planeOf q ⊆ M) {j0 : Fin D} (hj0 : q j0 = none) (c0 : Fin n)
    (c : Fin D → Fin n → K) (hc : ∀ j, q j ≠ none → c j = pf (q j))
    (h : Fin n → K) (hh : h ∈ C j0) :
    (fun t : Fin D → Fin n => h (t j0) * ∏ j ∈ Finset.univ.erase j0, c j (t j)) ∈
      lineSum M C := by
  classical
  set w : (Fin D → Fin n) → K := fun t => h (t j0) * ∏ j ∈ Finset.univ.erase j0, c j (t j)
    with hw
  have hne : ∀ j cc, q j = some cc → j ≠ j0 := by
    intro j cc hqj e; rw [e, hj0] at hqj; exact absurd hqj (by simp)
  have hzero : ∀ t, t ∉ planeOf q → w t = 0 := by
    intro t ht
    simp only [planeOf, Set.mem_setOf_eq] at ht
    push Not at ht
    obtain ⟨j, cc, hqj, htj⟩ := ht
    have hj : j ≠ j0 := hne j cc hqj
    have h0 : c j (t j) = 0 := by
      rw [hc j (by rw [hqj]; simp), hqj]; simp [pf, htj]
    simp only [hw]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0, mul_zero]
  let S := Finset.univ.filter (fun y : Fin D → Fin n => y j0 = c0 ∧ y ∈ planeOf q)
  have hdec : w = ∑ y ∈ S, (fun t => if t ∈ axisLine j0 y then w t else 0) := by
    funext t
    simp only [Finset.sum_apply]
    by_cases ht : t ∈ planeOf q
    · rw [Finset.sum_eq_single (Function.update t j0 c0)]
      · rw [if_pos]; intro j hj; simp [Function.update_of_ne hj]
      · intro y hy hney
        rw [if_neg]
        intro hmem
        apply hney
        have hy' := (Finset.mem_filter.mp hy).2.1
        funext j
        by_cases hj : j = j0
        · subst hj; simp [hy']
        · rw [Function.update_of_ne hj]; exact (hmem j hj).symm
      · intro hnot
        exfalso; apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩
        intro j cc hqj
        rw [Function.update_of_ne (hne j cc hqj)]; exact ht j cc hqj
    · rw [hzero t ht]
      symm; apply Finset.sum_eq_zero; intro y _; split_ifs <;> rfl
  rw [hdec]
  refine Submodule.sum_mem _ fun y hy => ?_
  have hy2 := (Finset.mem_filter.mp hy).2.2
  have hsub : axisLine j0 y ⊆ M := by
    intro t ht
    apply hqM
    intro j cc hqj
    rw [ht j (hne j cc hqj)]; exact hy2 j cc hqj
  have hmem : (fun t => if t ∈ axisLine j0 y then w t else 0) ∈ lineCode (C j0) j0 y := by
    refine ⟨fun t ht => if_neg ht, ?_⟩
    have hres : restrictLine (fun t => if t ∈ axisLine j0 y then w t else 0) j0 y =
        (∏ j ∈ Finset.univ.erase j0, c j (y j)) • h := by
      funext s
      simp only [restrictLine, Pi.smul_apply, smul_eq_mul]
      have hmemL : Function.update y j0 s ∈ axisLine j0 y := by
        intro j hj; simp [Function.update_of_ne hj]
      rw [if_pos hmemL]
      simp only [hw, Function.update_self]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hres]
    exact Submodule.smul_mem _ _ hh
  have hle : lineCode (C j0) j0 y ≤ lineSum M C := by
    unfold lineSum
    exact le_iSup₂_of_le j0 y (le_iSup_of_le hsub le_rfl)
  exact hle hmem

theorem tele_mem (M : Set (Fin D → Fin n)) (C : Fin D → Submodule K (Fin n → K))
    {q : PlaneIdx D n} (hqM : planeOf q ⊆ M) (c0 : Fin n)
    (a b : Fin D → Fin n → K)
    (ha : ∀ j, q j ≠ none → a j = pf (q j)) (hb : ∀ j, q j ≠ none → b j = pf (q j))
    (hab : ∀ j, q j = none → a j - b j ∈ C j) :
    (fun t : Fin D → Fin n => ∏ j, a j (t j)) - (fun t => ∏ j, b j (t j)) ∈ lineSum M C := by
  classical
  have key : ∀ s : Finset (Fin D),
      (fun t : Fin D → Fin n => ∏ j, (if j ∈ s then a j else b j) (t j)) -
        (fun t => ∏ j, b j (t j)) ∈ lineSum M C := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j0 s hj0 ih =>
      have hsplit : (fun t : Fin D → Fin n => ∏ j, (if j ∈ insert j0 s then a j else b j) (t j)) -
          (fun t => ∏ j, b j (t j)) =
          (fun t : Fin D → Fin n => (a j0 - b j0) (t j0) *
            ∏ j ∈ Finset.univ.erase j0, (if j ∈ s then a j else b j) (t j)) +
          ((fun t : Fin D → Fin n => ∏ j, (if j ∈ s then a j else b j) (t j)) -
            (fun t => ∏ j, b j (t j))) := by
        funext t
        have hA : ∏ j, (if j ∈ insert j0 s then a j else b j) (t j) =
            a j0 (t j0) * ∏ j ∈ Finset.univ.erase j0, (if j ∈ s then a j else b j) (t j) := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => (if j ∈ insert j0 s then a j else b j) (t j)) (Finset.mem_univ j0)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j hj => ?_
            have : j ≠ j0 := Finset.ne_of_mem_erase hj
            simp [Finset.mem_insert, this]
        have hB : ∏ j, (if j ∈ s then a j else b j) (t j) =
            b j0 (t j0) * ∏ j ∈ Finset.univ.erase j0, (if j ∈ s then a j else b j) (t j) := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j => (if j ∈ s then a j else b j) (t j)) (Finset.mem_univ j0)]
          simp [hj0]
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [hA, hB]
        ring
      rw [hsplit]
      refine Submodule.add_mem _ ?_ ih
      by_cases hq : q j0 = none
      · refine line_word_mem M C hqM hq c0 (fun j => if j ∈ s then a j else b j)
          (fun j hj => ?_) (a j0 - b j0) (hab j0 hq)
        by_cases hjs : j ∈ s
        · simp [hjs, ha j hj]
        · simp [hjs, hb j hj]
      · have h0 : a j0 - b j0 = 0 := by rw [ha j0 hq, hb j0 hq, sub_self]
        rw [h0]
        simp only [Pi.zero_apply, zero_mul]
        exact Submodule.zero_mem _
  have := key Finset.univ
  simpa using this

theorem proj_mem_dual {m : ℕ} (X : Matrix (Fin m) (Fin n) K) (Y : Matrix (Fin n) (Fin m) K)
    (hXY : X * Y = 1) (c : Fin n) :
    (fun s => (if s = c then (1:K) else 0) - ∑ r, X r c * Y s r) ∈
      GoodQLTC.dualCode (rowSpace X) := by
  intro z hz
  unfold rowSpace at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r0, rfl⟩ := hz
    have h1 : ∀ r, ∑ s, X r0 s * Y s r = (1 : Matrix (Fin m) (Fin m) K) r0 r := by
      intro r; rw [← hXY, Matrix.mul_apply]
    have h2 : ∑ s, X r0 s * ∑ r, X r c * Y s r = X r0 c := by
      calc ∑ s, X r0 s * ∑ r, X r c * Y s r = ∑ r, X r c * ∑ s, X r0 s * Y s r := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        _ = X r0 c := by
            simp_rw [h1, Matrix.one_apply]
            simp
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h2, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

end Tau

section Tau2
variable {K : Type} [Field K] {k : Fin D → ℕ}

theorem planeOf_sub_of_capIdx {M : Set (Fin D → Fin n)} {p : PlaneIdx D n}
    (hp : p ∈ capIdx M) : planeOf p ⊆ M := by
  classical
  have h := (Finset.mem_filter.mp hp).2
  obtain ⟨F, ⟨P, hPF⟩, hFM, hpF, _⟩ := h
  rw [hpF]
  obtain ⟨I, a, rfl, hPM, _⟩ := hFM hPF
  exact (Set.sInter_subset_of_mem hPF).trans hPM

theorem planeOf_eq_plane (p : PlaneIdx D n) (d : Fin n) :
    planeOf p = plane (freeCoords p) (fun j => (p j.1).getD d) := by
  ext x
  simp only [planeOf, plane, freeCoords, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro h j hj
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hj
    rw [h j c hc, hc]; try rfl
  · intro h j c hc
    have hj : ¬ p j = none := by rw [hc]; simp
    rw [h j hj, hc]; try rfl

theorem plane_eq_planeOf (J : Finset (Fin D)) (b : {j // j ∉ J} → Fin n) :
    plane J b = planeOf (fun j => if h : j ∈ J then none else some (b ⟨j, h⟩)) := by
  ext x
  simp only [planeOf, plane, Set.mem_setOf_eq]
  constructor
  · intro h j c hc
    by_cases hj : j ∈ J
    · simp [hj] at hc
    · simp only [hj, dite_false, Option.some.injEq] at hc
      rw [← hc]; exact h j hj
  · intro h j hj
    exact h j _ (by simp [hj])

theorem exists_capIdx (hn : 2 ≤ n) (M : Set (Fin D → Fin n)) {y : Fin D → Fin n}
    (hy : y ∈ M) : ∃ p ∈ capIdx M, y ∈ planeOf p := by
  classical
  let S : Finset (PlaneIdx D n) :=
    Finset.univ.filter (fun p => planeOf p ⊆ M ∧ y ∈ planeOf p)
  have hpt : planeOf (fun j => some (y j)) ⊆ M := by
    intro t ht
    have : t = y := funext fun j => ht j (y j) rfl
    rw [this]; exact hy
  have hS : S.Nonempty := ⟨fun j => some (y j), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hpt, fun j c hc => Option.some.inj hc⟩⟩
  obtain ⟨p, hpS, hmax⟩ := S.exists_maximalFor planeOf hS
  have hpS' := (Finset.mem_filter.mp hpS).2
  have hmaxP : planeOf p ∈ maxPlanes M := by
    refine ⟨freeCoords p, fun j => (p j.1).getD ⟨0, by omega⟩,
      planeOf_eq_plane p ⟨0, by omega⟩, hpS'.1, ?_⟩
    rintro ⟨J, b, hlt, hJM⟩
    rw [plane_eq_planeOf] at hlt hJM
    have hmem : (fun j => if h : j ∈ J then none else some (b ⟨j, h⟩)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJM, hlt.subset hpS'.2⟩
    exact (ssubset_iff_subset_not_subset.mp hlt).2 (hmax hmem hlt.subset)
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpS'.2⟩
  exact ⟨{planeOf p}, Set.singleton_nonempty _, Set.singleton_subset_iff.mpr hmaxP,
    (Set.sInter_singleton _).symm, ⟨y, hpS'.2⟩⟩

theorem exists_rinv {m : ℕ} (X : Matrix (Fin m) (Fin n) K) (h : X.rank = m) :
    ∃ Y : Matrix (Fin n) (Fin m) K, X * Y = 1 := by
  classical
  have htop : LinearMap.range X.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have : Module.finrank K (LinearMap.range X.mulVecLin) = m := h
    rw [this, Module.finrank_fin_fun]
  have hv : ∀ r : Fin m, ∃ v : Fin n → K, Matrix.mulVec X v = Pi.single r 1 := by
    intro r
    have hmem : (Pi.single r 1 : Fin m → K) ∈ LinearMap.range X.mulVecLin := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hmem
    exact ⟨v, by rw [← Matrix.mulVecLin_apply]; exact hv⟩
  choose v hv using hv
  refine ⟨Matrix.of fun s r => v r s, ?_⟩
  refine Matrix.ext fun r' r => ?_
  have h1 := congrFun (hv r) r'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.mulVec, dotProduct] at h1
  simp only [Matrix.of_apply]
  rw [h1, Pi.single_apply]

def Phi (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K) (z : (Fin D → Fin n) → K)
    (w : (i : Fin D) → Fin (k i)) : K :=
  ∑ y, z y * ∏ i, x i (w i) (y i)

theorem sum_lines {β : Type} [AddCommMonoid β] (i0 : Fin D) (c0 : Fin n)
    (F : (Fin D → Fin n) → β) :
    ∑ t, F t = ∑ y ∈ Finset.univ.filter (fun y : Fin D → Fin n => y i0 = c0),
      ∑ c, F (Function.update y i0 c) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Function.update p.1 i0 p.2)
    (fun t => (Function.update t i0 c0, t i0)) ?_ ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro t _; simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hp
    refine Prod.ext ?_ ?_
    · simp only
      rw [Function.update_idem, ← hp, Function.update_eq_self]
    · simp
  · intro t _; simp
  · intro p _; rfl

theorem Phi_axis (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K) (c0 : Fin n) (i0 : Fin D)
    (a : (Fin D → Fin n) → K) (ha : a ∈ axisCode (GoodQLTC.dualCode (rowSpace (x i0))) i0) :
    Phi x a = 0 := by
  funext w
  simp only [Phi, Pi.zero_apply]
  rw [sum_lines i0 c0]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hrow : x i0 (w i0) ⬝ᵥ restrictLine a i0 y = 0 :=
    ha y (x i0 (w i0)) (Submodule.subset_span ⟨w i0, rfl⟩)
  have hc : ∀ c, a (Function.update y i0 c) * ∏ i, x i (w i) (Function.update y i0 c i) =
      (∏ i ∈ Finset.univ.erase i0, x i (w i) (y i)) *
        (x i0 (w i0) c * restrictLine a i0 y c) := by
    intro c
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have hp : ∏ i ∈ Finset.univ.erase i0, x i (w i) (Function.update y i0 c i) =
        ∏ i ∈ Finset.univ.erase i0, x i (w i) (y i) :=
      Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hp, Function.update_self]
    simp only [restrictLine]
    ring
  simp_rw [hc]
  rw [← Finset.mul_sum]
  simp only [dotProduct] at hrow
  rw [hrow, mul_zero]

theorem Phi_check (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K) (c0 : Fin n)
    (z : (Fin D → Fin n) → K)
    (hz : z ∈ checkProduct (fun i => GoodQLTC.dualCode (rowSpace (x i)))) : Phi x z = 0 := by
  let L : ((Fin D → Fin n) → K) →ₗ[K] (((i : Fin D) → Fin (k i)) → K) :=
    { toFun := Phi x
      map_add' := by
        intro a b; funext w; simp only [Phi, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a; funext w
        simp only [Phi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hle : checkProduct (fun i => GoodQLTC.dualCode (rowSpace (x i))) ≤ LinearMap.ker L := by
    unfold checkProduct
    refine iSup_le fun i => ?_
    intro a ha
    exact LinearMap.mem_ker.mpr (Phi_axis x c0 i a ha)
  exact LinearMap.mem_ker.mp (hle hz)

def lf (yR : (i : Fin D) → Matrix (Fin n) (Fin (k i)) K) (j : Fin D) :
    Option (Fin n) → Option (Fin (k j)) → Fin n → K
  | none, some r => fun s => yR j s r
  | some c, _ => fun s => if s = c then 1 else 0
  | none, none => fun _ => 1

def ell (yR : (i : Fin D) → Matrix (Fin n) (Fin (k i)) K) {M : Set (Fin D → Fin n)}
    (y : UIdx M k) (t : Fin D → Fin n) : K :=
  ∏ j, lf yR j (y.1.1 j) (y.1.2 j) (t j)

def mu (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K) (y0 : Fin D → Fin n) (j : Fin D) :
    Option (Fin (k j)) → K
  | some r => x j r (y0 j)
  | none => 1

def uvec (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K) (M : Set (Fin D → Fin n))
    (p : PlaneIdx D n) (y0 : Fin D → Fin n) (y : UIdx M k) : K :=
  if y.1.1 = p then ∏ j, mu x y0 j (y.1.2 j) else 0

def LiftMat (yR : (i : Fin D) → Matrix (Fin n) (Fin (k i)) K) (M : Set (Fin D → Fin n)) :
    Matrix (Fin D → Fin n) (UIdx M k) K :=
  Matrix.of fun t y => ell yR y t

theorem beta_uvec (M : Set (Fin D → Fin n)) (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K)
    {p : PlaneIdx D n} (hp : p ∈ capIdx M) {y0 : Fin D → Fin n} (hy0 : y0 ∈ planeOf p) :
    Matrix.mulVec (betaMat M x) (uvec x M p y0) = fun w => ∏ j, x j (w j) (y0 j) := by
  classical
  funext w
  simp only [Matrix.mulVec, dotProduct]
  have hy : ∀ y : UIdx M k, betaMat M x w y * uvec x M p y0 y =
      if y.1.1 = p then ∏ j, (((if p j = none → some (w j) = y.1.2 j then 1 else 0) *
        (if (none : Option (Fin n)) = none ∧ p j ≠ none then
          colEntry x j (some (w j)) (p j) else 1)) * mu x y0 j (y.1.2 j)) else 0 := by
    intro y
    by_cases hyp : y.1.1 = p
    · rw [uvec, if_pos hyp, if_pos hyp, betaMat, hyp, insCoeff_eq, ← Finset.prod_mul_distrib]
    · rw [uvec, if_neg hyp, if_neg hyp, mul_zero]
  rw [Finset.sum_congr rfl (fun y _ => hy y)]
  refine (fiber_sum (R := K) (k := k) M hp (fun j o =>
    ((if p j = none → some (w j) = o then 1 else 0) *
      (if (none : Option (Fin n)) = none ∧ p j ≠ none then
        colEntry x j (some (w j)) (p j) else 1)) * mu x y0 j o)).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hpj : p j = none
  · rw [if_pos hpj, Finset.sum_eq_single (w j)]
    · simp [hpj, mu]
    · intro r _ hr
      simp [hpj, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hpj]
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hpj
    have hyc := hy0 j c hc
    simp [hc, mu, colEntry, hyc]

theorem lift_uvec (M : Set (Fin D → Fin n)) (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K)
    (yR : (i : Fin D) → Matrix (Fin n) (Fin (k i)) K) {p : PlaneIdx D n} (hp : p ∈ capIdx M)
    (y0 : Fin D → Fin n) (t : Fin D → Fin n) :
    ∑ y : UIdx M k, uvec x M p y0 y * ell yR y t =
      ∏ j, (if p j = none then ∑ r, x j r (y0 j) * yR j (t j) r else pf (p j) (t j)) := by
  classical
  have hy : ∀ y : UIdx M k, uvec x M p y0 y * ell yR y t =
      if y.1.1 = p then ∏ j, (mu x y0 j (y.1.2 j) * lf yR j (p j) (y.1.2 j) (t j)) else 0 := by
    intro y
    by_cases hyp : y.1.1 = p
    · rw [uvec, if_pos hyp, if_pos hyp, ell, hyp, ← Finset.prod_mul_distrib]
    · rw [uvec, if_neg hyp, if_neg hyp, zero_mul]
  rw [Finset.sum_congr rfl (fun y _ => hy y)]
  refine (fiber_sum (R := K) (k := k) M hp
    (fun j o => mu x y0 j o * lf yR j (p j) o (t j))).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hpj : p j = none
  · rw [if_pos hpj, if_pos hpj]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hpj]; try rfl
  · rw [if_neg hpj, if_neg hpj]
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hpj
    rw [hc]; simp [mu, lf, pf]

theorem delta_sub_lift_mem (M : Set (Fin D → Fin n))
    (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K)
    (yR : (i : Fin D) → Matrix (Fin n) (Fin (k i)) K) (hyR : ∀ i, x i * yR i = 1) (c0 : Fin n)
    {p : PlaneIdx D n} (hp : p ∈ capIdx M) {y0 : Fin D → Fin n} (hy0 : y0 ∈ planeOf p) :
    (Pi.single y0 (1:K) : (Fin D → Fin n) → K) -
        (fun t => ∑ y : UIdx M k, uvec x M p y0 y * ell yR y t) ∈
      lineSum M (fun i => GoodQLTC.dualCode (rowSpace (x i))) := by
  classical
  have hpM := planeOf_sub_of_capIdx hp
  have h1 : (Pi.single y0 (1:K) : (Fin D → Fin n) → K) =
      fun t => ∏ j, (fun s => if s = y0 j then (1:K) else 0) (t j) := by
    funext t
    by_cases ht : t = y0
    · subst ht; simp
    · rw [Pi.single_apply, if_neg ht]
      have : ∃ j, t j ≠ y0 j := by
        by_contra hcon; push Not at hcon; exact ht (funext hcon)
      obtain ⟨j, hj⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm
  have h2 : (fun t => ∑ y : UIdx M k, uvec x M p y0 y * ell yR y t) =
      fun t => ∏ j, (fun s => if p j = none then ∑ r, x j r (y0 j) * yR j s r
        else pf (p j) s) (t j) := by
    funext t; exact lift_uvec M x yR hp y0 t
  rw [h1, h2]
  refine tele_mem M _ hpM c0 (fun j s => if s = y0 j then (1:K) else 0)
    (fun j s => if p j = none then ∑ r, x j r (y0 j) * yR j s r else pf (p j) s) ?_ ?_ ?_
  · intro j hj
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hj
    funext s
    simp [pf, hc, hy0 j c hc]
  · intro j hj
    funext s
    simp [hj]
  · intro j hj
    have hm := proj_mem_dual (x j) (yR j) (hyR j) (y0 j)
    convert hm using 1
    funext s
    simp [hj]

theorem colLift_mem_aux (hn : 2 ≤ n) (M : Set (Fin D → Fin n))
    (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K)
    (yR : (i : Fin D) → Matrix (Fin n) (Fin (k i)) K) (hyR : ∀ i, x i * yR i = 1) (c0 : Fin n)
    (P Q : PlaneIdx D n) (v : TensorIdx k) (hP : P ∈ capIdx M) (hQ : Q ∈ capIdx M)
    (hsub : planeOf P ⊆ planeOf Q) (hv : Compat k P v) :
    (fun t => ∑ y : UIdx M k, ((if y.1.1 = P ∧ y.1.2 = v then (1:K) else 0) -
        (if y.1.1 = Q then insCoeff x P Q y.1.2 v else 0)) * ell yR y t) ∈
      lineSum M (fun i => GoodQLTC.dualCode (rowSpace (x i))) := by
  classical
  have hQM := planeOf_sub_of_capIdx hQ
  let icf : (j : Fin D) → Option (Fin (k j)) → K := fun j o =>
    (if P j = none → o = v j then 1 else 0) *
      (if Q j = none ∧ P j ≠ none then colEntry x j o (P j) else 1)
  let a : Fin D → Fin n → K := fun j => lf yR j (P j) (v j)
  let b : Fin D → Fin n → K := fun j s =>
    if Q j = none then ∑ r, icf j (some r) * yR j s r else icf j none * lf yR j (Q j) none s
  have hfirst : ∀ t, ∑ y : UIdx M k, (if y.1.1 = P ∧ y.1.2 = v then (1:K) else 0) * ell yR y t =
      ∏ j, a j (t j) := by
    intro t
    rw [Finset.sum_eq_single ⟨(P, v), hP, hv⟩]
    · rw [if_pos (And.intro rfl rfl), one_mul]
      try rfl
    · intro y _ hy
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      exact hy (Subtype.ext (Prod.ext h1 h2))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsecond : ∀ t, ∑ y : UIdx M k, (if y.1.1 = Q then insCoeff x P Q y.1.2 v else 0) *
      ell yR y t = ∏ j, b j (t j) := by
    intro t
    have hy : ∀ y : UIdx M k, (if y.1.1 = Q then insCoeff x P Q y.1.2 v else 0) * ell yR y t =
        if y.1.1 = Q then ∏ j, (icf j (y.1.2 j) * lf yR j (Q j) (y.1.2 j) (t j)) else 0 := by
      intro y
      by_cases hyQ : y.1.1 = Q
      · rw [if_pos hyQ, if_pos hyQ, insCoeff_eq, ell, hyQ, ← Finset.prod_mul_distrib]
      · rw [if_neg hyQ, if_neg hyQ, zero_mul]
    rw [Finset.sum_congr rfl (fun y _ => hy y)]
    refine (fiber_sum (R := K) (k := k) M hQ
      (fun j o => icf j o * lf yR j (Q j) o (t j))).trans ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hQj : Q j = none
    · simp only [b, if_pos hQj]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hQj]; try rfl
    · simp only [b, if_neg hQj]
  have heq : (fun t => ∑ y : UIdx M k, ((if y.1.1 = P ∧ y.1.2 = v then (1:K) else 0) -
        (if y.1.1 = Q then insCoeff x P Q y.1.2 v else 0)) * ell yR y t) =
      (fun t => ∏ j, a j (t j)) - (fun t => ∏ j, b j (t j)) := by
    funext t
    simp only [sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]
    rw [hfirst t, hsecond t]
  rw [heq]
  refine tele_mem M _ hQM c0 a b ?_ ?_ ?_
  · intro j hj
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hj
    have hPj := idx_of_subset hn hsub hc
    funext s
    simp only [a, hPj, hc, lf, pf]
  · intro j hj
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hj
    have hPj := idx_of_subset hn hsub hc
    funext s
    simp [b, icf, hc, hPj, lf, pf]
  · intro j hQj
    by_cases hPj : P j = none
    · have hvj : (v j).isSome = true := (hv j).mpr hPj
      obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hvj
      have h0 : a j - b j = 0 := by
        funext s
        simp [a, b, icf, hQj, hPj, hr0, lf]
      rw [h0]; exact Submodule.zero_mem _
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hPj
      have hm := proj_mem_dual (x j) (yR j) (hyR j) c
      convert hm using 1
      funext s
      simp [a, b, icf, hQj, hc, lf, colEntry]

theorem colLift_mem (hn : 2 ≤ n) (M : Set (Fin D → Fin n))
    (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K)
    (yR : (i : Fin D) → Matrix (Fin n) (Fin (k i)) K) (hyR : ∀ i, x i * yR i = 1) (c0 : Fin n)
    (e : EIdx M k) :
    (fun t => ∑ y : UIdx M k, alphaMat M x y e * ell yR y t) ∈
      lineSum M (fun i => GoodQLTC.dualCode (rowSpace (x i))) :=
  colLift_mem_aux hn M x yR hyR c0 e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2.1.subset
    e.2.2.2.2

theorem tau_inj_of (M : Set (Fin D → Fin n)) (C : Fin D → Submodule K (Fin n → K))
    (h : ∀ z, z ∈ supported (K := K) M → z ∈ checkProduct (fun i => GoodQLTC.dualCode (C i)) →
      z ∈ lineSum M (fun i => GoodQLTC.dualCode (C i))) :
    Function.Injective (tauMap M C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker] at hq
  have hq' : z.1 ∈ checkProduct (fun i => GoodQLTC.dualCode (C i)) := by
    have h2 := hq
    simp only [tauMap, Submodule.mapQ_apply, Submodule.subtype_apply] at h2
    exact (Submodule.Quotient.mk_eq_zero _).mp h2
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr (h z.1 z.2 hq'))

theorem tau_injective_of (hn : 2 ≤ n) (M : Set (Fin D → Fin n))
    (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K)
    (hbar : BarInjective M x) (hrank : ∀ i, (x i).rank = k i) :
    Function.Injective (tauMap M (fun i => rowSpace (x i))) := by
  classical
  choose yR hyR using fun i => exists_rinv (x i) (hrank i)
  have c0 : Fin n := ⟨0, by omega⟩
  apply tau_inj_of
  intro z hzM hzC
  beta_reduce at hzC ⊢
  have hpt : ∀ y0 : Fin D → Fin n, y0 ∈ M → ∃ p ∈ capIdx M, y0 ∈ planeOf p :=
    fun y0 hy0 => exists_capIdx hn M hy0
  choose! pt hpt1 hpt2 using hpt
  let u : UIdx M k → K := ∑ y0, z y0 • uvec x M (pt y0) y0
  have hbu : Matrix.mulVec (betaMat M x) u = 0 := by
    have hPhi : Matrix.mulVec (betaMat M x) u = Phi x z := by
      funext w
      have hterm : ∀ y0, z y0 * Matrix.mulVec (betaMat M x) (uvec x M (pt y0) y0) w =
          z y0 * ∏ j, x j (w j) (y0 j) := by
        intro y0
        by_cases hy0 : y0 ∈ M
        · rw [beta_uvec M x (hpt1 y0 hy0) (hpt2 y0 hy0)]
        · rw [hzM y0 hy0, zero_mul, zero_mul]
      calc Matrix.mulVec (betaMat M x) u w
          = ∑ y0, z y0 * Matrix.mulVec (betaMat M x) (uvec x M (pt y0) y0) w := by
            simp only [u, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ y0, z y0 * ∏ j, x j (w j) (y0 j) := Finset.sum_congr rfl fun y0 _ => hterm y0
        _ = Phi x z w := rfl
    rw [hPhi, Phi_check x c0 z hzC]
  have hu : u ∈ LinearMap.ker (betaMat M x).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hbu
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (hbar hu)
  have hc' : Matrix.mulVec (alphaMat M x) c = u := by
    rw [← Matrix.mulVecLin_apply]; exact hc
  have hLu : Matrix.mulVec (LiftMat yR M) u =
      ∑ y0, z y0 • Matrix.mulVec (LiftMat yR M) (uvec x M (pt y0) y0) := by
    simp only [u]
    rw [← Matrix.mulVecLin_apply, map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply]
  have hz : z = ∑ y0, z y0 • ((Pi.single y0 (1:K) : (Fin D → Fin n) → K) -
      Matrix.mulVec (LiftMat yR M) (uvec x M (pt y0) y0)) + Matrix.mulVec (LiftMat yR M) u := by
    rw [hLu]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_add_cancel]
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun y0 _ => ?_) ?_
  · by_cases hy0 : y0 ∈ M
    · refine Submodule.smul_mem _ _ ?_
      have hm := delta_sub_lift_mem M x yR hyR c0 (hpt1 y0 hy0) (hpt2 y0 hy0)
      convert hm using 2
      funext t
      simp only [LiftMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    · rw [hzM y0 hy0, zero_smul]; exact Submodule.zero_mem _
  · rw [← hc', Matrix.mulVec_mulVec]
    have hcol : Matrix.mulVec (LiftMat yR M * alphaMat M x) c =
        ∑ e, c e • (fun t => ∑ y : UIdx M k, alphaMat M x y e * ell yR y t) := by
      funext t
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, LiftMat, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hcol]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (colLift_mem hn M x yR hyR c0 e)

end Tau2

section MainSec

theorem abs_colEntry_signs_le {k : Fin D → ℕ} (σ : SignTuple k n) (j : Fin D)
    (a : Option (Fin (k j))) (b : Option (Fin n)) : |colEntry (signsReal σ) j a b| ≤ 1 := by
  cases a with
  | none => simp [colEntry]
  | some r =>
    cases b with
    | none => simp [colEntry]
    | some c =>
      simp only [colEntry, signsReal]
      rcases Int.units_eq_one_or (σ j r c) with h | h <;> simp [h]

theorem abs_insCoeff_signs_le {k : Fin D → ℕ} (σ : SignTuple k n) (p q : PlaneIdx D n)
    (w v : TensorIdx k) : |insCoeff (signsReal σ) p q w v| ≤ 1 := by
  unfold insCoeff
  rw [abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) ?_
  · split_ifs <;> simp
  · rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => ?_)
    split_ifs
    · exact abs_colEntry_signs_le σ _ _ _
    · simp

theorem abs_bigMat_signs_le {k : Fin D → ℕ} (M : Set (Fin D → Fin n)) (σ : SignTuple k n)
    (y : UIdx M k) (j : EIdx M k ⊕ ((i : Fin D) → Fin (k i))) :
    |bigMat M (signsReal σ) y j| ≤ 1 := by
  cases j with
  | inl e =>
    simp only [bigMat, Matrix.of_apply, Sum.elim_inl, alphaMat]
    by_cases h1 : y.1.1 = e.1.1 ∧ y.1.2 = e.1.2.2
    · have h2 : ¬ y.1.1 = e.1.2.1 := by
        intro h
        have heq : planeOf e.1.1 = planeOf e.1.2.1 := by rw [← h1.1, h]
        have hss := e.2.2.2.1
        rw [heq] at hss
        exact ssubset_irrefl _ hss
      rw [if_pos h1, if_neg h2]; simp
    · rw [if_neg h1, zero_sub, abs_neg]
      split_ifs
      · exact abs_insCoeff_signs_le σ _ _ _ _
      · simp
  | inr w =>
    simp only [bigMat, Matrix.of_apply, Sum.elim_inr, betaMat]
    exact abs_insCoeff_signs_le σ _ _ _ _

theorem barInj_of_det (hn : 2 ≤ n) {K : Type} [Field K] {k : Fin D → ℕ}
    (M : Set (Fin D → Fin n)) (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K)
    (a' : UIdx M k → EIdx M k ⊕ ((i : Fin D) → Fin (k i)))
    (hdet : ((bigMat M x).submatrix id a').det ≠ 0) : BarInjective M x := by
  classical
  set A := (bigMat M x).submatrix id a' with hA
  have hWV : LinearMap.range (alphaMat M x).mulVecLin ≤
      LinearMap.ker (betaMat M x).mulVecLin := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      beta_mul_alpha hn, Matrix.zero_mulVec]
  let S := {j : UIdx M k // (a' j).isLeft = true}
  have h1 : Module.finrank K (LinearMap.ker (betaMat M x).mulVecLin) ≤ Fintype.card S := by
    let ψ : LinearMap.ker (betaMat M x).mulVecLin →ₗ[K] (S → K) :=
      { toFun := fun u j => ∑ y, A y j.1 * u.1 y
        map_add' := by
          intro u u'; funext j
          simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro r u; funext j
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring }
    have hinj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker] at hu
      have hβ : Matrix.mulVec (betaMat M x) u.1 = 0 := by
        have h2 := u.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h2
        exact h2
      have hAu : Matrix.mulVec A.transpose u.1 = 0 := by
        funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        cases hj : a' j with
        | inl e =>
          have h3 := congrFun hu ⟨j, by simp [hj]⟩
          simpa [ψ] using h3
        | inr w =>
          have h3 := congrFun hβ w
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h3
          rw [← h3]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hA, Matrix.submatrix_apply, id, hj, bigMat, Matrix.of_apply, Sum.elim_inr]
      have h0 : u.1 = 0 := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hAu
      exact Subtype.ext h0
    calc Module.finrank K (LinearMap.ker (betaMat M x).mulVecLin)
        ≤ Module.finrank K (S → K) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = Fintype.card S := Module.finrank_fintype_fun_eq_card K
  have h2 : Fintype.card S ≤ Module.finrank K (LinearMap.range (alphaMat M x).mulVecLin) := by
    have hli : LinearIndependent K (fun j : UIdx M k => fun y => A y j) :=
      (Matrix.linearIndependent_cols_iff_isUnit (A := A)).mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet))
    have hliS : LinearIndependent K (fun j : S => fun y => A y j.1) :=
      hli.comp Subtype.val Subtype.val_injective
    have hmem : ∀ j : S, (fun y => A y j.1) ∈ LinearMap.range (alphaMat M x).mulVecLin := by
      rintro ⟨j, hj⟩
      obtain ⟨e, he⟩ : ∃ e, a' j = Sum.inl e := by
        cases h : a' j with
        | inl e => exact ⟨e, rfl⟩
        | inr w => simp [h] at hj
      refine ⟨Pi.single e 1, ?_⟩
      funext y
      rw [Matrix.mulVecLin_apply]
      simp [Matrix.mulVec, dotProduct, hA, he, bigMat, Pi.single_apply]
    have hliW : LinearIndependent K (fun j : S =>
        (⟨fun y => A y j.1, hmem j⟩ : LinearMap.range (alphaMat M x).mulVecLin)) := by
      apply LinearIndependent.of_comp (LinearMap.range (alphaMat M x).mulVecLin).subtype
      exact hliS
    exact hliW.fintype_card_le_finrank
  have heq := Submodule.eq_of_le_of_finrank_le hWV (h1.trans h2)
  exact heq.ge

theorem lemma_main (D n : ℕ) (hD : 1 ≤ D) (hn : 2 ≤ n) (M : Set (Fin D → Fin n))
    (k : Fin D → ℕ) (σ : SignTuple k n) (hσ : IsRealSignWitness M σ) :
    ∃ f : MvPolynomial (Var k n) ℤ,
      1 ≤ |(specialize (signsInt σ) f : ℤ)| ∧
      ((|(specialize (signsInt σ) f : ℤ)| : ℤ) : ℝ) ≤ (dimUM M k : ℝ) ^ ((dimUM M k : ℝ) / 2) ∧
      f.totalDegree ≤ D * dimUM M k ∧
      ∀ (K : Type) [Field K] (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K),
        specialize x f ≠ 0 →
          BarInjective M x ∧
            ((∀ i, (x i).rank = k i) →
              Function.Injective (tauMap M (fun i => rowSpace (x i)))) := by
  classical
  let cols : EIdx M k ⊕ ((i : Fin D) → Fin (k i)) → (UIdx M k → ℝ) :=
    fun j y => bigMat M (signsReal σ) y j
  have hspan : Submodule.span ℝ (Set.range cols) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφne, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hne) inferInstance
    let d : UIdx M k → ℝ := fun y => φ (Pi.single y 1)
    have hφd : ∀ u : UIdx M k → ℝ, φ u = ∑ y, d y * u y := by
      intro u
      have hu : u = ∑ y, u y • (Pi.single y (1:ℝ) : UIdx M k → ℝ) := by
        funext z; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [map_smul, smul_eq_mul, d]
      ring
    have hvan : ∀ j, φ (cols j) = 0 := by
      intro j
      have hmem : φ (cols j) ∈ (Submodule.span ℝ (Set.range cols)).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
      rw [hφ] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    have hβd : Matrix.mulVec (betaMat M (signsReal σ)) d = 0 := by
      funext w
      have h0 := hvan (Sum.inr w)
      rw [hφd] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← h0]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [cols, bigMat, Matrix.of_apply, Sum.elim_inr]
      ring
    have hd : d ∈ LinearMap.range (alphaMat M (signsReal σ)).mulVecLin :=
      hσ (by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hβd)
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hd
    rw [Matrix.mulVecLin_apply] at hc
    have hαd : Matrix.vecMul d (alphaMat M (signsReal σ)) = 0 := by
      funext e
      have h0 := hvan (Sum.inl e)
      rw [hφd] at h0
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [← h0]
      try rfl
    have hdd : d ⬝ᵥ d = 0 := by
      calc d ⬝ᵥ d = d ⬝ᵥ Matrix.mulVec (alphaMat M (signsReal σ)) c := by rw [hc]
        _ = Matrix.vecMul d (alphaMat M (signsReal σ)) ⬝ᵥ c := Matrix.dotProduct_mulVec _ _ _
        _ = 0 := by rw [hαd, zero_dotProduct]
    have hd0 : d = 0 := dotProduct_self_eq_zero.mp hdd
    apply hφne
    refine LinearMap.ext fun u => ?_
    rw [hφd u, LinearMap.zero_apply]
    simp [hd0]
  obtain ⟨κ, a, -, ha_span, ha_li⟩ : ∃ (κ : Type) (a : κ → EIdx M k ⊕ ((i : Fin D) → Fin (k i))),
      Function.Injective a ∧
      Submodule.span ℝ (Set.range (cols ∘ a)) = Submodule.span ℝ (Set.range cols) ∧
      LinearIndependent ℝ (cols ∘ a) := exists_linearIndependent' ℝ cols
  rw [hspan] at ha_span
  let bas : Module.Basis κ ℝ (UIdx M k → ℝ) := Module.Basis.mk ha_li ha_span.symm.le
  haveI : Finite κ := Module.Finite.finite_basis bas
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card (UIdx M k) = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fintype_fun_eq_card]
  let eκ : UIdx M k ≃ κ := Fintype.equivOfCardEq hcard
  let a' : UIdx M k → EIdx M k ⊕ ((i : Fin D) → Fin (k i)) := fun j => a (eκ j)
  set f : MvPolynomial (Var k n) ℤ := ((bigMat M (formalMatrix k n)).submatrix id a').det
    with hf
  have hsigR : signsReal σ = fun i => (signsInt σ i).map (Int.castRingHom ℝ) := by
    funext i; refine Matrix.ext fun r c => ?_; simp [signsReal, signsInt]
  have hdetR : (((bigMat M (signsInt σ)).submatrix id a').det : ℝ) =
      ((bigMat M (signsReal σ)).submatrix id a').det := by
    have h0 := RingHom.map_det (Int.castRingHom ℝ) ((bigMat M (signsInt σ)).submatrix id a')
    rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map, bigMat_map, ← hsigR, eq_intCast] at h0
    exact h0
  have hspecZ : specialize (signsInt σ) f = ((bigMat M (signsInt σ)).submatrix id a').det :=
    specialize_det M a' (signsInt σ)
  have hdetR_ne : ((bigMat M (signsReal σ)).submatrix id a').det ≠ 0 := by
    have hli : LinearIndependent ℝ ((bigMat M (signsReal σ)).submatrix id a').col :=
      ha_li.comp eκ eκ.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hli)).ne_zero
  have hz_ne : specialize (signsInt σ) f ≠ 0 := by
    rw [hspecZ]; intro h; apply hdetR_ne; rw [← hdetR, h, Int.cast_zero]
  refine ⟨f, Int.one_le_abs hz_ne, ?_, ?_, ?_⟩
  · rw [Int.cast_abs, hspecZ, hdetR]
    have hh := hadamard ((bigMat M (signsReal σ)).submatrix id a')
      (fun i j => abs_bigMat_signs_le M σ _ _)
    rwa [card_UIdx] at hh
  · have h0 := totalDegree_det_le ((bigMat M (formalMatrix k n)).submatrix id a') D
      (fun i j => totalDegree_bigMat_formal M _ _)
    rw [card_UIdx] at h0
    rw [mul_comm]; exact h0
  · intro K _ x hx
    rw [hf, specialize_det] at hx
    have hbar := barInj_of_det hn M x a' hx
    exact ⟨hbar, fun hrank => tau_injective_of hn M x hbar hrank⟩

end MainSec

end P2M_00276b50

theorem solution (D n : ℕ) (hD : 1 ≤ D) (hn : 2 ≤ n) (M : Set (Fin D → Fin n))
    (k : Fin D → ℕ) (σ : SignTuple k n) (hσ : IsRealSignWitness M σ) :
    ∃ f : MvPolynomial (Var k n) ℤ,
      1 ≤ |(specialize (signsInt σ) f : ℤ)| ∧
      ((|(specialize (signsInt σ) f : ℤ)| : ℤ) : ℝ) ≤ (dimUM M k : ℝ) ^ ((dimUM M k : ℝ) / 2) ∧
      f.totalDegree ≤ D * dimUM M k ∧
      ∀ (K : Type) [Field K] (x : (i : Fin D) → Matrix (Fin (k i)) (Fin n) K),
        specialize x f ≠ 0 →
          BarInjective M x ∧
            ((∀ i, (x i).rank = k i) → Function.Injective (tauMap M (fun i => rowSpace (x i)))) :=
  P2M_00276b50.lemma_main D n hD hn M k σ hσ
