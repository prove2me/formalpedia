-- Prove2me | Definitions.hex_53.hex_8d.Def_CMatch_MATH
-- name    : CMatch_MATH
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:51:09.493191+00:00
-- url     : https://prove2.me/theorems/538db614-0794-5a25-b213-a7945f3b2602
-- title:
--   Catalytic matching: Pfaffians, Geelen local optimality, matching facts
-- statement:
--   Pfaffian identities ($\det A = \mathrm{Pf}(A)^2$, row expansion), Geelen's theorem that a local optimum of rank-or-deficiency improvement has rank $2\nu(G)$, Lemmas 3.5 and 3.6 of the paper in matrix form, Lemma 3.10 in determinant form, and auxiliary facts: rank via $\mathrm{charpolyRev}(B^{\mathsf T}B)$, coefficient bounds, trailing degree through evaluation at $2^s$, dummy-vertex reduction, self-reducibility. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl
open Polynomial
def l1 (p : Polynomial ℤ) : ℤ := ∑ k ∈ p.support, |p.coeff k|
lemma l1_eq_of_subset (p : Polynomial ℤ) (S : Finset ℕ) (h : p.support ⊆ S) :
    l1 p = ∑ k ∈ S, |p.coeff k| := by
  unfold l1
  apply Finset.sum_subset h
  intro k _ hk
  rw [Polynomial.notMem_support_iff.mp hk, abs_zero]
lemma l1_nonneg (p : Polynomial ℤ) : 0 ≤ l1 p := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
lemma abs_coeff_le_l1 (p : Polynomial ℤ) (k : ℕ) : |p.coeff k| ≤ l1 p := by
  by_cases hk : k ∈ p.support
  · unfold l1
    exact Finset.single_le_sum (f := fun k => |p.coeff k|) (fun _ _ => abs_nonneg _) hk
  · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]; exact l1_nonneg p
lemma l1_add (p q : Polynomial ℤ) : l1 (p + q) ≤ l1 p + l1 q := by
  classical
  set S := p.support ∪ q.support ∪ (p + q).support
  rw [l1_eq_of_subset (p + q) S (by intro x hx; simp [S, hx]),
    l1_eq_of_subset p S (by intro x hx; simp [S, hx]),
    l1_eq_of_subset q S (by intro x hx; simp [S, hx]), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [coeff_add]; exact abs_add_le _ _
lemma l1_neg (p : Polynomial ℤ) : l1 (-p) = l1 p := by
  unfold l1; rw [support_neg]; simp
lemma l1_zero : l1 0 = 0 := by simp [l1]
lemma l1_monomial (n : ℕ) (c : ℤ) : l1 (monomial n c) = |c| := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1]
  · unfold l1; rw [support_monomial n hc]; simp
lemma l1_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (by linarith)
lemma l1_mul (p q : Polynomial ℤ) : l1 (p * q) ≤ l1 p * l1 q := by
  classical
  conv_lhs => rw [as_sum_support p, as_sum_support q, Finset.sum_mul_sum]
  refine (l1_sum _ _).trans ?_
  have : l1 p * l1 q = ∑ i ∈ p.support, ∑ j ∈ q.support, |p.coeff i| * |q.coeff j| := by
    unfold l1; rw [Finset.sum_mul_sum]
  rw [this]
  apply Finset.sum_le_sum; intro i _
  refine (l1_sum _ _).trans ?_
  apply Finset.sum_le_sum; intro j _
  rw [monomial_mul_monomial, l1_monomial, abs_mul]
lemma l1_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    l1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    show l1 1 ≤ 1
    rw [← C_1, ← monomial_zero_left, l1_monomial]; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1_mul _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))
lemma l1_det_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℤ)) :
    l1 A.det ≤ ∏ i, ∑ j, l1 (A i j) := by
  classical
  rw [Matrix.det_apply]
  refine (l1_sum _ _).trans ?_
  have h1 : ∀ σ : Equiv.Perm (Fin n), l1 (Equiv.Perm.sign σ • ∏ i, A (σ i) i) ≤
      ∏ i, l1 (A (σ i) i) := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact l1_prod _ _
    · rw [h, Units.neg_smul, one_smul, l1_neg]; exact l1_prod _ _
  refine (Finset.sum_le_sum (fun σ _ => h1 σ)).trans ?_
  have h2 : ∀ σ : Equiv.Perm (Fin n), ∏ i, l1 (A (σ i) i) = ∏ i, l1 (A i (σ.symm i)) := by
    intro σ
    rw [← Equiv.prod_comp σ (fun i => l1 (A i (σ.symm i)))]; simp
  simp_rw [h2]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun i j => l1 (A i j))]
  rw [Fintype.piFinset_univ]
  have : ∑ σ : Equiv.Perm (Fin n), ∏ i, l1 (A i (σ.symm i)) =
      ∑ f ∈ (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => (σ.symm : Fin n → Fin n))),
        ∏ i, l1 (A i (f i)) := by
    rw [Finset.sum_image]
    intro σ _ τ _ h
    have : σ.symm = τ.symm := Equiv.ext (fun x => congrFun h x)
    simpa using congrArg Equiv.symm this
  rw [this]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro f _ _
  exact Finset.prod_nonneg (fun _ _ => l1_nonneg _)
theorem detPolyBound : DetPolyBound := by
  intro n A m hA k
  refine (abs_coeff_le_l1 _ k).trans ((l1_det_le A).trans ?_)
  have hrow : ∀ i, ∑ j, l1 (A i j) ≤ ((n * m + 1 : ℕ) : ℤ) := by
    intro i
    calc ∑ j, l1 (A i j) ≤ ∑ _j : Fin n, (m : ℤ) := Finset.sum_le_sum (fun j _ => hA i j)
      _ = ((n * m : ℕ) : ℤ) := by simp
      _ ≤ _ := by push_cast; linarith
  calc ∏ i, ∑ j, l1 (A i j) ≤ ∏ _i : Fin n, ((n * m + 1 : ℕ) : ℤ) :=
        Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun _ _ => l1_nonneg _)) (fun i _ => hrow i)
    _ = _ := by simp
theorem charpolyRevBound : CharpolyRevBound := by
  intro n M m hM k
  refine (abs_coeff_le_l1 _ k).trans ?_
  unfold Matrix.charpolyRev
  refine (l1_det_le _).trans ?_
  have hent : ∀ i j, l1 ((1 - (X : Polynomial ℤ) • M.map C) i j) ≤
      (if i = j then 1 else 0) + m := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    refine (l1_add _ _).trans ?_
    rw [l1_neg]
    have h1 : l1 (if i = j then (1 : Polynomial ℤ) else 0) = if i = j then 1 else 0 := by
      split_ifs
      · rw [← C_1, ← monomial_zero_left, l1_monomial]; simp
      · exact l1_zero
    have h2 : l1 (X * C (M i j)) ≤ m := by
      rw [X_mul_C, ← monomial_one_one_eq_X, C_mul_monomial, mul_one, l1_monomial]; exact hM i j
    rw [h1]; linarith
  have hrow : ∀ i, ∑ j, l1 ((1 - (X : Polynomial ℤ) • M.map C) i j) ≤ ((n * m + 1 : ℕ) : ℤ) := by
    intro i
    calc ∑ j, l1 ((1 - (X : Polynomial ℤ) • M.map C) i j)
        ≤ ∑ j : Fin n, ((if i = j then 1 else 0) + (m : ℤ)) := Finset.sum_le_sum (fun j _ => hent i j)
      _ = 1 + ((n * m : ℕ) : ℤ) := by rw [Finset.sum_add_distrib]; simp
      _ = _ := by push_cast; ring
  calc ∏ i, ∑ j, l1 ((1 - (X : Polynomial ℤ) • M.map C) i j) ≤ ∏ _i : Fin n, ((n * m + 1 : ℕ) : ℤ) :=
        Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun _ _ => l1_nonneg _)) (fun i _ => hrow i)
    _ = _ := by simp
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open Polynomial
open scoped Matrix
lemma charpolyRev_map_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).charpolyRev = M.charpolyRev.map (Int.castRingHom ℚ) := by
  unfold Matrix.charpolyRev
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]
lemma symm_sq_ker {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : Aᵀ = A) (x : Fin n → ℚ)
    (h : A *ᵥ (A *ᵥ x) = 0) : A *ᵥ x = 0 := by
  have := Matrix.ker_mulVecLin_transpose_mul_self A
  have hx : x ∈ LinearMap.ker (Aᵀ * A).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hA, ← Matrix.mulVec_mulVec, h]
  rw [this, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  exact hx
lemma pow_ker {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : Aᵀ = A) :
    ∀ (k : ℕ) (x : Fin n → ℚ), (A ^ k) *ᵥ x = 0 → A *ᵥ x = 0 := by
  intro k
  induction k with
  | zero => intro x h; rw [pow_zero, Matrix.one_mulVec] at h; rw [h, Matrix.mulVec_zero]
  | succ k ih =>
    intro x h
    rw [pow_succ, ← Matrix.mulVec_mulVec] at h
    exact symm_sq_ker A hA x (ih _ h)
theorem rankViaCharpolyRev : RankViaCharpolyRev := by
  intro n B
  set Bq := B.map (Int.cast : ℤ → ℚ) with hBq
  have hA : (B.transpose * B).map (Int.cast : ℤ → ℚ) = Bqᵀ * Bq := by
    ext i j; simp [Bq, Matrix.mul_apply]
  have h1 : (B.transpose * B).charpolyRev.natDegree = (Bqᵀ * Bq).charpolyRev.natDegree := by
    rw [← hA, charpolyRev_map_int,
      natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
  rw [h1, ← Matrix.reverse_charpoly, Polynomial.reverse_natDegree,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set A := Bqᵀ * Bq with hAdef
  have hsymm : Aᵀ = A := by rw [hAdef, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.charpoly_toLin' A, ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  have hker : Module.End.maxGenEigenspace (Matrix.toLin' A) 0 = LinearMap.ker (Matrix.toLin' A) := by
    ext x
    rw [Module.End.mem_maxGenEigenspace, LinearMap.mem_ker]
    simp only [zero_smul, sub_zero]
    constructor
    · rintro ⟨k, hk⟩
      rw [← Matrix.toLin'_pow, Matrix.toLin'_apply] at hk
      rw [Matrix.toLin'_apply]
      exact pow_ker A hsymm k x hk
    · intro h; exact ⟨1, by rw [pow_one]; exact h⟩
  rw [hker, Matrix.toLin'_apply', hAdef, Matrix.ker_mulVecLin_transpose_mul_self]
  have := LinearMap.finrank_range_add_finrank_ker Bq.mulVecLin
  rw [Module.finrank_fin_fun] at this
  unfold Matrix.rank
  omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl CatalyticMatching.General Matrix Module
variable {n : ℕ}
def Skew (A : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ i j, A j i = -A i j
lemma Skew.diag {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (i : Fin n) : A i i = 0 := by
  have := h i i; linarith
lemma Skew.transpose_eq {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) : Aᵀ = -A := by
  ext i j; simp [h j i]
lemma Skew.vecMul {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (x : Fin n → ℚ) :
    x ᵥ* A = -(A *ᵥ x) := by
  rw [← Matrix.mulVec_transpose, h.transpose_eq, Matrix.neg_mulVec]
lemma Skew.dot {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (x y : Fin n → ℚ) :
    x ⬝ᵥ (A *ᵥ y) = -(y ⬝ᵥ (A *ᵥ x)) := by
  rw [Matrix.dotProduct_mulVec, h.vecMul, neg_dotProduct, dotProduct_comm]
lemma Skew.dot_self {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) (x : Fin n → ℚ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have := h.dot x x; linarith
lemma Skew.dot_ker {A : Matrix (Fin n) (Fin n) ℚ} (h : Skew A) {k : Fin n → ℚ}
    (hk : A *ᵥ k = 0) (x : Fin n → ℚ) : k ⬝ᵥ (A *ᵥ x) = 0 := by
  rw [h.dot, hk, dotProduct_zero, neg_zero]
lemma rank_add_ker (A : Matrix (Fin n) (Fin n) ℚ) :
    A.rank + finrank ℚ (LinearMap.ker A.mulVecLin) = n := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simpa [Matrix.rank] using this
lemma mem_ker {A : Matrix (Fin n) (Fin n) ℚ} {v : Fin n → ℚ} :
    v ∈ LinearMap.ker A.mulVecLin ↔ A *ᵥ v = 0 := by
  simp [LinearMap.mem_ker]
lemma mem_ker_proj {v : Fin n → ℚ} {i : Fin n} :
    v ∈ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) i) ↔ v i = 0 := by
  simp [LinearMap.mem_ker]
lemma exists_mulVec_eq {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) (g : Fin n → ℚ)
    (hg : ∀ k, A *ᵥ k = 0 → g ⬝ᵥ k = 0) : ∃ h, A *ᵥ h = g := by
  classical
  have hmem : dotProductEquiv ℚ (Fin n) g ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro k hk
    simpa using hg k (mem_ker.1 hk)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  set c := (dotProductEquiv ℚ (Fin n)).symm ψ with hc
  have hψc : ψ = dotProductEquiv ℚ (Fin n) c := by simp [hc]
  refine ⟨-c, ?_⟩
  ext i
  have h1 := LinearMap.congr_fun hψ (Pi.single i 1)
  rw [hψc] at h1
  simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, dotProductEquiv_apply_apply] at h1
  rw [hA.dot] at h1
  simp only [dotProduct_single, mul_one, single_dotProduct, one_mul] at h1
  simp [Matrix.mulVec_neg, ← h1]
lemma finrank_le_inf_ker_add_one (K : Submodule ℚ (Fin n → ℚ)) (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) :
    finrank ℚ K ≤ finrank ℚ ↥(K ⊓ LinearMap.ker f) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker f)
  have h2 := Submodule.finrank_le (K ⊔ LinearMap.ker f)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 := Submodule.finrank_le (LinearMap.range f)
  simp only [Module.finrank_fin_fun, Module.finrank_self] at h2 h3 h4
  omega
def pertM (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (d : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun p q => A p q + (if p = i ∧ q = j then d else 0) - (if p = j ∧ q = i then d else 0)
lemma pertM_mulVec (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (d : ℚ) (v : Fin n → ℚ)
    (p : Fin n) : (pertM A i j d *ᵥ v) p =
      (A *ᵥ v) p + (if p = i then d * v j else 0) - (if p = j then d * v i else 0) := by
  simp only [mulVec, dotProduct, pertM, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  · congr 1
    by_cases hp : p = i <;> simp [hp]
  · by_cases hp : p = j <;> simp [hp]
lemma pertM_skew {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) (i j : Fin n) (d : ℚ) :
    Skew (pertM A i j d) := by
  intro p q
  simp only [pertM, hA p q]
  have e1 : (q = i ∧ p = j) ↔ (p = j ∧ q = i) := and_comm
  have e2 : (q = j ∧ p = i) ↔ (p = i ∧ q = j) := and_comm
  simp only [e1, e2]
  ring
lemma pertM_swap (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (d : ℚ) :
    pertM A j i d = pertM A i j (-d) := by
  ext p q; simp only [pertM]; split_ifs <;> ring
lemma pertM_zero (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : pertM A i j 0 = A := by
  ext p q; simp [pertM]
lemma pert_pair {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    {k v : Fin n → ℚ} (hk : A *ᵥ k = 0) (hv : pertM A i j d *ᵥ v = 0) :
    d * (k i * v j - k j * v i) = 0 := by
  have h0 := hA.dot_ker hk v
  have hAv : ∀ p, (A *ᵥ v) p = -(if p = i then d * v j else 0) + (if p = j then d * v i else 0) := by
    intro p
    have := congrFun hv p
    rw [pertM_mulVec] at this
    simp only [Pi.zero_apply] at this
    linarith
  simp only [dotProduct, hAv, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
  linarith
lemma pert_ker_of {A : Matrix (Fin n) (Fin n) ℚ} {i j : Fin n} {d : ℚ} {v : Fin n → ℚ}
    (hv : A *ᵥ v = 0) (hi : v i = 0) (hj : v j = 0) : pertM A i j d *ᵥ v = 0 := by
  ext p; rw [pertM_mulVec, hv]; simp [hi, hj]
lemma ker_of_pert {A : Matrix (Fin n) (Fin n) ℚ} {i j : Fin n} {d : ℚ} {v : Fin n → ℚ}
    (hv : pertM A i j d *ᵥ v = 0) (hi : v i = 0) (hj : v j = 0) : A *ᵥ v = 0 := by
  ext p; have := congrFun hv p; rw [pertM_mulVec] at this; simpa [hi, hj] using this
lemma tmat_skew (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) : Skew (tmat G a) := by
  intro p q
  unfold tmat
  by_cases hpq : G.Adj p q
  · have hqp : G.Adj q p := hpq.symm
    have hne : p ≠ q := G.ne_of_adj hpq
    rcases lt_or_gt_of_ne hne with h | h
    · simp [hpq, hqp, h, not_lt.2 h.le]
    · simp [hpq, hqp, h, not_lt.2 h.le]
  · have hqp : ¬ G.Adj q p := fun h => hpq h.symm
    simp [hpq, hqp]
lemma tmat_adj {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → ℚ} {p q : Fin n}
    (h : tmat G a p q ≠ 0) : G.Adj p q := by
  unfold tmat at h; by_contra hc; simp [hc] at h
lemma tmat_upd (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) {i j : Fin n} (hij : i < j)
    (hadj : G.Adj i j) (y : ℚ) : tmat G (upd a i j y) = pertM (tmat G a) i j (y - a i j) := by
  ext p q
  simp only [tmat, upd, pertM]
  by_cases h1 : p = i ∧ q = j
  · obtain ⟨rfl, rfl⟩ := h1
    have h2 : ¬ (p = q ∧ q = p) := fun h => (ne_of_lt hij) h.1
    simp [hadj, hij, h2]
  by_cases h2 : p = j ∧ q = i
  · obtain ⟨rfl, rfl⟩ := h2
    have hne : p ≠ q := ne_of_gt hij
    simp [hadj.symm, not_lt.2 hij.le, hne]; ring
  simp only [h1, h2, if_false]
  by_cases hpq : G.Adj p q
  · simp only [hpq, if_true]
    by_cases hlt : p < q
    · simp [hlt]
    · simp only [hlt, if_false]
      have : ¬ (q = i ∧ p = j) := fun h => h2 ⟨h.2, h.1⟩
      simp [this]
  · simp [hpq]
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl CatalyticMatching.General Matrix Module
variable {n : ℕ}
lemma exists_nonsing_principal {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) :
    ∃ X : Finset (Fin n), X.card = A.rank ∧
      (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det ≠ 0 := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℚ)
    (v := fun j : Fin n => Aᵀ j) (s := ∅) (t := Set.univ) (linearIndepOn_empty _ _)
    (Set.empty_subset _)
  set X : Finset (Fin n) := b.toFinset with hX
  set e := X.orderEmbOfFin rfl with he
  set u : Fin X.card → (Fin n → ℚ) := fun k => Aᵀ (e k) with hu
  have hmemX : ∀ k, e k ∈ b := by
    intro k; exact Set.mem_toFinset.1 (Finset.orderEmbOfFin_mem X rfl k)
  have hliu : LinearIndependent ℚ u := by
    have := LinearIndependent.comp hli (fun k => (⟨e k, hmemX k⟩ : b)) (by
      intro k l hkl; simpa using congrArg Subtype.val hkl)
    exact this
  have hrange : Set.range u = (fun j : Fin n => Aᵀ j) '' b := by
    have h1 : Set.range e = (X : Set (Fin n)) := Finset.range_orderEmbOfFin X rfl
    have h2 : (X : Set (Fin n)) = b := by simp [hX]
    ext z; constructor
    · rintro ⟨k, rfl⟩; exact ⟨e k, hmemX k, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have : t ∈ Set.range e := by rw [h1, h2]; exact ht
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, rfl⟩
  have hspan' : ∀ t, Aᵀ t ∈ Submodule.span ℚ (Set.range u) := by
    intro t; rw [hrange]; exact hspan ⟨t, Set.mem_univ _, rfl⟩
  refine ⟨X, ?_, ?_⟩
  · have hsp : Submodule.span ℚ (Set.range u) = Submodule.span ℚ (Set.range (fun j => Aᵀ j)) := by
      apply le_antisymm
      · apply Submodule.span_mono; rintro _ ⟨k, rfl⟩; exact ⟨e k, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hspan' t
    have := finrank_span_eq_card hliu
    rw [hsp, Fintype.card_fin] at this
    rw [Matrix.rank, Matrix.range_mulVecLin]
    exact this.symm
  · intro hdet
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
    apply hw0
    have hSw : ∀ m, ∑ k, A (e m) (e k) * w k = 0 := by
      intro m; have := congrFun hw m; simpa [mulVec, dotProduct] using this
    have hz : ∑ k, w k • u k = 0 := by
      ext t
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hspan' t)
      have hrow : ∀ k, A t (e k) = -∑ m, c m * A (e k) (e m) := by
        intro k
        have := congrFun hc (e k)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply] at this
        rw [this, hA t (e k)]; ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply, Pi.zero_apply]
      calc ∑ k, w k * A t (e k) = -∑ m, c m * ∑ k, w k * A (e k) (e m) := by
            simp only [hrow, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl
            intro k _; ring
        _ = 0 := by
            have : ∀ m, ∑ k, w k * A (e k) (e m) = 0 := by
              intro m
              have h := hSw m
              have : ∑ k, w k * A (e k) (e m) = -∑ k, A (e m) (e k) * w k := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
                rw [hA (e m) (e k)]; ring
              rw [this, h, neg_zero]
            simp [this]
    exact funext (Fintype.linearIndependent_iff.1 hliu w hz)
lemma rank_even {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) : Even A.rank := by
  obtain ⟨X, hX, hdet⟩ := exists_nonsing_principal hA
  set S := A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k) with hSdef
  have hS : Sᵀ = -S := by
    ext i j; simp only [S, transpose_apply, submatrix_apply]; exact hA _ _
  have h1 : S.det = (-1) ^ X.card * S.det := by
    have := det_neg S; rw [Fintype.card_fin] at this; rw [← this, ← hS, det_transpose]
  by_contra hodd
  rw [← hX, Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h1
  apply hdet; linarith
lemma card_le_matchingNumber {G : SimpleGraph (Fin n)} (M : Finset G.edgeSet) (hM : IsMatching M) :
    M.card ≤ matchingNumber G := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (by simp [hM])
lemma matchingNumber_le {G : SimpleGraph (Fin n)} {m : ℕ}
    (h : ∀ M : Finset G.edgeSet, IsMatching M → M.card ≤ m) : matchingNumber G ≤ m := by
  classical
  unfold matchingNumber
  exact Finset.sup_le (fun M hM => h M (by simpa using hM))
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl CatalyticMatching.General Matrix Module
variable {n : ℕ}
def InD (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n) : Prop := ∃ k, A *ᵥ k = 0 ∧ k v ≠ 0
def Lsub (A : Matrix (Fin n) (Fin n) ℚ) : Submodule ℚ (Fin n → ℚ) where
  carrier := {l | (∀ v, ¬ InD A v → l v = 0) ∧ ∀ v, InD A v → (A *ᵥ l) v = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨fun v hv => by simp [hx1 v hv, hy1 v hv],
      fun v hv => by simp [Matrix.mulVec_add, hx2 v hv, hy2 v hv]⟩
  zero_mem' := ⟨fun v _ => rfl, fun v _ => by simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    exact ⟨fun v hv => by simp [hx1 v hv], fun v hv => by simp [Matrix.mulVec_smul, hx2 v hv]⟩
structure StructHyp (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℚ) : Prop where
  skew : Skew A
  adj : ∀ p q, A p q ≠ 0 → G.Adj p q
  vec : ∀ i j, G.Adj i j → InD A i → ∃ kh h : Fin n → ℚ, A *ᵥ kh = 0 ∧ kh i = 1 ∧
    A *ᵥ h = kh j • Pi.single i 1 - Pi.single j 1 ∧ ∀ u, ¬ InD A u → h u = 0
variable {G : SimpleGraph (Fin n)} {A : Matrix (Fin n) (Fin n) ℚ}
lemma ker_le_L : LinearMap.ker A.mulVecLin ≤ Lsub A := by
  intro k hk
  rw [mem_ker] at hk
  refine ⟨fun v hv => ?_, fun v _ => by simp [hk]⟩
  by_contra h; exact hv ⟨k, hk, h⟩
lemma L_prop_edge (hS : StructHyp G A) {l : Fin n → ℚ} (hl : l ∈ Lsub A) {i j : Fin n}
    (hadj : G.Adj i j) (hi : InD A i) (hli : l i = 0) : l j = 0 := by
  obtain ⟨kh, h, hkh, hkhi, hh, hhD⟩ := hS.vec i j hadj hi
  have h1 := hS.skew.dot l h
  have h2 : h ⬝ᵥ (A *ᵥ l) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : InD A v
    · rw [hl.2 v hv, mul_zero]
    · rw [hhD v hv, zero_mul]
  rw [h2, neg_zero, hh] at h1
  simp [dotProduct_sub, dotProduct_smul, hli] at h1
  linarith
lemma L_ej (hS : StructHyp G A) {i j : Fin n} (hadj : G.Adj i j) (hi : InD A i)
    (hj : ¬ InD A j) : ∃ l ∈ Lsub A, A *ᵥ l = Pi.single j 1 := by
  obtain ⟨kh, h, hkh, hkhi, hh, hhD⟩ := hS.vec i j hadj hi
  have hkhj : kh j = 0 := by by_contra hc; exact hj ⟨kh, hkh, hc⟩
  refine ⟨-h, ⟨fun v hv => by simp [hhD v hv], fun v hv => ?_⟩, ?_⟩
  · have hvj : v ≠ j := fun e => hj (e ▸ hv)
    simp [Matrix.mulVec_neg, hh, hkhj, hvj]
  · simp [Matrix.mulVec_neg, hh, hkhj]
lemma finrank_K_add_J_le (J : Finset (Fin n))
    (hJ : ∀ j ∈ J, ∃ l ∈ Lsub A, A *ᵥ l = Pi.single j 1) :
    finrank ℚ (LinearMap.ker A.mulVecLin) + J.card ≤ finrank ℚ (Lsub A) := by
  set f := A.mulVecLin.domRestrict (Lsub A) with hf
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank ℚ (LinearMap.ker f) = finrank ℚ (LinearMap.ker A.mulVecLin) := by
    rw [hf, LinearMap.ker_domRestrict]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe ker_le_L)
  have hmem : ∀ j : J, Pi.single (j : Fin n) (1:ℚ) ∈ LinearMap.range f := by
    intro j
    obtain ⟨l, hl, hAl⟩ := hJ j j.2
    exact ⟨⟨l, hl⟩, by simp [f, hAl]⟩
  have hli : LinearIndependent ℚ
      (fun j : J => (⟨Pi.single (j : Fin n) (1:ℚ), hmem j⟩ : LinearMap.range f)) := by
    apply LinearIndependent.of_comp (LinearMap.range f).subtype
    have := (Pi.basisFun ℚ (Fin n)).linearIndependent.comp (fun j : J => (j : Fin n))
      Subtype.val_injective
    simpa [Function.comp_def] using this
  have h3 := hli.fintype_card_le_finrank
  simp only [Fintype.card_coe] at h3
  omega
def Rel (G : SimpleGraph (Fin n)) (A : Matrix (Fin n) (Fin n) ℚ) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun x y => InD A x ∧ InD A y ∧ G.Adj x y)
lemma rel_symm {x y : Fin n} (h : Rel G A x y) : Rel G A y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih
lemma rel_inD {x y : Fin n} (hx : InD A x) (h : Rel G A x y) : InD A y := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact hbc.2.1
lemma L_prop (hS : StructHyp G A) {l : Fin n → ℚ} (hl : l ∈ Lsub A) {v w : Fin n}
    (hv : l v = 0) (h : Rel G A v w) : l w = 0 := by
  induction h with
  | refl => exact hv
  | tail _ hbc ih => exact L_prop_edge hS hl hbc.2.2 hbc.1 ih
lemma class_odd (hS : StructHyp G A) {v : Fin n} (hv : InD A v) (C : Finset (Fin n))
    (hmemC : ∀ w, w ∈ C ↔ Rel G A v w) : Odd C.card := by
  classical
  have hvC : v ∈ C := (hmemC v).2 Relation.ReflTransGen.refl
  set B : Matrix (Fin n) (Fin n) ℚ := fun p q => if p ∈ C ∧ q ∈ C then A p q else 0 with hB
  have hBs : Skew B := by
    intro p q; simp only [B]
    by_cases hp : p ∈ C <;> by_cases hq : q ∈ C <;> simp [hp, hq, hS.skew p q]
  set Z := LinearMap.ker (LinearMap.funLeft ℚ ℚ (Subtype.val : C → Fin n)) with hZ
  have hmemZ : ∀ x, x ∈ Z ↔ ∀ q ∈ C, x q = 0 := by
    intro x; simp only [Z, LinearMap.mem_ker]; constructor
    · intro h q hq; exact congrFun h ⟨q, hq⟩
    · intro h; funext q; exact h q.1 q.2
  have hBx : ∀ x p, (B *ᵥ x) p =
      if p ∈ C then ∑ q, (if q ∈ C then A p q * x q else 0) else 0 := by
    intro x p
    by_cases hp : p ∈ C
    · simp only [B, mulVec, dotProduct, hp, true_and, if_true, ite_mul, zero_mul]
    · simp [B, mulVec, dotProduct, hp]
  have hCD : ∀ w ∈ C, InD A w := fun w hw => rel_inD hv ((hmemC w).1 hw)
  have hclos : ∀ p ∈ C, ∀ q, A p q ≠ 0 → InD A q → q ∈ C := by
    intro p hp q hpq hq
    exact (hmemC q).2 (Relation.ReflTransGen.tail ((hmemC p).1 hp) ⟨hCD p hp, hq, hS.adj p q hpq⟩)
  obtain ⟨k, hk, hkv⟩ := hv
  have hZle : Z ≤ LinearMap.ker B.mulVecLin := by
    intro x hx; rw [mem_ker]; ext p; rw [hBx]
    split_ifs
    · apply Finset.sum_eq_zero; intro q _
      split_ifs with hq
      · rw [(hmemZ x).1 hx q hq, mul_zero]
      · rfl
    · rfl
  have hkB : k ∈ LinearMap.ker B.mulVecLin := by
    rw [mem_ker]; ext p; rw [hBx]
    split_ifs with hp
    · have : ∑ q, (if q ∈ C then A p q * k q else 0) = ∑ q, A p q * k q := by
        apply Finset.sum_congr rfl; intro q _
        split_ifs with hq
        · rfl
        · by_cases hz : A p q * k q = 0
          · rw [hz]
          · exfalso; exact hq (hclos p hp q (left_ne_zero_of_mul hz) ⟨k, hk, right_ne_zero_of_mul hz⟩)
      rw [this]; exact congrFun hk p
    · rfl
  have hsub : LinearMap.ker B.mulVecLin ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) v)) ≤ Z := by
    intro x hx
    simp only [Submodule.mem_inf, mem_ker, mem_ker_proj] at hx
    set xc : Fin n → ℚ := fun q => if q ∈ C then x q else 0 with hxc
    have hxcL : xc ∈ Lsub A := by
      refine ⟨fun q hq => ?_, fun p hp => ?_⟩
      · have : q ∉ C := fun h => hq (hCD q h)
        simp [xc, this]
      · simp only [mulVec, dotProduct, xc]
        by_cases hpC : p ∈ C
        · have := congrFun hx.1 p
          simp only [Pi.zero_apply] at this
          rw [hBx, if_pos hpC] at this
          refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) this
          split_ifs <;> simp
        · apply Finset.sum_eq_zero; intro q _
          split_ifs with hq
          · by_contra hz
            apply hpC
            have hApq : A p q ≠ 0 := left_ne_zero_of_mul hz
            have hAqp : A q p ≠ 0 := by rw [hS.skew p q]; exact neg_ne_zero.2 hApq
            exact hclos q hq p hAqp hp
          · simp
    rw [hmemZ]; intro q hq
    have h0 : xc v = 0 := by simp [xc, hvC, hx.2]
    have := L_prop hS hxcL h0 ((hmemC q).1 hq)
    simpa [xc, hq] using this
  have hlt : Z < LinearMap.ker B.mulVecLin := by
    rw [SetLike.lt_iff_le_and_exists]
    exact ⟨hZle, k, hkB, fun h => hkv ((hmemZ k).1 h v hvC)⟩
  have f1 := Submodule.finrank_lt_finrank_of_lt hlt
  have f2 := finrank_le_inf_ker_add_one (LinearMap.ker B.mulVecLin) ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) v))
  have f3 := Submodule.finrank_mono hsub
  have f4 : finrank ℚ Z + C.card = n := by
    have := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft ℚ ℚ (Subtype.val : C → Fin n))
    rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective ℚ ℚ _ Subtype.val_injective),
      finrank_top] at this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at this
    rw [← hZ] at this
    omega
  have f5 := rank_add_ker B
  obtain ⟨r, hr⟩ := rank_even hBs
  have hC1 : 1 ≤ C.card := Finset.card_pos.2 ⟨v, hvC⟩
  rw [Nat.odd_iff]
  omega
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl CatalyticMatching.General Matrix Module
variable {n : ℕ}
def ends (z : Sym2 (Fin n)) : Finset (Fin n) := Finset.univ.filter (· ∈ z)
lemma mem_ends {z : Sym2 (Fin n)} {v : Fin n} : v ∈ ends z ↔ v ∈ z := by simp [ends]
lemma card_ends {z : Sym2 (Fin n)} (hz : ¬ z.IsDiag) : (ends z).card = 2 := by
  revert hz
  refine Sym2.ind (fun x y hz => ?_) z
  have hxy : x ≠ y := fun h => hz (Sym2.mk_isDiag_iff.2 h)
  have : ends s(x, y) = {x, y} := by ext v; simp [ends, Sym2.mem_iff]
  rw [this, Finset.card_pair hxy]
variable {G : SimpleGraph (Fin n)}
lemma card_biUnion_ends {M S : Finset G.edgeSet} (hM : IsMatching M) (hS : S ⊆ M) :
    (S.biUnion (fun e => ends (e : Sym2 (Fin n)))).card = 2 * S.card := by
  classical
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun e _ => card_ends (G.not_isDiag_of_mem_edgeSet e.2)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  · intro x hx y hy hxy
    show Disjoint (ends (x : Sym2 (Fin n))) (ends (y : Sym2 (Fin n)))
    exact Finset.disjoint_left.2 (fun v hv hv' =>
      hxy (hM v x (hS hx) y (hS hy) (mem_ends.1 hv) (mem_ends.1 hv')))
variable {A : Matrix (Fin n) (Fin n) ℚ}
theorem two_card_le_rank (hS : StructHyp G A) (M : Finset G.edgeSet) (hM : IsMatching M) :
    2 * M.card ≤ A.rank := by
  classical
  set J : Finset (Fin n) := Finset.univ.filter (fun j => ¬ InD A j ∧ ∃ i, InD A i ∧ G.Adj i j)
    with hJdef
  have hJ : ∀ j ∈ J, ∃ l ∈ Lsub A, A *ᵥ l = Pi.single j 1 := by
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hj, i, hi, hadj⟩ := hj
    exact L_ej hS hadj hi hj
  have hKJ := finrank_K_add_J_le J hJ
  set cov := M.biUnion (fun e : G.edgeSet => ends (e : Sym2 (Fin n))) with hcovdef
  have hcov : cov.card = 2 * M.card := card_biUnion_ends hM (subset_refl M)
  set Exp := Finset.univ \ cov with hExpdef
  have hExp : Exp.card + 2 * M.card = n := by
    rw [← hcov]
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cov)
    simpa using this
  set W2 : Finset (Fin n) := Finset.univ.filter (fun w => ∃ j, j ∈ J ∧ ∃ e ∈ M,
    w ∈ (e : Sym2 (Fin n)) ∧ j ∈ (e : Sym2 (Fin n)) ∧ j ≠ w) with hW2def
  have hW2 : W2.card ≤ J.card := by
    let mate : Fin n → Fin n := fun w =>
      if h : ∃ j, j ∈ J ∧ ∃ e ∈ M, w ∈ (e : Sym2 (Fin n)) ∧ j ∈ (e : Sym2 (Fin n)) ∧ j ≠ w
      then h.choose else w
    have hmate : ∀ w ∈ W2, mate w ∈ J ∧ ∃ e ∈ M, w ∈ (e : Sym2 (Fin n)) ∧
        mate w ∈ (e : Sym2 (Fin n)) ∧ mate w ≠ w := by
      intro w hw
      simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [mate, dif_pos hw]
      exact hw.choose_spec
    apply Finset.card_le_card_of_injOn mate (fun w hw => (hmate w hw).1)
    intro w hw w' hw' heq
    obtain ⟨-, e, he, hwe, hje, hjw⟩ := hmate w hw
    obtain ⟨-, e', he', hwe', hje', hjw'⟩ := hmate w' hw'
    rw [← heq] at hje' hjw'
    have hee : e = e' := hM (mate w) e he e' he' hje hje'
    subst hee
    have h1 := (Sym2.mem_and_mem_iff hjw.symm).1 ⟨hwe, hje⟩
    rw [h1, Sym2.mem_iff] at hwe'
    rcases hwe' with h | h
    · exact h.symm
    · exact absurd h.symm hjw'
  set W : Finset (Fin n) := Finset.univ.filter (fun w => InD A w ∧ (w ∈ Exp ∨ w ∈ W2)) with hWdef
  have hW : W.card ≤ Exp.card + W2.card := by
    have hsub : W ⊆ Exp ∪ W2 := by
      intro w hw
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_union.2 hw.2
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hinj : ∀ l ∈ Lsub A, (∀ w ∈ W, l w = 0) → l = 0 := by
    intro l hl hzero
    by_contra hne
    obtain ⟨v, hlv⟩ := Function.ne_iff.1 hne
    have hvD : InD A v := by by_contra h; exact hlv (hl.1 v h)
    set C : Finset (Fin n) := Finset.univ.filter (fun w => Rel G A v w) with hCdef
    have hmemC : ∀ w, w ∈ C ↔ Rel G A v w := by simp [C]
    have hCnz : ∀ w ∈ C, l w ≠ 0 := fun w hw h0 =>
      hlv (L_prop hS hl h0 (rel_symm ((hmemC w).1 hw)))
    have hCD : ∀ w ∈ C, InD A w := fun w hw => rel_inD hvD ((hmemC w).1 hw)
    have hCW : ∀ w ∈ C, w ∉ W := fun w hw hwW => hCnz w hw (hzero w hwW)
    have hCcov : ∀ w ∈ C, w ∈ cov := by
      intro w hw
      by_contra hc
      apply hCW w hw
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hCD w hw, Or.inl (by simp [Exp, hc])⟩
    set MC := M.filter (fun e : G.edgeSet => ∃ w ∈ C, w ∈ (e : Sym2 (Fin n))) with hMCdef
    have hCeq : C = MC.biUnion (fun e : G.edgeSet => ends (e : Sym2 (Fin n))) := by
      ext x
      constructor
      · intro hx
        obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 (hCcov x hx)
        exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, x, hx, mem_ends.1 hxe⟩, hxe⟩
      · intro hx
        obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨heM, w, hwC, hwe⟩ := Finset.mem_filter.1 he
        rw [mem_ends] at hxe
        by_cases hxw : x = w
        · rw [hxw]; exact hwC
        have h1 := (Sym2.mem_and_mem_iff (Ne.symm hxw)).1 ⟨hwe, hxe⟩
        have hadj : G.Adj w x := by
          have := e.2; rw [h1] at this; exact (SimpleGraph.mem_edgeSet G).1 this
        by_cases hxD : InD A x
        · exact (hmemC x).2 (Relation.ReflTransGen.tail ((hmemC w).1 hwC) ⟨hCD w hwC, hxD, hadj⟩)
        · exfalso
          apply hCW w hwC
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hCD w hwC, Or.inr ?_⟩
          simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨x, ?_, e, heM, hwe, hxe, hxw⟩
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxD, w, hCD w hwC, hadj⟩
    have hcardC : C.card = 2 * MC.card := by
      rw [hCeq]; exact card_biUnion_ends hM (Finset.filter_subset _ _)
    have hodd := class_odd hS hvD C hmemC
    rw [Nat.odd_iff] at hodd
    omega
  have hLW : finrank ℚ (Lsub A) ≤ W.card := by
    let g : Lsub A →ₗ[ℚ] (W → ℚ) :=
      (LinearMap.funLeft ℚ ℚ (Subtype.val : W → Fin n)) ∘ₗ (Lsub A).subtype
    have hg : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro l hl
      apply Subtype.ext
      apply hinj l.1 l.2
      intro w hw
      exact congrFun hl ⟨w, hw⟩
    have := LinearMap.finrank_le_finrank_of_injective hg
    simpa using this
  have hrk := rank_add_ker A
  omega
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl Matrix Module
variable {n : ℕ}
lemma zrc_mulVec (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) (x : Fin n → ℚ) (p : Fin n) :
    (zrc A u *ᵥ x) p = if p = u then 0 else (A *ᵥ (x - x u • Pi.single u 1)) p := by
  by_cases hp : p = u
  · simp [zrc, mulVec, dotProduct, hp]
  · simp only [zrc, mulVec, dotProduct, hp, if_false, false_or]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q = u
    · subst hq; simp
    · simp [hq]
lemma zrc_eq_mul (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) :
    zrc A u = diagonal (fun t => if t = u then (0:ℚ) else 1) * A *
      diagonal (fun t => if t = u then (0:ℚ) else 1) := by
  ext p q
  rw [mul_diagonal, diagonal_mul]
  by_cases hp : p = u <;> by_cases hq : q = u <;> simp [zrc, hp, hq]
lemma rank_zrc_le (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n) : (zrc A u).rank ≤ A.rank := by
  rw [zrc_eq_mul]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
lemma mem_defi_iff {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) (u : Fin n) :
    u ∈ defi A ↔ ∃ k, A *ᵥ k = 0 ∧ k u ≠ 0 := by
  classical
  have hdef : u ∈ defi A ↔ (zrc A u).rank = A.rank := by
    unfold defi; simp
  rw [hdef]
  have hZ := rank_add_ker (zrc A u)
  have hK := rank_add_ker A
  constructor
  · intro heq
    by_contra hno
    push Not at hno
    have hlt : LinearMap.ker A.mulVecLin < LinearMap.ker (zrc A u).mulVecLin := by
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨fun k hk => ?_, Pi.single u 1, ?_, ?_⟩
      · rw [mem_ker] at hk ⊢
        have hku := hno k hk
        ext p; rw [zrc_mulVec]; simp [hku, hk]
      · rw [mem_ker]; ext p; rw [zrc_mulVec]; simp
      · rw [mem_ker]; intro h; have := hno _ h; simp at this
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · rintro ⟨k0, hk0, hk0u⟩
    apply le_antisymm (rank_zrc_le A u)
    let f : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      LinearMap.id - (LinearMap.proj u).smulRight (Pi.single u 1) +
        (LinearMap.proj u).smulRight ((k0 u)⁻¹ • k0)
    have hf : ∀ x, f x = x - x u • Pi.single u 1 + x u • ((k0 u)⁻¹ • k0) := by
      intro x; simp [f]
    have hfinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rw [hf] at hx
      have hxu : x u = 0 := by
        have := congrFun hx u
        simpa [hk0u] using this
      simpa [hxu] using hx
    have hmap : ∀ x ∈ LinearMap.ker (zrc A u).mulVecLin, f x ∈ LinearMap.ker A.mulVecLin := by
      intro x hx
      rw [mem_ker] at hx ⊢
      have hw : ∀ p, p ≠ u → (A *ᵥ (x - x u • Pi.single u 1)) p = 0 := by
        intro p hp; have := congrFun hx p; rw [zrc_mulVec] at this; simpa [hp] using this
      have hpair := hA.dot_ker hk0 (x - x u • Pi.single u 1)
      have hwu : (A *ᵥ (x - x u • Pi.single u 1)) u = 0 := by
        rw [dotProduct, Finset.sum_eq_single u] at hpair
        · exact (mul_eq_zero.1 hpair).resolve_left hk0u
        · intro p _ hp; rw [hw p hp, mul_zero]
        · simp
      have hAw : A *ᵥ (x - x u • Pi.single u 1) = 0 := by
        ext p; by_cases hp : p = u
        · subst hp; exact hwu
        · exact hw p hp
      rw [hf, Matrix.mulVec_add, hAw, Matrix.mulVec_smul, Matrix.mulVec_smul, hk0]; simp
    let g : LinearMap.ker (zrc A u).mulVecLin →ₗ[ℚ] LinearMap.ker A.mulVecLin :=
      LinearMap.codRestrict _ (f ∘ₗ (LinearMap.ker (zrc A u).mulVecLin).subtype)
        (fun x => hmap x x.2)
    have hginj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      apply hfinj
      exact congrArg Subtype.val hxy
    have := LinearMap.finrank_le_finrank_of_injective hginj
    omega
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl CatalyticMatching.General Matrix Module
variable {n : ℕ}
lemma pert_ker_nonprop {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    (hd : d ≠ 0) {k k' : Fin n → ℚ} (hk : A *ᵥ k = 0) (hk' : A *ᵥ k' = 0)
    (hkk : k i * k' j ≠ k j * k' i) {v : Fin n → ℚ} (hv : pertM A i j d *ᵥ v = 0) :
    v i = 0 ∧ v j = 0 ∧ A *ᵥ v = 0 := by
  have h1 := (mul_eq_zero.1 (pert_pair hA hk hv)).resolve_left hd
  have h2 := (mul_eq_zero.1 (pert_pair hA hk' hv)).resolve_left hd
  have hne : k i * k' j - k j * k' i ≠ 0 := sub_ne_zero.2 hkk
  have hvi : v i = 0 := by
    have : (k i * k' j - k j * k' i) * v i = 0 := by linear_combination (k' i) * h1 - (k i) * h2
    exact (mul_eq_zero.1 this).resolve_left hne
  have hvj : v j = 0 := by
    have : (k i * k' j - k j * k' i) * v j = 0 := by linear_combination (k' j) * h1 - (k j) * h2
    exact (mul_eq_zero.1 this).resolve_left hne
  exact ⟨hvi, hvj, ker_of_pert hv hvi hvj⟩
lemma rank_pert_eq_add_two {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    (hd : d ≠ 0) {k k' : Fin n → ℚ} (hk : A *ᵥ k = 0) (hk' : A *ᵥ k' = 0)
    (hkk : k i * k' j ≠ k j * k' i) : (pertM A i j d).rank = A.rank + 2 := by
  have heq : ((LinearMap.ker (Matrix.mulVecLin (pertM A i j d)))) = (((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) j)) := by
    ext v
    simp only [Submodule.mem_inf, mem_ker, mem_ker_proj]
    constructor
    · intro hv
      obtain ⟨h1, h2, h3⟩ := pert_ker_nonprop hA hd hk hk' hkk hv
      exact ⟨⟨h3, h1⟩, h2⟩
    · rintro ⟨⟨h3, h1⟩, h2⟩; exact pert_ker_of h3 h1 h2
  have l1 := finrank_le_inf_ker_add_one ((LinearMap.ker (Matrix.mulVecLin A))) ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i))
  have l2 := finrank_le_inf_ker_add_one (((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i))) ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) j))
  have s1 : ((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i)) < ((LinearMap.ker (Matrix.mulVecLin A))) := by
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨inf_le_left, ?_⟩
    by_cases hki : k i = 0
    · refine ⟨k', mem_ker.2 hk', fun h => ?_⟩
      have : k' i = 0 := mem_ker_proj.1 (Submodule.mem_inf.1 h).2
      apply hkk; rw [hki, this]; ring
    · exact ⟨k, mem_ker.2 hk, fun h => hki (mem_ker_proj.1 (Submodule.mem_inf.1 h).2)⟩
  have s2 : (((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) j)) <
      ((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i)) := by
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨inf_le_left, k' i • k - k i • k', ?_, ?_⟩
    · simp only [Submodule.mem_inf, mem_ker, mem_ker_proj]
      refine ⟨by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hk, hk']; simp, ?_⟩
      simp; ring
    · intro h
      have : (k' i • k - k i • k') j = 0 := mem_ker_proj.1 (Submodule.mem_inf.1 h).2
      simp at this
      apply hkk; linarith
  have f1 := Submodule.finrank_lt_finrank_of_lt s1
  have f2 := Submodule.finrank_lt_finrank_of_lt s2
  have r1 := rank_add_ker A
  have r2 := rank_add_ker (pertM A i j d)
  rw [heq] at r2
  omega
lemma rank_pert_gt {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} {d : ℚ}
    (hd : d ≠ 0) {k k' : Fin n → ℚ} (hk : A *ᵥ k = 0) (hk' : A *ᵥ k' = 0)
    (hkk : k i * k' j ≠ k j * k' i) : A.rank < (pertM A i j d).rank := by
  rw [rank_pert_eq_add_two hA hd hk hk' hkk]; omega
lemma rank_pert_le {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} (d : ℚ)
    (hprop : ∀ k k' : Fin n → ℚ, A *ᵥ k = 0 → A *ᵥ k' = 0 → k i * k' j = k j * k' i) :
    (pertM A i j d).rank ≤ A.rank := by
  have hsub : ∃ f : (Fin n → ℚ) →ₗ[ℚ] ℚ, ((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker f ≤ ((LinearMap.ker (Matrix.mulVecLin (pertM A i j d)))) := by
    by_cases hex : ∃ k0, A *ᵥ k0 = 0 ∧ k0 i ≠ 0
    · obtain ⟨k0, hk0, hk0i⟩ := hex
      refine ⟨(LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i), fun v hv => ?_⟩
      simp only [Submodule.mem_inf, mem_ker, mem_ker_proj] at hv ⊢
      have := hprop k0 v hk0 hv.1
      rw [hv.2, mul_zero] at this
      have hvj : v j = 0 := (mul_eq_zero.1 this).resolve_left hk0i
      exact pert_ker_of hv.1 hv.2 hvj
    · push Not at hex
      refine ⟨(LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) j), fun v hv => ?_⟩
      simp only [Submodule.mem_inf, mem_ker, mem_ker_proj] at hv ⊢
      exact pert_ker_of hv.1 (hex v hv.1) hv.2
  obtain ⟨f, hf⟩ := hsub
  have l1 := finrank_le_inf_ker_add_one ((LinearMap.ker (Matrix.mulVecLin A))) f
  have l2 := Submodule.finrank_mono hf
  have r1 := rank_add_ker A
  have r2 := rank_add_ker (pertM A i j d)
  obtain ⟨r, hr⟩ := rank_even hA
  obtain ⟨r', hr'⟩ := rank_even (pertM_skew hA i j d)
  omega
theorem rankJump_thm : RankJump := by
  intro n G a i j hij hadj y hlt y' hy'
  rw [tmat_upd G a hij hadj] at hlt ⊢
  have hA := tmat_skew G a
  by_cases hex : ∃ k k' : Fin n → ℚ, (tmat G a) *ᵥ k = 0 ∧ (tmat G a) *ᵥ k' = 0 ∧
      k i * k' j ≠ k j * k' i
  · obtain ⟨k, k', hk, hk', hkk⟩ := hex
    exact rank_pert_eq_add_two hA (sub_ne_zero.2 hy') hk hk' hkk
  · push Not at hex
    exact absurd (rank_pert_le hA (y - a i j) hex) (not_le.2 hlt)
theorem defiPersist_thm : DefiPersist := by
  intro n G a i j hij hadj y u hrank hu' hu y' hy'
  rw [tmat_upd G a hij hadj] at hrank hu' ⊢
  have hA : Skew (tmat G a) := tmat_skew G a
  have hne : i ≠ j := ne_of_lt hij
  have hd'0 : y' - a i j ≠ 0 := sub_ne_zero.2 hy'
  generalize y - a i j = d at hrank hu'
  generalize y' - a i j = d' at hd'0 ⊢
  generalize tmat G a = A at hA hrank hu hu' ⊢
  rw [mem_defi_iff (pertM_skew hA i j d)] at hu'
  rw [mem_defi_iff hA] at hu
  rw [mem_defi_iff (pertM_skew hA i j d')]
  push Not at hu
  obtain ⟨g, hg, hgu⟩ := hu'
  have hd0 : d ≠ 0 := by
    intro h; rw [h, pertM_zero] at hg; exact hgu (hu g hg)
  by_cases hex : ∃ k0, A *ᵥ k0 = 0 ∧ (k0 i ≠ 0 ∨ k0 j ≠ 0)
  · obtain ⟨k0, hk0, hk0n⟩ := hex
    have hp := (mul_eq_zero.1 (pert_pair hA hk0 hg)).resolve_left hd0
    obtain ⟨k, hk, hki, hkj⟩ : ∃ k, A *ᵥ k = 0 ∧ k i = g i ∧ k j = g j := by
      rcases hk0n with h0 | h0
      · refine ⟨(g i / k0 i) • k0, by rw [Matrix.mulVec_smul, hk0, smul_zero], ?_, ?_⟩
        · simp [h0]
        · simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination -hp
      · refine ⟨(g j / k0 j) • k0, by rw [Matrix.mulVec_smul, hk0, smul_zero], ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination hp
        · simp [h0]
    by_cases hdd : d' = d
    · exact ⟨g, by rw [hdd]; exact hg, hgu⟩
    have hdd' : d - d' ≠ 0 := sub_ne_zero.2 (Ne.symm hdd)
    obtain ⟨t, htt⟩ : ∃ t, t * (d - d') = d' := ⟨d' / (d - d'), by field_simp⟩
    have ht0 : t ≠ 0 := by
      intro h; rw [h, zero_mul] at htt; exact hd'0 htt.symm
    have hAg : ∀ p, (A *ᵥ g) p = -(if p = i then d * g j else 0) + (if p = j then d * g i else 0) := by
      intro p; have := congrFun hg p; rw [pertM_mulVec] at this
      simp only [Pi.zero_apply] at this; linarith
    refine ⟨t • g + k, ?_, ?_⟩
    · ext p
      rw [pertM_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hk]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, hAg, hki, hkj]
      by_cases hpi : p = i
      · simp [hpi, hne]; linear_combination -(g j) * htt
      · by_cases hpj : p = j
        · simp [hpj, hne.symm]; linear_combination (g i) * htt
        · simp [hpi, hpj]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu k hk, add_zero]
      exact mul_ne_zero ht0 hgu
  · push Not at hex
    have hle : ((LinearMap.ker (Matrix.mulVecLin A))) ≤ ((LinearMap.ker (Matrix.mulVecLin (pertM A i j d)))) := by
      intro v hv; rw [mem_ker] at hv ⊢
      exact pert_ker_of hv (hex v hv).1 (hex v hv).2
    have r1 := rank_add_ker A
    have r2 := rank_add_ker (pertM A i j d)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have : g ∈ ((LinearMap.ker (Matrix.mulVecLin (pertM A i j d)))) := mem_ker.2 hg
    rw [← heq, mem_ker] at this
    exact absurd (hu g this) hgu
theorem improvesPotential_thm : ImprovesPotential := by
  intro n A A' h
  have hr : A.rank ≤ n := by
    have := rank_add_ker A; omega
  have hd : (defi A).card ≤ n := by
    have := Finset.card_le_univ (defi A); simpa using this
  rcases h with h | ⟨h1, h2⟩
  · have : (n + 1) * A.rank + (n + 1) ≤ (n + 1) * A'.rank := by
      have := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt h); linarith
    omega
  · rw [h1]; have := Finset.card_lt_card h2; omega
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl CatalyticMatching.General Matrix Module
variable {n : ℕ}
lemma pl_improves {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) {i j : Fin n} (hij : i ≠ j)
    {kh h : Fin n → ℚ} (hkh : A *ᵥ kh = 0) (hkhi : kh i = 1)
    (hprop : ∀ k, A *ᵥ k = 0 → k j = kh j * k i)
    (hh : A *ᵥ h = kh j • Pi.single i 1 - Pi.single j 1) {u : Fin n}
    (hu : ∀ k, A *ᵥ k = 0 → k u = 0) (hhu : h u ≠ 0) :
    ∃ B : Finset ℚ, B.card < n ∧ ∀ d ∉ B, Improves A (pertM A i j d) := by
  classical
  set D := defi A with hD
  have hiD : i ∈ D := (mem_defi_iff hA i).2 ⟨kh, hkh, by rw [hkhi]; exact one_ne_zero⟩
  have huD : u ∉ D := fun hm => by
    obtain ⟨k, hk, hku⟩ := (mem_defi_iff hA u).1 hm; exact hku (hu k hk)
  let bad : Fin n → ℚ := fun v => -kh v / (h i * kh v - h v)
  refine ⟨insert 0 ((D.erase i).image bad), ?_, ?_⟩
  · have h1 := Finset.card_insert_le (0:ℚ) ((D.erase i).image bad)
    have h2 := Finset.card_image_le (s := D.erase i) (f := bad)
    have h3 := Finset.card_erase_of_mem hiD
    have h4 := Finset.card_lt_univ_of_notMem huD
    have h5 : 0 < D.card := Finset.card_pos.2 ⟨i, hiD⟩
    simp only [Fintype.card_fin] at h4
    omega
  intro d hdB
  have hd0 : d ≠ 0 := fun h0 => hdB (by simp [h0])
  have hdbad : ∀ v ∈ D, v ≠ i → d ≠ bad v := fun v hv hvi he =>
    hdB (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨v, Finset.mem_erase.2 ⟨hvi, hv⟩, he.symm⟩))
  have hA' := pertM_skew hA i j d
  have hhj : h j = kh j * h i := by
    have := hA.dot_self h
    rw [hh] at this
    simp [dotProduct_sub, dotProduct_smul] at this
    linear_combination -this
  have hrk : A.rank ≤ (pertM A i j d).rank := by
    have s1 : ((LinearMap.ker (Matrix.mulVecLin (pertM A i j d)))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i)) ≤ ((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i)) := by
      intro v hv
      simp only [Submodule.mem_inf, mem_ker, mem_ker_proj] at hv ⊢
      have hp := (mul_eq_zero.1 (pert_pair hA hkh hv.1)).resolve_left hd0
      rw [hkhi, hv.2, one_mul, mul_zero, sub_zero] at hp
      exact ⟨ker_of_pert hv.1 hv.2 hp, hv.2⟩
    have s2 : ((LinearMap.ker (Matrix.mulVecLin A))) ⊓ LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i)) < ((LinearMap.ker (Matrix.mulVecLin A))) := by
      rw [SetLike.lt_iff_le_and_exists]
      exact ⟨inf_le_left, kh, mem_ker.2 hkh, fun hm => by
        have := mem_ker_proj.1 (Submodule.mem_inf.1 hm).2; rw [hkhi] at this
        exact one_ne_zero this⟩
    have l1 := finrank_le_inf_ker_add_one ((LinearMap.ker (Matrix.mulVecLin (pertM A i j d)))) ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin _ => ℚ) i))
    have l2 := Submodule.finrank_mono s1
    have l3 := Submodule.finrank_lt_finrank_of_lt s2
    have r1 := rank_add_ker A
    have r2 := rank_add_ker (pertM A i j d)
    omega
  rcases lt_or_eq_of_le hrk with hlt | heq
  · exact Or.inl hlt
  right
  refine ⟨heq.symm, ?_⟩
  set g : Fin n → ℚ := (-d) • h + (1 + d * h i) • kh with hgdef
  have hgi : g i = 1 := by simp [g, hkhi]
  have hgj : g j = kh j := by simp [g, hhj]; ring
  have hg : pertM A i j d *ᵥ g = 0 := by
    have hAg : A *ᵥ g = (-d) • (kh j • Pi.single i 1 - Pi.single j 1) := by
      rw [hgdef, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hh, hkh, smul_zero,
        add_zero]
    ext p
    rw [pertM_mulVec, hgi, hgj, hAg]
    by_cases hpi : p = i
    · simp [hpi, hij]
    · by_cases hpj : p = j
      · simp [hpj, hij.symm]
      · simp [hpi, hpj]
  have hsub : D ⊆ defi (pertM A i j d) := by
    intro v hv
    rw [mem_defi_iff hA']
    by_cases hvi : v = i
    · exact ⟨g, hg, by rw [hvi, hgi]; exact one_ne_zero⟩
    obtain ⟨k, hk, hkv⟩ := (mem_defi_iff hA v).1 hv
    by_cases hkhv : kh v = 0
    · refine ⟨k - k i • kh, ?_, ?_⟩
      · have hk'A : A *ᵥ (k - k i • kh) = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hk, hkh]; simp
        have hk'i : (k - k i • kh) i = 0 := by simp [hkhi]
        exact pert_ker_of hk'A hk'i (by rw [hprop _ hk'A, hk'i, mul_zero])
      · simp [hkhv, hkv]
    · refine ⟨g, hg, ?_⟩
      intro hgv
      apply hdbad v hv hvi
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgv
      have hc : h i * kh v - h v ≠ 0 := by
        intro hc; apply hkhv; linear_combination hgv - d * hc
      simp only [bad]
      rw [eq_div_iff hc]
      linear_combination hgv
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨u, ?_, huD⟩
  rw [mem_defi_iff hA']
  refine ⟨g, hg, ?_⟩
  simp [g, hu kh hkh, hd0, hhu]
def LocOpt (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) (Y : ℕ) : Prop :=
  ∀ i j : Fin n, i < j → G.Adj i j → ∀ y : ℕ, 1 ≤ y → y ≤ Y →
    ¬ Improves (tmat G a) (tmat G (upd a i j (y : ℚ)))
lemma exists_good_y {B : Finset ℚ} {Y : ℕ} (hB : B.card < Y) (f : ℕ → ℚ)
    (hf : Function.Injective f) : ∃ y : ℕ, 1 ≤ y ∧ y ≤ Y ∧ f y ∉ B := by
  by_contra hc
  push Not at hc
  have := Finset.card_le_card_of_injOn f (s := Finset.Icc 1 Y) (t := B)
    (fun y hy => hc y (Finset.mem_Icc.1 hy).1 (Finset.mem_Icc.1 hy).2) hf.injOn
  simp at this; omega
lemma lo_improve {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → ℚ} {Y : ℕ} (hlo : LocOpt G a Y)
    {i j : Fin n} (hadj : G.Adj i j) (B : Finset ℚ) (hB : B.card < Y)
    (himp : ∀ d ∉ B, Improves (tmat G a) (pertM (tmat G a) i j d)) : False := by
  rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with h | h
  · obtain ⟨y, hy1, hyY, hyB⟩ := exists_good_y hB (fun y : ℕ => (y : ℚ) - a i j)
      (fun x y hxy => by simpa using hxy)
    apply hlo i j h hadj y hy1 hyY
    rw [tmat_upd G a h hadj]; exact himp _ hyB
  · obtain ⟨y, hy1, hyY, hyB⟩ := exists_good_y hB (fun y : ℕ => -((y : ℚ) - a j i))
      (fun x y hxy => by simpa using hxy)
    apply hlo j i h hadj.symm y hy1 hyY
    rw [tmat_upd G a h hadj.symm, pertM_swap]; exact himp _ hyB
lemma lo_prop {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → ℚ} {Y : ℕ} (hlo : LocOpt G a Y)
    (hY : n ≤ Y) {i j : Fin n} (hadj : G.Adj i j) (k k' : Fin n → ℚ)
    (hk : tmat G a *ᵥ k = 0) (hk' : tmat G a *ᵥ k' = 0) : k i * k' j = k j * k' i := by
  by_contra hkk
  have hn : 2 ≤ n := by
    have h1 := G.ne_of_adj hadj
    have h2 := i.isLt
    have h3 := j.isLt
    have h4 : i.val ≠ j.val := Fin.val_ne_of_ne h1
    omega
  exact lo_improve hlo hadj {0} (by simp; omega)
    (fun d hd => Or.inl (rank_pert_gt (tmat_skew G a) (by simpa using hd) hk hk' hkk))
lemma lo_h {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → ℚ} {Y : ℕ} (hlo : LocOpt G a Y)
    (hY : n ≤ Y) {i j : Fin n} (hadj : G.Adj i j)
    {kh h : Fin n → ℚ} (hkh : tmat G a *ᵥ kh = 0) (hkhi : kh i = 1)
    (hh : tmat G a *ᵥ h = kh j • Pi.single i 1 - Pi.single j 1) {u : Fin n}
    (hu : ∀ k, tmat G a *ᵥ k = 0 → k u = 0) : h u = 0 := by
  by_contra hhu
  have hprop : ∀ k, tmat G a *ᵥ k = 0 → k j = kh j * k i := by
    intro k hk; have := lo_prop hlo hY hadj k kh hk hkh; rw [hkhi] at this
    linear_combination -this
  obtain ⟨B, hB, himp⟩ := pl_improves (tmat_skew G a) (G.ne_of_adj hadj) hkh hkhi hprop hh hu hhu
  exact lo_improve hlo hadj B (by omega) himp
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl.Gl
open CatalyticMatching.Impl CatalyticMatching.General Matrix Module
variable {n : ℕ}
lemma tmat_isAlt (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) : IsAlt (tmat G a) :=
  ⟨fun i => (tmat_skew G a).diag i, tmat_skew G a⟩
lemma matching_of_pfS (hPf : PfFacts) (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) :
    ∀ (m : ℕ) (X : Finset (Fin n)), X.card = m → pfS (tmat G a) X ≠ 0 →
    ∃ M : Finset G.edgeSet, IsMatching M ∧ 2 * M.card = X.card ∧
      ∀ e ∈ M, ∀ v ∈ (e : Sym2 (Fin n)), v ∈ X := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro X hXm hpf
  rcases X.eq_empty_or_nonempty with hX | ⟨x, hx⟩
  · subst hX
    exact ⟨∅, fun v e he => by simp at he, by simp, by simp⟩
  obtain ⟨ε, -, hexp⟩ := hPf.expand X x hx
  rw [hexp (tmat G a) (tmat_isAlt G a)] at hpf
  obtain ⟨y, hy, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpf
  have hAxy : tmat G a x y ≠ 0 := fun h => hterm (by simp [h])
  have hpf' : pfS (tmat G a) ((X.erase x).erase y) ≠ 0 := fun h => hterm (by simp [h])
  have hadj : G.Adj x y := tmat_adj hAxy
  have hyX : y ∈ X := Finset.mem_of_mem_erase hy
  set X' := (X.erase x).erase y with hX'
  have hpos : 0 < (X.erase x).card := Finset.card_pos.2 ⟨y, hy⟩
  have hc1 := Finset.card_erase_of_mem hx
  have hc2 := Finset.card_erase_of_mem hy
  have hcard' : X'.card + 2 = X.card := by rw [hX']; omega
  obtain ⟨M', hM', hcardM', hvM'⟩ := ih X'.card (by omega) X' rfl hpf'
  have hxX' : x ∉ X' := by simp [hX']
  have hyX' : y ∉ X' := by simp [hX']
  have hmem0 : ∀ v, v ∈ ((⟨s(x, y), hadj⟩ : G.edgeSet) : Sym2 (Fin n)) → v = x ∨ v = y :=
    fun v hv => Sym2.mem_iff.1 hv
  have he0 : (⟨s(x, y), hadj⟩ : G.edgeSet) ∉ M' := by
    intro h; exact hxX' (hvM' _ h x (Sym2.mem_mk_left x y))
  refine ⟨insert ⟨s(x, y), hadj⟩ M', ?_, ?_, ?_⟩
  · intro v e he f hf hve hvf
    rw [Finset.mem_insert] at he hf
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · rfl
    · exfalso
      have := hvM' f hf v hvf
      rcases hmem0 v hve with rfl | rfl
      · exact hxX' this
      · exact hyX' this
    · exfalso
      have := hvM' e he v hve
      rcases hmem0 v hvf with rfl | rfl
      · exact hxX' this
      · exact hyX' this
    · exact hM' v e he f hf hve hvf
  · rw [Finset.card_insert_of_notMem he0]; omega
  · intro e he v hv
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · rcases hmem0 v hv with rfl | rfl
      · exact hx
      · exact hyX
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hvM' e he v hv))
theorem rank_le_two_nu (hPf : PfFacts) (G : SimpleGraph (Fin n)) (a : Fin n → Fin n → ℚ) :
    (tmat G a).rank ≤ 2 * matchingNumber G := by
  obtain ⟨X, hX, hdet⟩ := exists_nonsing_principal (tmat_skew G a)
  set S := (tmat G a).submatrix (fun k => X.orderEmbOfFin rfl k)
    (fun k => X.orderEmbOfFin rfl k) with hSdef
  have hSalt : IsAlt S := ⟨fun i => by simp only [S, submatrix_apply]; exact (tmat_skew G a).diag _,
    fun i j => by simp only [S, submatrix_apply]; exact tmat_skew G a _ _⟩
  have hpf : pfS (tmat G a) X ≠ 0 := by
    intro h; apply hdet; rw [hPf.det_eq_sq S hSalt]
    change pfS (tmat G a) X ^ 2 = 0
    rw [h]; ring
  obtain ⟨M, hM, hcard, -⟩ := matching_of_pfS hPf G a _ X rfl hpf
  have := card_le_matchingNumber M hM
  omega
end CatalyticMatching.Impl.Gl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General Matrix Gl
lemma Gl.structHyp_of_locOpt {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n → Fin n → ℚ} {Y : ℕ}
    (hY : n ≤ Y) (hlo : LocOpt G a Y) : StructHyp G (tmat G a) where
  skew := tmat_skew G a
  adj := fun p q h => tmat_adj h
  vec := by
    intro i j hadj hi
    obtain ⟨k, hk, hki⟩ := hi
    set kh := (k i)⁻¹ • k with hkhdef
    have hkh : tmat G a *ᵥ kh = 0 := by rw [hkhdef, Matrix.mulVec_smul, hk, smul_zero]
    have hkhi : kh i = 1 := by simp [kh, hki]
    have hprop : ∀ k', tmat G a *ᵥ k' = 0 → k' j = kh j * k' i := by
      intro k' hk'
      have := lo_prop hlo hY hadj k' kh hk' hkh
      rw [hkhi] at this
      linear_combination -this
    obtain ⟨h, hh⟩ := exists_mulVec_eq (tmat_skew G a) (kh j • Pi.single i 1 - Pi.single j 1)
      (fun k' hk' => by
        simp [sub_dotProduct, smul_dotProduct, hprop k' hk'])
    refine ⟨kh, h, hkh, hkhi, hh, fun u hu => ?_⟩
    exact lo_h hlo hY hadj hkh hkhi hh (fun k' hk' => by by_contra hc; exact hu ⟨k', hk', hc⟩)
theorem rankLeTwoNu (hPf : PfFacts) : RankLeTwoNu :=
  fun G a => rank_le_two_nu hPf G a
theorem geelenLocalOpt (hPf : PfFacts) : GeelenLocalOpt := by
  intro n G a Y hY hlo
  have hS := Gl.structHyp_of_locOpt hY hlo
  apply le_antisymm (rank_le_two_nu hPf G a)
  have h1 : matchingNumber G ≤ (tmat G a).rank / 2 := by
    apply matchingNumber_le
    intro M hM
    have := two_card_le_rank hS M hM
    omega
  omega
theorem rankJump : RankJump := rankJump_thm
theorem defiPersist : DefiPersist := defiPersist_thm
theorem improvesPotential : ImprovesPotential := improvesPotential_thm
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open Polynomial
lemma eval_split (P : Polynomial ℤ) (x : ℤ) :
    ∃ r : ℤ, P.eval x = P.trailingCoeff * x ^ P.natTrailingDegree + x ^ (P.natTrailingDegree + 1) * r := by
  set t := P.natTrailingDegree
  have hdvd : (X : Polynomial ℤ) ^ (t + 1) ∣ P - C P.trailingCoeff * X ^ t := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, coeff_C_mul_X_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | h
    · rw [if_neg (by omega)]
      rw [coeff_eq_zero_of_lt_natTrailingDegree h]; simp
    · subst h; simp [trailingCoeff, t]
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨Q.eval x, ?_⟩
  have := congrArg (Polynomial.eval x) hQ
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at this
  linarith
theorem tdegViaEval : TdegViaEval := by
  intro P s hs hc
  set x : ℤ := 2 ^ s with hx
  have hbound : |P.eval x| < 2 ^ (s * (P.natDegree + 1)) := by
    rw [eval_eq_sum_range]
    have hx1 : (1 : ℤ) ≤ x := one_le_pow₀ (by norm_num)
    have hci : ∀ i, |P.coeff i| ≤ x - 1 := by
      intro i
      have h1 := hc i
      have h2 : (2 : ℤ) ^ (s - 1) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1)
      rw [hx]; linarith
    calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (x - 1) * x ^ i := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_trans zero_le_one hx1) _)]
          exact mul_le_mul_of_nonneg_right (hci i) (pow_nonneg (le_trans zero_le_one hx1) _)
      _ = x ^ (P.natDegree + 1) - 1 := by rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
      _ < x ^ (P.natDegree + 1) := by linarith
      _ = 2 ^ (s * (P.natDegree + 1)) := by rw [hx, ← pow_mul]
  have hmain : P ≠ 0 → P.eval x ≠ 0 ∧ padicValInt 2 (P.eval x) / s = P.natTrailingDegree := by
    intro hP
    obtain ⟨r, hr⟩ := eval_split P x
    set t := P.natTrailingDegree
    set c := P.trailingCoeff
    have hc0 : c ≠ 0 := mt trailingCoeff_eq_zero.mp hP
    set v := padicValInt 2 c
    have hvd : (2 : ℤ) ^ v ∣ c := by exact_mod_cast padicValInt_dvd c
    have hvnd : ¬ (2 : ℤ) ^ (v + 1) ∣ c := by
      intro h
      have := (padicValInt_dvd_iff (p := 2) (v + 1) c).mp (by exact_mod_cast h)
      omega
    have hvs : v + 1 < s := by
      have h1 : (2 : ℤ) ^ v ≤ |c| := by
        have := Int.le_of_dvd (abs_pos.mpr hc0) ((dvd_abs _ _).mpr hvd); exact this
      have h2 := hc t
      have h3 : (2 : ℤ) ^ v < 2 ^ (s - 1) := lt_of_le_of_lt h1 (by simpa [c, trailingCoeff] using h2)
      have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp h3
      omega
    have hE : P.eval x = 2 ^ (s * t) * c + 2 ^ (s * t + s) * r := by
      rw [hr, hx, ← pow_mul, ← pow_mul]; ring
    have hd1 : (2 : ℤ) ^ (s * t + v) ∣ P.eval x := by
      rw [hE]
      refine dvd_add ?_ ?_
      · rw [pow_add]; exact mul_dvd_mul_left _ hvd
      · exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) r
    have hd2 : ¬ (2 : ℤ) ^ (s * t + v + 1) ∣ P.eval x := by
      intro h
      rw [hE] at h
      have h' : (2 : ℤ) ^ (s * t + v + 1) ∣ 2 ^ (s * t) * c := by
        have h3 : (2 : ℤ) ^ (s * t + v + 1) ∣ 2 ^ (s * t + s) * r :=
          Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) r
        have := dvd_sub h h3
        simpa using this
      rw [show s * t + v + 1 = s * t + (v + 1) by ring, pow_add] at h'
      exact hvnd ((mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).mp h')
    have hne : P.eval x ≠ 0 := by intro h0; rw [h0] at hd2; exact hd2 (dvd_zero _)
    refine ⟨hne, ?_⟩
    have hval : padicValInt 2 (P.eval x) = s * t + v := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        exact hd2 (by exact_mod_cast (padicValInt_dvd_iff (p := 2) (s * t + v + 1) _).mpr (Or.inr hlt))
      · rcases (padicValInt_dvd_iff (p := 2) (s * t + v) _).mp (by exact_mod_cast hd1) with h | h
        · exact absurd h hne
        · exact h
    rw [hval]
    rw [show s * t + v = v + s * t by ring, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega)]
    simp
  refine ⟨⟨fun h => ?_, fun h => by subst h; simp⟩, fun hP => (hmain hP).2, hbound⟩
  by_contra hP; exact (hmain hP).1 h
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
section
variable {n : ℕ} {G : SimpleGraph (Fin n)}
def cover (M : Finset G.edgeSet) : Finset (Fin n) := M.biUnion (fun e => (e : Sym2 (Fin n)).toFinset)
lemma mem_cover {M : Finset G.edgeSet} {v : Fin n} :
    v ∈ cover M ↔ ∃ e ∈ M, v ∈ (e : Sym2 (Fin n)) := by
  simp [cover, Sym2.mem_toFinset]
lemma card_cover {M : Finset G.edgeSet} (hM : IsMatching M) : (cover M).card = 2 * M.card := by
  classical
  unfold cover
  rw [Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m := 2)]; · ring
    intro e _
    exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.2)
  · intro e he f hf hef
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [Sym2.mem_toFinset] at hv hv'
    exact hef (hM v e he f hf hv hv')
lemma two_card_le {M : Finset G.edgeSet} (hM : IsMatching M) : 2 * M.card ≤ n := by
  rw [← card_cover hM]
  exact (Finset.card_le_univ _).trans (by simp)
lemma card_le_matchingNumber {M : Finset G.edgeSet} (hM : IsMatching M) : M.card ≤ matchingNumber G := by
  classical
  unfold matchingNumber
  convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)
lemma exists_max_matching (G : SimpleGraph (Fin n)) :
    ∃ M : Finset G.edgeSet, IsMatching M ∧ M.card = matchingNumber G := by
  classical
  have hne : (Finset.univ.filter (fun M : Finset G.edgeSet => IsMatching M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ e he => by simp at he⟩⟩
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨M, (Finset.mem_filter.mp hM).2, ?_⟩
  unfold matchingNumber; convert h.symm
end
theorem twoNuLe : TwoNuLe := by
  intro n G
  obtain ⟨M, hM, h⟩ := exists_max_matching G
  rw [← h]; exact two_card_le hM
lemma sym2_eq_ordered {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d) (h : s(a, b) = s(c, d)) :
    a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp h with h | h
  · exact h
  · exfalso; rcases h with ⟨rfl, rfl⟩; exact absurd (hab.trans hcd) (lt_irrefl _)
lemma edge_ordered {n : ℕ} {G : SimpleGraph (Fin n)} (e : G.edgeSet) :
    ∃ p q : Fin n, p < q ∧ (e : Sym2 (Fin n)) = s(p, q) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (e : Sym2 (Fin n))
  have hadj : G.Adj a b := by
    have := e.2; rw [← hab] at this; exact (SimpleGraph.mem_edgeSet G).mp this
  have hne : a ≠ b := hadj.ne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, hab.symm⟩
  · exact ⟨b, a, h, by rw [← hab]; exact Sym2.eq_swap⟩
lemma matching_of_PM {m : ℕ} {H : SimpleGraph (Fin m)} {S : Fin m → Fin m → Prop}
    (hS : IsPMPairs H S) :
    ∃ M : Finset H.edgeSet, IsMatching M ∧ cover M = Finset.univ ∧
      ∀ e ∈ M, ∃ p q, S p q ∧ (e : Sym2 (Fin m)) = s(p, q) := by
  classical
  refine ⟨Finset.univ.filter (fun e : H.edgeSet => ∃ p q, S p q ∧ (e : Sym2 (Fin m)) = s(p, q)),
    ?_, ?_, ?_⟩
  · intro v e he f hf hve hvf
    obtain ⟨p, q, hpq, hep⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨p', q', hpq', hfp⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨x, _, hx⟩ := hS.2 v
    rw [hep, Sym2.mem_iff] at hve
    rw [hfp, Sym2.mem_iff] at hvf
    have h1 := hx (p, q) ⟨hpq, hve⟩
    have h2 := hx (p', q') ⟨hpq', hvf⟩
    apply Subtype.ext
    rw [hep, hfp]
    have : (p, q) = (p', q') := h1.trans h2.symm
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  · ext v
    simp only [Finset.mem_univ, iff_true, mem_cover]
    obtain ⟨⟨p, q⟩, ⟨hpq, hv⟩, _⟩ := hS.2 v
    have hadj := (hS.1 p q hpq).2
    refine ⟨⟨s(p, q), (SimpleGraph.mem_edgeSet H).mpr hadj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, q, hpq, rfl⟩, ?_⟩
    simp only [Sym2.mem_iff]; exact hv
  · intro e he; exact (Finset.mem_filter.mp he).2
theorem twoNuEqIffPM : TwoNuEqIffPM := by
  intro m H
  constructor
  · intro h
    obtain ⟨M, hM, hc⟩ := exists_max_matching H
    have hcov : cover M = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_cover hM, hc, h]; simp
    refine ⟨fun p q => p < q ∧ ∃ e ∈ M, (e : Sym2 (Fin m)) = s(p, q), ?_, ?_⟩
    · rintro p q ⟨hpq, e, _, he⟩
      refine ⟨hpq, ?_⟩
      have := e.2; rw [he] at this; exact (SimpleGraph.mem_edgeSet H).mp this
    · intro v
      have hv : v ∈ cover M := by rw [hcov]; exact Finset.mem_univ _
      obtain ⟨e, he, hve⟩ := mem_cover.mp hv
      obtain ⟨p, q, hpq, hepq⟩ := edge_ordered e
      refine ⟨(p, q), ⟨⟨hpq, e, he, hepq⟩, ?_⟩, ?_⟩
      · rw [hepq, Sym2.mem_iff] at hve; exact hve
      · rintro ⟨p', q'⟩ ⟨⟨hpq', e', he', he'pq⟩, hv'⟩
        have hve' : v ∈ (e' : Sym2 (Fin m)) := by rw [he'pq, Sym2.mem_iff]; exact hv'
        have := hM v e' he' e he hve' hve
        subst this
        have h2 := sym2_eq_ordered hpq' hpq (he'pq.symm.trans hepq)
        exact Prod.ext h2.1 h2.2
  · rintro ⟨S, hS⟩
    obtain ⟨M, hM, hcov, _⟩ := matching_of_PM hS
    have h1 : m ≤ 2 * M.card := by
      rw [← card_cover hM, hcov]; simp
    have h2 := card_le_matchingNumber hM
    have h3 := twoNuLe H
    omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
section Invol
variable {m : ℕ} {H : SimpleGraph (Fin m)}
lemma pm_of_invol (σ : Fin m → Fin m) (hinv : ∀ v, σ (σ v) = v) (hfix : ∀ v, σ v ≠ v)
    (hadj : ∀ v, H.Adj v (σ v)) : IsPMPairs H (fun p q => p < q ∧ σ p = q) := by
  refine ⟨?_, fun v => ?_⟩
  · rintro p q ⟨hpq, rfl⟩; exact ⟨hpq, hadj p⟩
  · rcases lt_or_gt_of_ne (hfix v) with h | h
    · refine ⟨(σ v, v), ⟨⟨h, hinv v⟩, Or.inr rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨⟨hab, hσ⟩, hv⟩
      simp only at hab hσ hv
      rcases hv with rfl | rfl
      · exfalso; rw [hσ] at h; exact absurd (h.trans hab) (lt_irrefl _)
      · have : a = σ v := by rw [← hσ, hinv]
        rw [this]
    · refine ⟨(v, σ v), ⟨⟨h, rfl⟩, Or.inl rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨⟨hab, hσ⟩, hv⟩
      simp only at hab hσ hv
      rcases hv with rfl | rfl
      · rw [hσ]
      · exfalso
        have : a = σ v := by rw [← hσ, hinv]
        rw [this] at hab; exact absurd (h.trans hab) (lt_irrefl _)
lemma invol_of_pm {S : Fin m → Fin m → Prop} (hS : IsPMPairs H S) :
    ∃ σ : Fin m → Fin m, (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v) ∧ (∀ v, H.Adj v (σ v)) ∧
      ∀ p q, S p q ↔ (p < q ∧ σ p = q) := by
  have h' : ∀ v, ∃ pq : Fin m × Fin m, (S pq.1 pq.2 ∧ (v = pq.1 ∨ v = pq.2)) ∧
      ∀ y : Fin m × Fin m, (S y.1 y.2 ∧ (v = y.1 ∨ v = y.2)) → y = pq := fun v => hS.2 v
  choose P hP hPu using h'
  let σ : Fin m → Fin m := fun v => if v = (P v).1 then (P v).2 else (P v).1
  have hσ : ∀ a b, S a b → σ a = b ∧ σ b = a := by
    intro a b hab
    have hlt := (hS.1 a b hab).1
    have h1 : P a = (a, b) := (hPu a (a, b) ⟨hab, Or.inl rfl⟩).symm
    have h2 : P b = (a, b) := (hPu b (a, b) ⟨hab, Or.inr rfl⟩).symm
    constructor
    · simp only [σ, h1, if_true]
    · simp only [σ, h2]; rw [if_neg (ne_of_gt hlt)]
  have hcov : ∀ v, ∃ a b, S a b ∧ (v = a ∨ v = b) := fun v => ⟨_, _, (hP v).1, (hP v).2⟩
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨a, b, hab, hv | hv⟩ := hcov v <;> rw [hv]
    · rw [(hσ a b hab).1, (hσ a b hab).2]
    · rw [(hσ a b hab).2, (hσ a b hab).1]
  · intro v
    obtain ⟨a, b, hab, hv | hv⟩ := hcov v <;> rw [hv]
    · rw [(hσ a b hab).1]; exact ne_of_gt (hS.1 a b hab).1
    · rw [(hσ a b hab).2]; exact ne_of_lt (hS.1 a b hab).1
  · intro v
    obtain ⟨a, b, hab, hv | hv⟩ := hcov v <;> rw [hv]
    · rw [(hσ a b hab).1]; exact (hS.1 a b hab).2
    · rw [(hσ a b hab).2]; exact (hS.1 a b hab).2.symm
  · intro p q
    constructor
    · intro h; exact ⟨(hS.1 p q h).1, (hσ p q h).1⟩
    · rintro ⟨hpq, hσpq⟩
      obtain ⟨a, b, hab, hv | hv⟩ := hcov p <;> subst hv
      · rw [(hσ p b hab).1] at hσpq; rw [← hσpq]; exact hab
      · rw [(hσ a p hab).2] at hσpq; rw [← hσpq] at hpq
        exact absurd ((hS.1 a p hab).1.trans hpq) (lt_irrefl _)
end Invol
section Mate
variable {n : ℕ} {G : SimpleGraph (Fin n)}
noncomputable def mate (M : Finset G.edgeSet) (a : Fin n) : Fin n := by
  classical
  exact if h : ∃ e ∈ M, a ∈ (e : Sym2 (Fin n)) then Sym2.Mem.other (Classical.choose_spec h).2 else a
lemma mate_spec (M : Finset G.edgeSet) {a : Fin n} (ha : a ∈ cover M) :
    ∃ e ∈ M, (e : Sym2 (Fin n)) = s(a, mate M a) := by
  have h : ∃ e ∈ M, a ∈ (e : Sym2 (Fin n)) := mem_cover.mp ha
  unfold mate
  rw [dif_pos h]
  exact ⟨_, (Classical.choose_spec h).1, (Sym2.other_spec _).symm⟩
lemma adj_of_edge {e : G.edgeSet} {a b : Fin n} (h : (e : Sym2 (Fin n)) = s(a, b)) : G.Adj a b := by
  have := e.2; rw [h] at this; exact this
lemma mate_adj (M : Finset G.edgeSet) {a : Fin n} (ha : a ∈ cover M) : G.Adj a (mate M a) := by
  obtain ⟨e, -, he⟩ := mate_spec M ha; exact adj_of_edge he
lemma mate_mem (M : Finset G.edgeSet) {a : Fin n} (ha : a ∈ cover M) : mate M a ∈ cover M := by
  obtain ⟨e, he, he'⟩ := mate_spec M ha
  exact mem_cover.mpr ⟨e, he, by rw [he']; exact Sym2.mem_mk_right _ _⟩
lemma mate_mate {M : Finset G.edgeSet} (hM : IsMatching M) {a : Fin n} (ha : a ∈ cover M) :
    mate M (mate M a) = a := by
  obtain ⟨e, he, he'⟩ := mate_spec M ha
  obtain ⟨f, hf, hf'⟩ := mate_spec M (mate_mem M ha)
  have hef : e = f := hM (mate M a) e he f hf (by rw [he']; exact Sym2.mem_mk_right _ _)
    (by rw [hf']; exact Sym2.mem_mk_left _ _)
  rw [hef, hf'] at he'
  rcases Sym2.eq_iff.mp he' with h | h
  · exact absurd h.1.symm (mate_adj M ha).ne
  · exact h.2
end Mate
section Tau
variable {n d : ℕ} {G : SimpleGraph (Fin n)}
noncomputable def tau (M : Finset G.edgeSet) (g : {x // x ∈ (cover M)ᶜ} ≃ Fin d) :
    Fin n ⊕ Fin d → Fin n ⊕ Fin d
  | .inl a => if h : a ∈ cover M then .inl (mate M a) else .inr (g ⟨a, Finset.mem_compl.mpr h⟩)
  | .inr b => .inl (g.symm b).1
lemma tau_invol {M : Finset G.edgeSet} (hM : IsMatching M) (g : {x // x ∈ (cover M)ᶜ} ≃ Fin d)
    (x : Fin n ⊕ Fin d) : tau M g (tau M g x) = x := by
  rcases x with a | b
  · by_cases h : a ∈ cover M
    · simp only [tau, dif_pos h, dif_pos (mate_mem M h), mate_mate hM h]
    · simp only [tau, dif_neg h, Equiv.symm_apply_apply]
  · have hb : (g.symm b).1 ∉ cover M := Finset.mem_compl.mp (g.symm b).2
    simp only [tau, dif_neg hb]
    simp
lemma tau_ne {M : Finset G.edgeSet} (g : {x // x ∈ (cover M)ᶜ} ≃ Fin d)
    (x : Fin n ⊕ Fin d) : tau M g x ≠ x := by
  rcases x with a | b
  · by_cases h : a ∈ cover M
    · simp only [tau, dif_pos h, ne_eq, Sum.inl.injEq]; exact (mate_adj M h).ne.symm
    · simp only [tau, dif_neg h]; exact Sum.inr_ne_inl
  · simp [tau]
lemma tau_adj (M : Finset G.edgeSet) (g : {x // x ∈ (cover M)ᶜ} ≃ Fin d)
    (x : Fin n ⊕ Fin d) : dummyAdj G d (finSumFinEquiv x) (finSumFinEquiv (tau M g x)) := by
  rcases x with a | b
  · by_cases h : a ∈ cover M
    · simp only [tau, dif_pos h, finSumFinEquiv_apply_left]
      exact Or.inl ⟨a.isLt, (mate M a).isLt, mate_adj M h⟩
    · simp only [tau, dif_neg h, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      exact Or.inr (Or.inl ⟨by simp, by simp⟩)
  · simp only [tau, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    exact Or.inr (Or.inr ⟨by simp, by simp⟩)
end Tau
theorem dummyHasPM : DummyHasPM := by
  intro n G
  classical
  obtain ⟨M, hM, hcard⟩ := exists_max_matching G
  set d := n - 2 * matchingNumber G with hd
  have hc : ((cover M)ᶜ).card = d := by
    rw [Finset.card_compl, Fintype.card_fin, card_cover hM, hcard]
  let g : {x // x ∈ (cover M)ᶜ} ≃ Fin d := ((cover M)ᶜ).equivFin.trans (finCongr hc)
  let σ : Fin (n + d) → Fin (n + d) := fun v => finSumFinEquiv (tau M g (finSumFinEquiv.symm v))
  refine ⟨_, pm_of_invol σ ?_ ?_ ?_⟩
  · intro v; simp [σ, tau_invol hM]
  · intro v h
    apply tau_ne g (finSumFinEquiv.symm v)
    apply finSumFinEquiv.injective
    simpa [σ] using h
  · intro v
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective v
    show dummyAdj G d _ _
    simpa [σ] using tau_adj M g x
lemma restrict_core {n d : ℕ} (G : SimpleGraph (Fin n)) (hd : d = n - 2 * matchingNumber G)
    (S : Fin (n + d) → Fin (n + d) → Prop) (hS : IsPMPairs (dummyG G d) S) :
    ∃ M : Finset G.edgeSet, IsMatching M ∧ M.card = matchingNumber G ∧
      ∀ i j : Fin n, i < j → ((∃ e ∈ M, (e : Sym2 (Fin n)) = s(i, j)) ↔
        S (Fin.castAdd d i) (Fin.castAdd d j)) := by
  classical
  obtain ⟨σ, hinv, hfix, hadj, hSσ⟩ := invol_of_pm hS
  let M : Finset G.edgeSet := Finset.univ.filter (fun e => ∃ i j : Fin n,
    (e : Sym2 (Fin n)) = s(i, j) ∧ σ (Fin.castAdd d i) = Fin.castAdd d j)
  have hmemM : ∀ e, e ∈ M ↔ ∃ i j : Fin n,
      (e : Sym2 (Fin n)) = s(i, j) ∧ σ (Fin.castAdd d i) = Fin.castAdd d j := by
    intro e; simp [M]
  have hend : ∀ e ∈ M, ∀ v ∈ (e : Sym2 (Fin n)), ∃ w : Fin n,
      (e : Sym2 (Fin n)) = s(v, w) ∧ σ (Fin.castAdd d v) = Fin.castAdd d w := by
    intro e he v hv
    obtain ⟨i, j, hij, hσ⟩ := (hmemM e).mp he
    rw [hij] at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨j, hij, hσ⟩
    · exact ⟨i, by rw [hij, Sym2.eq_swap], by rw [← hσ, hinv]⟩
  have hMm : IsMatching M := by
    intro v e he f hf hve hvf
    obtain ⟨w, hw, hσw⟩ := hend e he v hve
    obtain ⟨w', hw', hσw'⟩ := hend f hf v hvf
    have : w = w' := Fin.castAdd_injective _ _ (hσw.symm.trans hσw')
    apply Subtype.ext; rw [hw, hw', this]
  have hlt_iff : ∀ i j : Fin n, Fin.castAdd d i < Fin.castAdd d j ↔ i < j := by
    intro i j; exact Iff.rfl
  have hchar : ∀ i j : Fin n, i < j → ((∃ e ∈ M, (e : Sym2 (Fin n)) = s(i, j)) ↔
      S (Fin.castAdd d i) (Fin.castAdd d j)) := by
    intro i j hij
    rw [hSσ, hlt_iff]
    constructor
    · rintro ⟨e, he, hei⟩
      obtain ⟨w, hw, hσw⟩ := hend e he i (by rw [hei]; exact Sym2.mem_mk_left _ _)
      rw [hei] at hw
      rcases Sym2.eq_iff.mp hw with h | h
      · rw [← h.2] at hσw; exact ⟨hij, hσw⟩
      · exact absurd h.2 hij.ne'
    · rintro ⟨-, hσ⟩
      have had := hadj (Fin.castAdd d i)
      rw [hσ] at had
      have hG : G.Adj i j := by
        rcases had with ⟨_, _, h⟩ | h | h
        · exact h
        · simp at h; omega
        · simp at h; omega
      exact ⟨⟨s(i, j), hG⟩, (hmemM _).mpr ⟨i, j, rfl, hσ⟩, rfl⟩
  refine ⟨M, hMm, le_antisymm (card_le_matchingNumber hMm) ?_, hchar⟩
  have hunc : ∀ v : Fin n, v ∉ cover M → n ≤ (σ (Fin.castAdd d v)).val := by
    intro v hv
    by_contra hlt
    push Not at hlt
    let w : Fin n := ⟨(σ (Fin.castAdd d v)).val, hlt⟩
    have hw : σ (Fin.castAdd d v) = Fin.castAdd d w := Fin.ext rfl
    have had := hadj (Fin.castAdd d v)
    rw [hw] at had
    have hG : G.Adj v w := by
      rcases had with ⟨_, _, h⟩ | h | h
      · exact h
      · simp at h; omega
      · simp at h; omega
    apply hv
    exact mem_cover.mpr ⟨⟨s(v, w), hG⟩, (hmemM _).mpr ⟨v, w, rfl, hw⟩, Sym2.mem_mk_left _ _⟩
  have hle : ((cover M)ᶜ).card ≤ (Finset.range d).card := by
    apply Finset.card_le_card_of_injOn (fun v => (σ (Fin.castAdd d v)).val - n)
    · intro v hv
      have h1 := hunc v (Finset.mem_compl.mp hv)
      have h2 := (σ (Fin.castAdd d v)).isLt
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    · intro v hv w hw hvw
      have h1 := hunc v (Finset.mem_compl.mp hv)
      have h2 := hunc w (Finset.mem_compl.mp hw)
      simp only at hvw
      have : σ (Fin.castAdd d v) = σ (Fin.castAdd d w) := Fin.ext (by omega)
      have := congrArg σ this
      rw [hinv, hinv] at this
      exact Fin.castAdd_injective _ _ this
  rw [Finset.card_compl, Fintype.card_fin, card_cover hMm, Finset.card_range] at hle
  have h2 := two_card_le hMm
  obtain ⟨M0, hM0, hc0⟩ := exists_max_matching G
  have h3 := two_card_le hM0
  rw [hc0] at h3
  omega
theorem dummyRestrict : DummyRestrict := by
  intro n G S hS
  exact restrict_core G rfl S hS
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
lemma IsPMPairs.mono {m : ℕ} {H H' : SimpleGraph (Fin m)} {S : Fin m → Fin m → Prop}
    (hS : IsPMPairs H S) (hle : H ≤ H') : IsPMPairs H' S :=
  ⟨fun p q h => ⟨(hS.1 p q h).1, hle (hS.1 p q h).2⟩, hS.2⟩
section
variable {m : ℕ}
lemma srStep_pos {H : SimpleGraph (Fin m)} {pq : Fin m × Fin m}
    (h : pq.1 < pq.2 ∧ H.Adj pq.1 pq.2 ∧ (∃ S, IsPMPairs (H.deleteEdges {s(pq.1, pq.2)}) S)) :
    srStep H pq = H.deleteEdges {s(pq.1, pq.2)} := by
  unfold srStep; rw [if_pos h]
lemma srStep_neg {H : SimpleGraph (Fin m)} {pq : Fin m × Fin m}
    (h : ¬ (pq.1 < pq.2 ∧ H.Adj pq.1 pq.2 ∧ (∃ S, IsPMPairs (H.deleteEdges {s(pq.1, pq.2)}) S))) :
    srStep H pq = H := by
  unfold srStep; rw [if_neg h]
lemma srStep_le (H : SimpleGraph (Fin m)) (pq : Fin m × Fin m) : srStep H pq ≤ H := by
  by_cases h : pq.1 < pq.2 ∧ H.Adj pq.1 pq.2 ∧ (∃ S, IsPMPairs (H.deleteEdges {s(pq.1, pq.2)}) S)
  · rw [srStep_pos h]; exact SimpleGraph.deleteEdges_le _
  · rw [srStep_neg h]
lemma srStep_PM (H : SimpleGraph (Fin m)) (pq : Fin m × Fin m) (hH : ∃ S, IsPMPairs H S) :
    ∃ S, IsPMPairs (srStep H pq) S := by
  by_cases h : pq.1 < pq.2 ∧ H.Adj pq.1 pq.2 ∧ (∃ S, IsPMPairs (H.deleteEdges {s(pq.1, pq.2)}) S)
  · rw [srStep_pos h]; exact h.2.2
  · rw [srStep_neg h]; exact hH
lemma deleteEdges_mono' {H H' : SimpleGraph (Fin m)} (hle : H ≤ H') (s : Set (Sym2 (Fin m))) :
    H.deleteEdges s ≤ H'.deleteEdges s := by
  intro v w h
  rw [SimpleGraph.deleteEdges_adj] at h ⊢
  exact ⟨hle h.1, h.2⟩
lemma sr_inv (l : List (Fin m × Fin m)) : ∀ (H : SimpleGraph (Fin m)), (∃ S, IsPMPairs H S) →
    l.foldl srStep H ≤ H ∧ (∃ S, IsPMPairs (l.foldl srStep H) S) ∧
    ∀ pq ∈ l, pq.1 < pq.2 → (l.foldl srStep H).Adj pq.1 pq.2 →
      ¬ ∃ S, IsPMPairs ((l.foldl srStep H).deleteEdges {s(pq.1, pq.2)}) S := by
  induction l with
  | nil => intro H hH; exact ⟨le_refl _, hH, fun pq h => by simp at h⟩
  | cons pq l ih =>
    intro H hH
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (srStep H pq) (srStep_PM H pq hH)
    refine ⟨h1.trans (srStep_le H pq), h2, ?_⟩
    intro pq' hpq' hlt hadj
    rcases List.mem_cons.mp hpq' with rfl | hmem
    · 
      have hadj1 : (srStep H pq').Adj pq'.1 pq'.2 := h1 hadj
      by_cases hc : pq'.1 < pq'.2 ∧ H.Adj pq'.1 pq'.2 ∧
          (∃ S, IsPMPairs (H.deleteEdges {s(pq'.1, pq'.2)}) S)
      · rw [srStep_pos hc, SimpleGraph.deleteEdges_adj] at hadj1
        exact absurd (Set.mem_singleton _) hadj1.2
      · have h1' := h1.trans (srStep_le H pq')
        rw [srStep_neg hc] at hadj1
        rintro ⟨S, hS⟩
        exact hc ⟨hlt, hadj1, S, hS.mono (deleteEdges_mono' h1' _)⟩
    · exact h3 pq' hmem hlt hadj
lemma sym2_eq_ordered' {a b c d : Fin m} (hab : a < b) (hcd : c < d) (h : s(a, b) = s(c, d)) :
    a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp h with h | h
  · exact h
  · exfalso; rcases h with ⟨rfl, rfl⟩; exact absurd (hab.trans hcd) (lt_irrefl _)
lemma mem_vertexPairs (p q : Fin m) : (p, q) ∈ vertexPairs m := by
  unfold vertexPairs
  simp [List.mem_flatMap, List.mem_map, List.mem_finRange]
end
theorem selfRedCorrect : SelfRedCorrect := @fun m G hG => by
  obtain ⟨hle, ⟨S, hS⟩, hmin⟩ := sr_inv (vertexPairs m) G hG
  set H := srRun G with hH
  have hHdef : H = (vertexPairs m).foldl srStep G := rfl
  rw [← hHdef] at hle hS hmin
  have hiff : ∀ p q, (p < q ∧ H.Adj p q) ↔ S p q := by
    intro p q
    constructor
    · rintro ⟨hpq, hadj⟩
      by_contra hn
      apply hmin (p, q) (mem_vertexPairs p q) hpq hadj
      refine ⟨S, ?_, hS.2⟩
      intro p' q' hs
      refine ⟨(hS.1 p' q' hs).1, ?_⟩
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨(hS.1 p' q' hs).2, ?_⟩
      intro hmem
      rw [Set.mem_singleton_iff] at hmem
      have := sym2_eq_ordered' (hS.1 p' q' hs).1 hpq hmem
      exact hn (by rw [← this.1, ← this.2]; exact hs)
    · intro hs; exact hS.1 p q hs
  refine ⟨fun p q h => ⟨h.1, hle h.2⟩, fun v => ?_⟩
  obtain ⟨x, hx, hu⟩ := hS.2 v
  refine ⟨x, ⟨(hiff _ _).mpr hx.1, hx.2⟩, fun y hy => hu y ⟨(hiff _ _).mp hy.1, hy.2⟩⟩
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
example : TdegViaEval := tdegViaEval
example : RankViaCharpolyRev := rankViaCharpolyRev
example : CharpolyRevBound := charpolyRevBound
example : DetPolyBound := detPolyBound
example : TwoNuLe := twoNuLe
example : DummyHasPM := dummyHasPM
example : DummyRestrict := dummyRestrict
example : SelfRedCorrect := selfRedCorrect
example : TwoNuEqIffPM := twoNuEqIffPM
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {R : Type*} [CommRing R]
set_option linter.unusedVariables false
theorem pfaff_zero (A : Matrix (Fin 0) (Fin 0) R) : pfaff 0 A = 1 := rfl
theorem pfaff_one (A : Matrix (Fin 1) (Fin 1) R) : pfaff 1 A = 0 := rfl
theorem pfaff_succ_succ (n : ℕ) (A : Matrix (Fin (n+2)) (Fin (n+2)) R) :
    pfaff (n+2) A = ∑ j : Fin (n+1), (-1 : R) ^ (j : ℕ) * A 0 j.succ *
      pfaff n (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)) := rfl
theorem isAlt_submatrix {n m : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : IsAlt A) (g : Fin m → Fin n) :
    IsAlt (A.submatrix g g) :=
  ⟨fun i => h.1 _, fun i j => h.2 _ _⟩
theorem pfaff_map' {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), pfaff n (A.map f) = f (pfaff n A)
  | 0, A => by simp [pfaff_zero]
  | 1, A => by simp [pfaff_one]
  | n+2, A => by
    rw [pfaff_succ_succ, pfaff_succ_succ, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := pfaff_map' f n (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ))
    rw [show (A.map f).submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)
      = (A.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ)).map f from rfl,
      this]
    simp [map_mul, map_pow, map_neg]
theorem pfaff_odd : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), n % 2 = 1 → pfaff n A = 0
  | 0, _, h => by simp at h
  | 1, _, _ => rfl
  | n+2, A, h => by
    rw [pfaff_succ_succ]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [pfaff_odd n _ (by omega), mul_zero]
theorem pfaff_double (k : ℕ) (B : Matrix (Fin (k+2+2)) (Fin (k+2+2)) R) :
    pfaff (k+2+2) B = B 0 1 * pfaff (k+2) (B.submatrix (fun t => t.succ.succ) (fun t => t.succ.succ)) +
      ∑ p : Fin (k+2), ∑ m : Fin (k+1), (-1:R) ^ ((p:ℕ)+1+(m:ℕ)) * B 0 p.succ.succ *
        B 1 (p.succAbove m).succ.succ *
        pfaff k (B.submatrix (fun t => (p.succAbove (m.succAbove t)).succ.succ)
          (fun t => (p.succAbove (m.succAbove t)).succ.succ)) := by
  rw [pfaff_succ_succ, Fin.sum_univ_succ]
  congr 1
  · simp
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [pfaff_succ_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ]
    rw [Matrix.submatrix_submatrix]
    simp only [Function.comp_def, Fin.succ_succAbove_succ, Fin.succ_zero_eq_one, pow_add]
    ring
def idx {k : ℕ} (p q : Fin (k+2)) : Fin (k+1) :=
  if h : q.val < p.val then ⟨q.val, by omega⟩ else ⟨q.val - 1, by omega⟩
theorem idx_succAbove {k : ℕ} (p : Fin (k+2)) (m : Fin (k+1)) : idx p (p.succAbove m) = m := by
  unfold idx
  by_cases h : m.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [dif_pos (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]
    have : ¬ (m.succ.val < p.val) := by
      simp only [Fin.lt_def, Fin.val_castSucc, not_lt] at h; simp; omega
    rw [dif_neg this]; ext; simp
theorem succAbove_idx {k : ℕ} (p q : Fin (k+2)) (h : q ≠ p) : p.succAbove (idx p q) = q := by
  obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq h
  rw [idx_succAbove]
theorem idx_sign {k : ℕ} (p q : Fin (k+2)) (h : p ≠ q) :
    (-1 : R) ^ ((q:ℕ) + 1 + (idx q p : ℕ)) = -(-1 : R) ^ ((p:ℕ) + 1 + (idx p q : ℕ)) := by
  unfold idx
  have hpq : p.val ≠ q.val := fun e => h (Fin.ext e)
  by_cases h1 : q.val < p.val
  · rw [dif_pos h1, dif_neg (by omega)]
    simp only
    obtain ⟨p', hp'⟩ : ∃ p', p.val = p' + 1 := ⟨p.val - 1, by omega⟩
    rw [hp', show p' + 1 - 1 = p' by omega, show p' + 1 + 1 + q.val = (q.val + 1 + p') + 1 by ring,
      pow_succ]; ring
  · rw [dif_neg h1, dif_pos (by omega)]
    simp only
    obtain ⟨q', hq'⟩ : ∃ q', q.val = q' + 1 := ⟨q.val - 1, by omega⟩
    rw [hq', show q' + 1 - 1 = q' by omega, show q' + 1 + 1 + p.val = (p.val + 1 + q') + 1 by ring,
      pow_succ]; ring
theorem idx_symm {k : ℕ} (p q : Fin (k+2)) (h : p ≠ q) (t : Fin k) :
    p.succAbove ((idx p q).succAbove t) = q.succAbove ((idx q p).succAbove t) := by
  have key : ∀ (a b : Fin (k+2)), a ≠ b → ∀ x, x ∈ Set.range (fun t => a.succAbove ((idx a b).succAbove t))
      ↔ x ≠ a ∧ x ≠ b := by
    intro a b hab x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Fin.succAbove_ne _ _, fun e => ?_⟩
      have h2 := succAbove_idx a b (Ne.symm hab)
      have e2 : a.succAbove ((idx a b).succAbove t) = a.succAbove (idx a b) := e.trans h2.symm
      exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective e2)
    · rintro ⟨h1, h2⟩
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq h1
      have hy : y ≠ idx a b := by
        intro e; apply h2; rw [e, succAbove_idx a b (Ne.symm hab)]
      obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
      exact ⟨z, rfl⟩
  have hf : StrictMono (fun t => p.succAbove ((idx p q).succAbove t)) :=
    (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
  have hg : StrictMono (fun t => q.succAbove ((idx q p).succAbove t)) :=
    (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)
  have hr : Set.range (fun t => p.succAbove ((idx p q).succAbove t)) =
      Set.range (fun t => q.succAbove ((idx q p).succAbove t)) := by
    ext x; rw [key p q h, key q p (Ne.symm h)]; tauto
  exact congrFun ((hf.range_inj hg).1 hr) t
theorem sum_succAbove_pairs {k : ℕ} (H : Fin (k+2) → Fin (k+2) → R) :
    ∑ p : Fin (k+2), ∑ m : Fin (k+1), H p (p.succAbove m) =
      ∑ p : Fin (k+2), ∑ q : Fin (k+2), (if p = q then 0 else H p q) := by
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Fin.sum_univ_succAbove _ p, if_pos rfl, zero_add]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [if_neg (Fin.succAbove_ne p m).symm]
theorem pair_antisym {k : ℕ} (u v : Fin (k+2) → R) (Q : Fin (k+2) → Fin (k+1) → R)
    (hQ : ∀ p q, p ≠ q → Q p (idx p q) = Q q (idx q p)) :
    ∑ p : Fin (k+2), ∑ m : Fin (k+1), (-1:R) ^ ((p:ℕ)+1+(m:ℕ)) * u p * v (p.succAbove m) * Q p m =
      -∑ p : Fin (k+2), ∑ m : Fin (k+1), (-1:R) ^ ((p:ℕ)+1+(m:ℕ)) * v p * u (p.succAbove m) * Q p m := by
  have e1 := sum_succAbove_pairs (R := R)
    (fun p q => (-1:R) ^ ((p:ℕ)+1+(idx p q:ℕ)) * u p * v q * Q p (idx p q))
  have e2 := sum_succAbove_pairs (R := R)
    (fun p q => (-1:R) ^ ((p:ℕ)+1+(idx p q:ℕ)) * v p * u q * Q p (idx p q))
  simp only [idx_succAbove] at e1 e2
  rw [e1, e2, Finset.sum_comm (f := fun p q => if p = q then (0:R) else _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases hpq : p = q
  · simp [hpq]
  · rw [if_neg hpq, if_neg (Ne.symm hpq), idx_sign q p (Ne.symm hpq), hQ q p (Ne.symm hpq)]
    ring
theorem pfaff_swap01 (k : ℕ) (B : Matrix (Fin (k+2)) (Fin (k+2)) R) (hB : IsAlt B) :
    pfaff (k+2) (B.submatrix (swap 0 1) (swap 0 1)) = -pfaff (k+2) B := by
  rcases k with _ | _ | k
  · simp [pfaff_succ_succ, pfaff_zero, swap_apply_left, swap_apply_right, hB.2 0 1]
  · rw [pfaff_odd 3 _ rfl, pfaff_odd 3 _ rfl, neg_zero]
  · have hs : ∀ t : Fin (k+2), swap (0 : Fin (k+2+2)) 1 t.succ.succ = t.succ.succ := fun t =>
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by rw [← Fin.succ_zero_eq_one]; exact fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e))
    rw [pfaff_double, pfaff_double]
    simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, hs,
      swap_apply_left, swap_apply_right]
    rw [hB.2 0 1, pair_antisym (fun p => B 0 p.succ.succ) (fun p => B 1 p.succ.succ)
      (fun p m => pfaff k (B.submatrix (fun t => (p.succAbove (m.succAbove t)).succ.succ)
          (fun t => (p.succAbove (m.succAbove t)).succ.succ)))]
    · ring
    · intro p q hpq
      simp only [idx_symm p q hpq]
theorem adj1 {n : ℕ} (i : Fin n) (k : Fin n) :
    swap i.castSucc i.succ (i.succ.succAbove k) = i.castSucc.succAbove k := by
  rcases lt_trichotomy k i with h | h | h
  · have h1 : k.castSucc < i.succ := by rw [Fin.lt_def] at *; simp; omega
    have h2 : k.castSucc < i.castSucc := by rw [Fin.lt_def] at *; simp; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
    apply swap_apply_of_ne_of_ne <;> (intro e; rw [Fin.ext_iff] at e; simp at e; rw [Fin.lt_def] at h; omega)
  · subst h
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp),
      Fin.succAbove_of_le_castSucc _ _ le_rfl, swap_apply_left]
  · have h1 : i.succ ≤ k.castSucc := by rw [Fin.lt_def] at h; rw [Fin.le_def]; simp; omega
    have h2 : i.castSucc ≤ k.castSucc := by rw [Fin.lt_def] at h; rw [Fin.le_def]; simp; omega
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
    apply swap_apply_of_ne_of_ne <;> (intro e; rw [Fin.ext_iff] at e; simp at e; rw [Fin.lt_def] at h; omega)
theorem adj2 {n : ℕ} (i : Fin n) (k : Fin n) :
    swap i.castSucc i.succ (i.castSucc.succAbove k) = i.succ.succAbove k := by
  rw [← adj1, swap_apply_self]
theorem idx_injective {k : ℕ} (p : Fin (k+2)) {x y : Fin (k+2)} (hx : x ≠ p) (hy : y ≠ p)
    (h : idx p x = idx p y) : x = y := by
  rw [← succAbove_idx p x hx, ← succAbove_idx p y hy, h]
theorem swap_succAbove {k : ℕ} (p x y : Fin (k+2)) (hx : x ≠ p) (hy : y ≠ p) (t : Fin (k+1)) :
    swap x y (p.succAbove t) = p.succAbove (swap (idx p x) (idx p y) t) := by
  conv_lhs => rw [← succAbove_idx p x hx, ← succAbove_idx p y hy]
  exact (Fin.succAbove_right_injective).swap_apply _ _ _
omit [CommRing R] in
theorem pfaff_mul_perm {n : ℕ} [Mul R] (σ τ : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    M.submatrix (σ * τ) (σ * τ) = (M.submatrix σ σ).submatrix τ τ := by
  rw [Matrix.submatrix_submatrix]; rfl
theorem pfaff_perm : ∀ (n : ℕ) (σ : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R), IsAlt M →
    pfaff n (M.submatrix σ σ) = (Perm.sign σ : ℤ) * pfaff n M
  | 0, σ, M, _ => by simp [pfaff_zero, Subsingleton.elim σ 1]
  | 1, σ, M, _ => by simp [pfaff_one]
  | n+2, σ, M, hM => by
    have IH := pfaff_perm n
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin (n+1) => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction generalizing M with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        rw [pfaff_swap01 n M hM]; simp
      · 
        set τ' : Perm (Fin (n+1)) := swap i.castSucc i.succ with hτ'
        have hτ0 : swap i.succ.castSucc i.succ.succ (0 : Fin (n+2)) = 0 :=
          swap_apply_of_ne_of_ne (by rw [← Fin.succ_castSucc]; exact (Fin.succ_ne_zero _).symm)
            (Fin.succ_ne_zero _).symm
        have hτs : ∀ j : Fin (n+1), swap i.succ.castSucc i.succ.succ j.succ = (τ' j).succ := by
          intro j; rw [← Fin.succ_castSucc]; exact (Fin.succ_injective _).swap_apply _ _ _
        rw [pfaff_succ_succ, pfaff_succ_succ]
        simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, hτ0, hτs]
        rw [← Equiv.sum_comp τ']
        simp only [hτ', swap_apply_self]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h1 : j = i.castSucc
        · subst h1
          simp only [swap_apply_left, adj1, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
        by_cases h2 : j = i.succ
        · subst h2
          simp only [swap_apply_right, adj2, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
        rw [swap_apply_of_ne_of_ne h1 h2]
        cases n with
        | zero => exact i.elim0
        | succ n =>
        have hne : idx j i.castSucc ≠ idx j i.succ := fun e =>
          (Fin.castSucc_lt_succ (i := i)).ne (idx_injective j (Ne.symm h1) (Ne.symm h2) e)
        simp only [swap_succAbove j _ _ (Ne.symm h1) (Ne.symm h2)]
        have := IH (swap (idx j i.castSucc) (idx j i.succ))
          (M.submatrix (fun k => (j.succAbove k).succ) (fun k => (j.succAbove k).succ))
          (isAlt_submatrix hM _)
        rw [Matrix.submatrix_submatrix, Perm.sign_swap hne] at this
        simp only [Function.comp_def] at this
        rw [this]; push_cast; ring
    | one => simp
    | mul x y _ _ hx hy =>
      rw [pfaff_mul_perm, hy _ (isAlt_submatrix hM _), hx _ hM, Perm.sign_mul]
      push_cast; ring
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {R : Type*} [CommRing R]
theorem pfaff_row (m : ℕ) (N : Matrix (Fin (m+2)) (Fin (m+2)) R) (hN : IsAlt N) (r : Fin (m+2)) :
    pfaff (m+2) N = ∑ j : Fin (m+1), (-1:R) ^ ((r:ℕ) + (j:ℕ)) * N r (r.succAbove j) *
      pfaff m (N.submatrix (fun t => r.succAbove (j.succAbove t)) (fun t => r.succAbove (j.succAbove t))) := by
  have h := pfaff_perm (m+2) (Fin.cycleRange r).symm N hN
  rw [Perm.sign_symm, Fin.sign_cycleRange, pfaff_succ_succ] at h
  simp only [Matrix.submatrix_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ,
    Matrix.submatrix_submatrix, Function.comp_def] at h
  have hs : ((((-1 : ℤˣ) ^ (r:ℕ) : ℤˣ) : ℤ) : R) = (-1 : R) ^ (r:ℕ) := by push_cast; simp
  rw [hs] at h
  have e : pfaff (m+2) N = (-1 : R) ^ (r:ℕ) * ((-1 : R) ^ (r:ℕ) * pfaff (m+2) N) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [e, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_add]; ring
theorem pfS_eq_of {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (X : Finset (Fin n)) {m : ℕ} (h : X.card = m)
    (f : Fin m → Fin n) (hf : ∀ t, f t ∈ X) (hm : StrictMono f) :
    pfS A X = pfaff m (A.submatrix f f) := by
  have key : ∀ (c : ℕ) (hc : X.card = c),
      pfS A X = pfaff c (A.submatrix (X.orderEmbOfFin hc) (X.orderEmbOfFin hc)) := by
    rintro c rfl; rfl
  rw [key m h, ← Finset.orderEmbOfFin_unique h hf hm]
theorem pfS_empty {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : pfS A ∅ = 1 := by
  rw [pfS_eq_of A ∅ (Finset.card_empty) (Fin.elim0) (fun t => t.elim0) (fun a => a.elim0)]; rfl
theorem pfS_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : pfS A Finset.univ = pfaff n A := by
  rw [pfS_eq_of A univ (Finset.card_fin n) id (fun t => Finset.mem_univ _) strictMono_id,
    Matrix.submatrix_id_id]
end
theorem pfS_expand {n : ℕ} (X : Finset (Fin n)) (x : Fin n) (hx : x ∈ X) :
    ∃ ε : Fin n → ℤ, (∀ y, ε y = 1 ∨ ε y = -1) ∧
      ∀ {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R), IsAlt A →
        pfS A X = ∑ y ∈ X.erase x, (ε y : R) * A x y * pfS A ((X.erase x).erase y) := by
  rcases hc : X.card with _ | _ | m
  · exact absurd hc (Finset.card_ne_zero_of_mem hx)
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun A _ => ?_⟩
    have h1 : X.erase x = ∅ := by rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hx, hc]
    rw [h1, Finset.sum_empty, pfS_eq_of A X hc (X.orderEmbOfFin hc)
      (fun t => Finset.orderEmbOfFin_mem _ _ _) (X.orderEmbOfFin hc).strictMono]
    rfl
  · set e := X.orderEmbOfFin hc with he
    obtain ⟨r, hr⟩ : ∃ r, e r = x := by
      have : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
      exact this
    have hc' : (X.erase x).card = m+1 := by rw [Finset.card_erase_of_mem hx, hc]; rfl
    have hmem : ∀ j, e (r.succAbove j) ∈ X.erase x := fun j =>
      Finset.mem_erase.2 ⟨by rw [← hr]; exact e.injective.ne (Fin.succAbove_ne r j),
        Finset.orderEmbOfFin_mem _ _ _⟩
    have he' : ∀ j, (X.erase x).orderEmbOfFin hc' j = e (r.succAbove j) := by
      have := Finset.orderEmbOfFin_unique hc' (f := fun j => e (r.succAbove j)) hmem
        (e.strictMono.comp (Fin.strictMono_succAbove r))
      intro j; exact (congrFun this j).symm
    refine ⟨fun y => if hy : y ∈ X.erase x then
      (-1) ^ ((r:ℕ) + (((X.erase x).orderIsoOfFin hc').symm ⟨y, hy⟩ : ℕ)) else 1, ?_, ?_⟩
    · intro y
      dsimp only
      split_ifs
      · exact neg_one_pow_eq_or ℤ _
      · left; rfl
    · intro R _ A hA
      rw [pfS_eq_of A X hc e (fun t => Finset.orderEmbOfFin_mem _ _ _) e.strictMono,
        pfaff_row m _ (isAlt_submatrix hA _) r]
      rw [← Finset.sum_coe_sort (X.erase x)]
      rw [← ((X.erase x).orderIsoOfFin hc').toEquiv.sum_comp]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hiso : (((X.erase x).orderIsoOfFin hc' j : X.erase x) : Fin n) = e (r.succAbove j) := by
        rw [Finset.coe_orderIsoOfFin_apply, he']
      have hte : ((X.erase x).orderIsoOfFin hc').toEquiv j = (X.erase x).orderIsoOfFin hc' j := rfl
      rw [hte]
      beta_reduce
      rw [dif_pos (((X.erase x).orderIsoOfFin hc') j).2]
      simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
      have hc2 : ((X.erase x).erase (e (r.succAbove j))).card = m := by
        rw [Finset.card_erase_of_mem (hmem j), hc']; rfl
      rw [hiso, pfS_eq_of A _ hc2 (fun t => e (r.succAbove (j.succAbove t)))
        (fun t => Finset.mem_erase.2 ⟨e.injective.ne
          (Fin.succAbove_right_injective.ne (Fin.succAbove_ne j t)), hmem _⟩)
        (e.strictMono.comp ((Fin.strictMono_succAbove r).comp (Fin.strictMono_succAbove j)))]
      rw [← hr]
      simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def]
      push_cast
      ring
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {R : Type*} [CommRing R]
def opM {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k i : Fin n) (c : R) : Matrix (Fin n) (Fin n) R :=
  fun y z => A y z + (if y = k then c * A i z else 0) + (if z = k then c * A y i else 0)
theorem opM_isAlt {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) (k i : Fin n) (c : R) :
    IsAlt (opM A k i c) := by
  refine ⟨fun y => ?_, fun y z => ?_⟩
  · unfold opM; split_ifs <;> simp [hA.1, hA.2 i y]
  · unfold opM; rw [hA.2 y z, hA.2 i z, hA.2 i y]; split_ifs <;> ring
theorem opM_apply_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k i : Fin n) (c : R) {y z : Fin n}
    (hy : y ≠ k) (hz : z ≠ k) : opM A k i c y z = A y z := by
  simp [opM, hy, hz]
theorem opM_apply_row {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (k i : Fin n) (c : R) {z : Fin n}
    (hz : z ≠ k) : opM A k i c k z = A k z + c * A i z := by
  simp [opM, hz]
theorem det_opM {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsAlt A) {k i : Fin n} (hki : k ≠ i)
    (c : R) : (opM A k i c).det = A.det := by
  set B := Matrix.updateRow A k (A k + c • A i) with hB
  have : opM A k i c = Matrix.updateCol B k (fun y => B y k + c • B y i) := by
    ext y z
    simp only [opM, hB, Matrix.updateCol_apply, Matrix.updateRow_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hy : y = k <;> by_cases hz : z = k
    · subst hy; subst hz; simp [hA.1]
    · subst hy; simp [hz]
    · subst hz; simp [hy]
    · simp [hy, hz]
  rw [this, Matrix.det_updateCol_add_smul_self B hki, hB, Matrix.det_updateRow_add_smul_self A hki]
theorem pfaff_dup {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsAlt A) {k i : Fin n} (hki : k ≠ i)
    (h2 : ∀ a : R, a + a = 0 → a = 0) :
    pfaff n (A.submatrix (Function.update id k i) (Function.update id k i)) = 0 := by
  set f := Function.update (id : Fin n → Fin n) k i
  have hf : f ∘ (swap i k) = f := by
    funext y
    simp only [Function.comp_apply, f]
    by_cases hy1 : y = i
    · subst hy1; simp [swap_apply_left, Ne.symm hki]
    by_cases hy2 : y = k
    · subst hy2; simp [swap_apply_right, Function.update_apply]
    · rw [swap_apply_of_ne_of_ne hy1 hy2]
  have := pfaff_perm n (swap i k) (A.submatrix f f) (isAlt_submatrix hA f)
  rw [Matrix.submatrix_submatrix, hf, Perm.sign_swap (Ne.symm hki)] at this
  apply h2
  have h4 : (((-1 : ℤˣ) : ℤ) : R) = -1 := by simp
  rw [h4] at this
  linear_combination this
theorem pfaff_opM (m : ℕ) {A : Matrix (Fin (m+2)) (Fin (m+2)) R} (hA : IsAlt A) {k i : Fin (m+2)}
    (hki : k ≠ i) (c : R) (h2 : ∀ a : R, a + a = 0 → a = 0) :
    pfaff (m+2) (opM A k i c) = pfaff (m+2) A := by
  have hd := pfaff_dup A hA hki h2
  set f := Function.update (id : Fin (m+2) → Fin (m+2)) k i with hf
  have hfk : f k = i := by simp [hf]
  have hfn : ∀ y, y ≠ k → f y = y := fun y hy => by simp [hf, hy]
  rw [pfaff_row m _ (opM_isAlt hA k i c) k, pfaff_row m _ hA k]
  rw [pfaff_row m _ (isAlt_submatrix hA f) k] at hd
  have hmin : ∀ (B : Matrix (Fin (m+2)) (Fin (m+2)) R) (j : Fin (m+1)),
      (∀ y z, y ≠ k → z ≠ k → B y z = A y z) →
      B.submatrix (fun t => k.succAbove (j.succAbove t)) (fun t => k.succAbove (j.succAbove t)) =
        A.submatrix (fun t => k.succAbove (j.succAbove t)) (fun t => k.succAbove (j.succAbove t)) := by
    intro B j hB; ext t u
    exact hB _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  have hmin1 := fun j => hmin (opM A k i c) j (fun y z hy hz => opM_apply_of_ne A k i c hy hz)
  have hmin2 := fun j => hmin (A.submatrix f f) j (fun y z hy hz => by
    simp [Matrix.submatrix_apply, hfn y hy, hfn z hz])
  simp only [hmin1] 
  simp only [hmin2, Matrix.submatrix_apply, hfk, hfn _ (Fin.succAbove_ne k _)] at hd
  have hrow : ∀ j : Fin (m+1), opM A k i c k (k.succAbove j) =
      A k (k.succAbove j) + c * A i (k.succAbove j) := by
    intro j; simp [opM, Fin.succAbove_ne k j]
  simp only [hrow]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← mul_zero c, ← hd, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  ring
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open Finset Equiv
section
variable {K : Type*} [Field K]
theorem sa1_succ {n : ℕ} (j : Fin n) : (1 : Fin (n+2)).succAbove j.succ = j.succ.succ := by
  rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ, Fin.succAbove_zero]
theorem sa1_zero {n : ℕ} : (1 : Fin (n+2)).succAbove 0 = 0 := by
  rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_zero]
theorem block_case (n : ℕ) (IH : ∀ S : Matrix (Fin n) (Fin n) K, IsAlt S → S.det = pfaff n S ^ 2)
    (B : Matrix (Fin (n+2)) (Fin (n+2)) K) (hB : IsAlt B)
    (hcl : ∀ k : Fin n, B 0 k.succ.succ = 0 ∧ B 1 k.succ.succ = 0) :
    B.det = pfaff (n+2) B ^ 2 := by
  set S := B.submatrix (fun t : Fin n => t.succ.succ) (fun t : Fin n => t.succ.succ) with hS
  have hpf : pfaff (n+2) B = B 0 1 * pfaff n S := by
    rw [pfaff_succ_succ, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by rw [(hcl j).1]; ring), add_zero]
    simp [hS, Fin.succ_zero_eq_one]
  have hM : (B.submatrix Fin.succ (Fin.succAbove (1 : Fin (n+2)))).det = - B 0 1 * S.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by
      simp only [Matrix.submatrix_apply, sa1_succ, Fin.succ_zero_eq_one, (hcl j).2]; ring), add_zero]
    simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def,
      Fin.succAbove_zero, Fin.succ_zero_eq_one, sa1_zero, sa1_succ, hB.2 0 1, hS]
    simp
  have hdet : B.det = B 0 1 ^ 2 * S.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by rw [(hcl j).1]; ring), add_zero, hB.1 0]
    rw [Fin.succ_zero_eq_one, hM]
    simp
    ring
  rw [hdet, hpf, IH S (isAlt_submatrix hB _)]; ring
theorem det_eq_sq_field (h2 : (2 : K) ≠ 0) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), IsAlt A → A.det = pfaff n A ^ 2
  | 0, A, _ => by simp [pfaff_zero]
  | 1, A, hA => by rw [Matrix.det_unique, pfaff_one]; simp [hA.1]
  | n+2, A, hA => by
    have IH := det_eq_sq_field h2 n
    have h2' : ∀ a : K, a + a = 0 → a = 0 := fun a ha => by
      have : (2:K) * a = 0 := by rw [two_mul]; exact ha
      exact (mul_eq_zero.1 this).resolve_left h2
    have P : ∀ t : ℕ, ∀ B : Matrix (Fin (n+2)) (Fin (n+2)) K, IsAlt B → B 0 1 ≠ 0 →
        (∀ k : Fin n, t ≤ k.val → B 0 k.succ.succ = 0 ∧ B 1 k.succ.succ = 0) →
        B.det = pfaff (n+2) B ^ 2 := by
      intro t
      induction t with
      | zero => intro B hB _ hcl; exact block_case n IH B hB (fun k => hcl k (Nat.zero_le _))
      | succ t iht =>
        intro B hB ha hcl
        by_cases ht : t < n
        · set k0 : Fin (n+2) := (⟨t, ht⟩ : Fin n).succ.succ with hk0
          have hk00 : k0 ≠ 0 := Fin.succ_ne_zero _
          have hk01 : k0 ≠ 1 := by
            rw [hk0, ← Fin.succ_zero_eq_one]; exact fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e)
          obtain ⟨c, hc⟩ : ∃ c, c = -(B k0 1) / B 0 1 := ⟨_, rfl⟩
          obtain ⟨B1, hB1d⟩ : ∃ B1, B1 = opM B k0 0 c := ⟨_, rfl⟩
          have hB1 : IsAlt B1 := hB1d ▸ opM_isAlt hB k0 0 c
          obtain ⟨d, hd⟩ : ∃ d, d = -(B1 k0 0) / B1 1 0 := ⟨_, rfl⟩
          obtain ⟨B2, hB2d⟩ : ∃ B2, B2 = opM B1 k0 1 d := ⟨_, rfl⟩
          have hB2 : IsAlt B2 := hB2d ▸ opM_isAlt hB1 k0 1 d
          have e10 : B1 1 0 = - B 0 1 := by
            rw [hB1d, opM_apply_of_ne _ _ _ _ (Ne.symm hk01) (Ne.symm hk00), hB.2 0 1]
          have e01 : B2 0 1 = B 0 1 := by
            rw [hB2d, opM_apply_of_ne _ _ _ _ (Ne.symm hk00) (Ne.symm hk01), hB1d,
              opM_apply_of_ne _ _ _ _ (Ne.symm hk00) (Ne.symm hk01)]
          have hdet : B2.det = B.det := by rw [hB2d, det_opM hB1 hk01, hB1d, det_opM hB hk00]
          have hpf : pfaff (n+2) B2 = pfaff (n+2) B := by
            rw [hB2d, pfaff_opM n hB1 hk01 d h2', hB1d, pfaff_opM n hB hk00 c h2']
          rw [← hdet, ← hpf]
          refine iht B2 hB2 (by rw [e01]; exact ha) (fun k hk => ?_)
          by_cases hkt : k.val = t
          · have hk : k.succ.succ = k0 := by rw [hk0]; congr 2; exact Fin.ext hkt
            rw [hk]
            have e1 : B2 k0 1 = 0 := by
              rw [hB2d, opM_apply_row _ _ _ _ (Ne.symm hk01), hB1.1 1, hB1d,
                opM_apply_row _ _ _ _ (Ne.symm hk01), hc]
              field_simp
              ring
            have e0 : B2 k0 0 = 0 := by
              rw [hB2d, opM_apply_row _ _ _ _ (Ne.symm hk00), hd]
              have hne : B1 1 0 ≠ 0 := by rw [e10]; exact neg_ne_zero.2 ha
              field_simp
              ring
            exact ⟨by rw [hB2.2 k0 0, e0, neg_zero], by rw [hB2.2 k0 1, e1, neg_zero]⟩
          · have hk' : t + 1 ≤ k.val := by omega
            have hne : k.succ.succ ≠ k0 := fun e => hkt (by
              have := congrArg Fin.val e; simp [hk0] at this; exact this)
            rw [hB2d, opM_apply_of_ne _ _ _ _ (Ne.symm hk00) hne, opM_apply_of_ne _ _ _ _ (Ne.symm hk01) hne,
              hB1d, opM_apply_of_ne _ _ _ _ (Ne.symm hk00) hne, opM_apply_of_ne _ _ _ _ (Ne.symm hk01) hne]
            exact hcl k hk'
        · exact iht B hB ha (fun k hk => hcl k (by have := k.isLt; omega))
    by_cases hrow : ∀ j, A 0 j = 0
    · rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow, pfaff_succ_succ,
        Finset.sum_eq_zero (fun j _ => by rw [hrow]; ring)]
      ring
    · push Not at hrow
      obtain ⟨j, hj⟩ := hrow
      have hj0 : j ≠ 0 := by rintro rfl; exact hj (hA.1 0)
      set σ : Perm (Fin (n+2)) := swap 1 j
      have hσ0 : σ 0 = 0 := swap_apply_of_ne_of_ne (by simp) (Ne.symm hj0)
      have hσ1 : σ 1 = j := swap_apply_left _ _
      have hB := isAlt_submatrix hA σ
      have key := P n (A.submatrix σ σ) hB (by simp [hσ0, hσ1, hj])
        (fun k hk => absurd k.isLt (by omega))
      rw [Matrix.det_submatrix_equiv_self, pfaff_perm _ σ A hA, mul_pow] at key
      rw [key]
      have : ((((Perm.sign σ : ℤˣ) : ℤ) : K)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
      rw [this, one_mul]
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open MvPolynomial
noncomputable def genAlt (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
  fun i j => if i < j then X (i, j) else if j < i then -X (j, i) else 0
theorem genAlt_isAlt (n : ℕ) : IsAlt (genAlt n) := by
  refine ⟨fun i => by simp [genAlt], fun i j => ?_⟩
  unfold genAlt
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_gt h]
  · subst h; simp
  · simp [h, not_lt_of_gt h]
theorem genAlt_map {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (hA : IsAlt A) :
    (genAlt n).map (eval₂Hom (Int.castRingHom R) (fun p => A p.1 p.2)) = A := by
  ext i j
  simp only [Matrix.map_apply, genAlt]
  rcases lt_trichotomy i j with h | h | h
  · simp [h]
  · subst h; simp [hA.1]
  · simp [h, not_lt_of_gt h, hA.2 j i]
theorem det_genAlt (n : ℕ) : (genAlt n).det = pfaff n (genAlt n) ^ 2 := by
  let P := MvPolynomial (Fin n × Fin n) ℤ
  let ι := algebraMap P (FractionRing P)
  have hinj : Function.Injective ι := IsFractionRing.injective P (FractionRing P)
  have h2 : (2 : FractionRing P) ≠ 0 := by
    have : ι 2 ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι hinj]; exact two_ne_zero
    rwa [map_ofNat] at this
  have h := det_eq_sq_field h2 n ((genAlt n).map ι) (by
    refine ⟨fun i => by simp [(genAlt_isAlt n).1 i], fun i j => by simp [(genAlt_isAlt n).2 i j]⟩)
  rw [pfaff_map' ι, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_pow] at h
  exact hinj h
theorem pfFacts : PfFacts where
  det_eq_sq := by
    intro R _ n A hA
    rw [← genAlt_map A hA, pfaff_map', ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_genAlt,
      map_pow]
  map := fun f n A => pfaff_map' f n A
  expand := fun X x hx => pfS_expand X x hx
  empty := fun A => pfS_empty A
  univ := fun A => pfS_univ A
end CatalyticMatching.Impl
end


