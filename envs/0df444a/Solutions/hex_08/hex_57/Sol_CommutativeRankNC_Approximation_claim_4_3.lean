-- Prove2me | solution 1 for CommutativeRankNC.Approximation.claim_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:41:24.611652+00:00
-- url     : https://prove2.me/submissions/aabfc755-f416-45e1-b7a3-1fedc2b3f303

import Definitions.hex_d4.hex_6e.Def_CommutativeRankNC_Approximation_Schur
import Mathlib
open Matrix PowerSeries
noncomputable section
namespace CommutativeRankNC.Approximation
section RK
lemma sc_extract {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] (v : ι → V) :
    ∃ I : Fin (Module.finrank K (Submodule.span K (Set.range v))) → ι, LinearIndependent K (v ∘ I) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K v
  have : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hc : Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card κ := by
    rw [← hsp, finrank_span_eq_card hli]
  let e : Fin (Module.finrank K (Submodule.span K (Set.range v))) ≃ κ :=
    (finCongr hc).trans (Fintype.equivFin κ).symm
  refine ⟨a ∘ e, ?_⟩
  exact hli.comp e e.injective
lemma sc_minor_of_rank {K : Type*} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) :
    ∃ I J : Fin M.rank → Fin s, (M.submatrix I J).det ≠ 0 := by
  obtain ⟨J, hJ⟩ := sc_extract (K := K) M.col
  have hr : M.rank = Module.finrank K (Submodule.span K (Set.range M.col)) :=
    rank_eq_finrank_span_cols M
  let J' : Fin M.rank → Fin s := J ∘ finCongr hr
  have hJ' : LinearIndependent K (M.col ∘ J') := hJ.comp _ (finCongr hr).injective
  let N := M.submatrix id J'
  have hNr : N.rank = M.rank := by
    have h1 : Nᵀ.rank = M.rank := by
      have := LinearIndependent.rank_matrix (M := Nᵀ) (by
        have : Nᵀ.row = M.col ∘ J' := by ext i j; rfl
        rw [this]; exact hJ')
      simpa using this
    rwa [rank_transpose] at h1
  obtain ⟨I, hI⟩ := sc_extract (K := K) N.row
  have hr2 : M.rank = Module.finrank K (Submodule.span K (Set.range N.row)) := by
    exact hNr.symm.trans (rank_eq_finrank_span_row N)
  let I' : Fin M.rank → Fin s := I ∘ finCongr hr2
  have hI' : LinearIndependent K (N.row ∘ I') := hI.comp _ (finCongr hr2).injective
  refine ⟨I', J', ?_⟩
  have hu : IsUnit (M.submatrix I' J') := by
    rw [← linearIndependent_rows_iff_isUnit]
    have : (M.submatrix I' J').row = N.row ∘ I' := by ext i j; rfl
    rw [this]; exact hI'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
lemma sc_rank_of_minor {K : Type*} [Field K] {s δ : ℕ} (M : Matrix (Fin s) (Fin s) K)
    (I J : Fin δ → Fin s) (h : (M.submatrix I J).det ≠ 0) : δ ≤ M.rank := by
  have := rank_submatrix_le M I J
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at this
  exact this
lemma sc_rank_fromBlocks_one {K : Type*} [Field K] (a b : ℕ) :
    (fromBlocks (1 : Matrix (Fin a) (Fin a) K) 0 0 (0 : Matrix (Fin b) (Fin b) K)).rank = a := by
  classical
  rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, rank_diagonal]
  have : Fintype.card {i : Fin a ⊕ Fin b // Sum.elim (fun _ => (1 : K)) (fun _ => 0) i ≠ 0} =
      Fintype.card (Fin a) := by
    refine Fintype.card_congr ⟨fun x => ?_, fun i => ⟨Sum.inl i, by simp⟩, ?_, ?_⟩
    · rcases x with ⟨x, hx⟩
      cases x with
      | inl i => exact i
      | inr i => exact absurd rfl hx
    · rintro ⟨x, hx⟩
      cases x with
      | inl i => rfl
      | inr i => exact absurd rfl hx
    · intro i; rfl
  rw [this, Fintype.card_fin]
lemma sc_rank_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m K) : (A.map f).rank = A.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form A
  have hV' : IsUnit (V.map f) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hV ⊢
    rw [show (V.map f).det = f V.det from (f.map_det V).symm]; exact hV.map f
  have hU' : IsUnit (U.map f) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hU ⊢
    rw [show (U.map f).det = f U.det from (f.map_det U).symm]; exact hU.map f
  have h' : V.map f * A.map f * U.map f =
      (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) L) 0 0
        (0 : Matrix (Fin (Fintype.card m - A.rank)) (Fin (Fintype.card m - A.rank)) L)).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    ext i j
    simp only [map_apply, submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;> simp [one_apply, apply_ite f]
  have := congrArg Matrix.rank h'
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU'),
    rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV'),
    rank_submatrix, sc_rank_fromBlocks_one] at this
  exact this
end RK
lemma sc_minor_of_rank_eq {K : Type*} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (δ : ℕ)
    (h : M.rank = δ) : ∃ I J : Fin δ → Fin s, (M.submatrix I J).det ≠ 0 := by
  subst h; exact sc_minor_of_rank M
section C43
def scPP {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n) :
    Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial (Fin m) ℚ)) :=
  fun u v => Polynomial.C (MvPolynomial.C (A u v)) +
    Polynomial.X * Polynomial.C (∑ i, MvPolynomial.X i * MvPolynomial.C (B i u v))
def scEv {m : ℕ} (s : ℚ) (a : Fin m → ℚ) : Polynomial (MvPolynomial (Fin m) ℚ) →+* ℚ :=
  Polynomial.eval₂RingHom (MvPolynomial.eval a) s
lemma scPP_ev {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n) (s : ℚ) (a : Fin m → ℚ) :
    (scPP B A).map (scEv s a) = A + s • ∑ i, a i • B i := by
  ext u v
  simp [scPP, scEv, Matrix.sum_apply, Finset.mul_sum, Polynomial.eval₂_finset_sum]
lemma sc_poly_zero {m : ℕ} (p : Polynomial (MvPolynomial (Fin m) ℚ))
    (h : ∀ s a, scEv s a p = 0) : p = 0 := by
  ext j : 1
  rw [Polynomial.coeff_zero]
  apply MvPolynomial.funext; intro a
  rw [map_zero]
  have hpa : p.map (MvPolynomial.eval a) = 0 := by
    apply Polynomial.funext; intro s
    rw [Polynomial.eval_map, Polynomial.eval_zero]
    simpa [scEv] using h s a
  have := congrArg (fun q => q.coeff j) hpa
  simpa [Polynomial.coeff_map] using this
def scψ (m : ℕ) : Polynomial (MvPolynomial (Fin m) ℚ) →+*
    FractionRing (Polynomial (RationalFunctions m)) :=
  (algebraMap _ _).comp (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m)))
lemma scψ_inj (m : ℕ) : Function.Injective (scψ m) := by
  intro p q h
  simp only [scψ, RingHom.comp_apply, Polynomial.coe_mapRingHom] at h
  exact Polynomial.map_injective _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (RationalFunctions m))
    (IsFractionRing.injective (Polynomial (RationalFunctions m))
      (FractionRing (Polynomial (RationalFunctions m))) h)
lemma scPP_ψ {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n) :
    affinePencil (A.map (algebraMap ℚ (RationalFunctions m))) (genericPencil B) =
      (scPP B A).map (scψ m) := by
  have hq : ∀ q : ℚ, algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m) (MvPolynomial.C q) =
      algebraMap ℚ (RationalFunctions m) q := fun q =>
    congrFun (congrArg DFunLike.coe (RingHom.ext_rat
      ((algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m)).comp MvPolynomial.C)
      (algebraMap ℚ (RationalFunctions m)))) q
  ext u v
  simp only [affinePencil, genericPencil, scPP, Matrix.map_apply, scψ, RingHom.comp_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, hq]
theorem sc_claim_4_3 {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n)
    (hA : A ∈ matrixSpace B) :
    (affinePencil (A.map (algebraMap ℚ (RationalFunctions m))) (genericPencil B)).rank =
      commutativeRank B := by
  classical
  have hbdd : BddAbove {r | ∃ A ∈ matrixSpace B, A.rank = r} :=
    ⟨n, by rintro r ⟨M, -, rfl⟩; exact rank_le_width M⟩
  have hle : ∀ M ∈ matrixSpace B, M.rank ≤ commutativeRank B :=
    fun M hM => le_csSup hbdd ⟨M, hM, rfl⟩
  have hmem : ∀ (s : ℚ) (a : Fin m → ℚ), A + s • ∑ i, a i • B i ∈ matrixSpace B := by
    intro s a
    refine Submodule.add_mem _ hA (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  have hvan : ∀ δ, commutativeRank B < δ → ∀ I J : Fin δ → Fin n,
      ((scPP B A).submatrix I J).det = 0 := by
    intro δ hδ I J
    apply sc_poly_zero; intro s a
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, scPP_ev]
    by_contra hne
    have h1 := sc_rank_of_minor _ I J hne
    have h2 := hle _ (hmem s a)
    omega
  have hdet : ∀ {δ : ℕ} (I J : Fin δ → Fin n),
      (((scPP B A).map (scψ m)).submatrix I J).det = scψ m ((scPP B A).submatrix I J).det := by
    intro δ I J
    rw [submatrix_map]; exact ((scψ m).map_det _).symm
  rw [scPP_ψ]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨I, J, hIJ⟩ := sc_minor_of_rank ((scPP B A).map (scψ m))
    apply hIJ
    rw [hdet, hvan _ hlt I J, map_zero]
  · obtain ⟨A0, hA0, hr0⟩ : commutativeRank B ∈ {r | ∃ A ∈ matrixSpace B, A.rank = r} :=
      Nat.sSup_mem ⟨A.rank, A, hA, rfl⟩ hbdd
    have hA0' : A0 ∈ Submodule.span ℚ (Set.range B) := hA0
    have hA' : A ∈ Submodule.span ℚ (Set.range B) := hA
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hA0'
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hA'
    have hpt : A + (1 : ℚ) • ∑ i, (β i - α i) • B i = A0 := by
      simp only [one_smul, sub_smul, Finset.sum_sub_distrib, hβ, hα]; abel
    obtain ⟨I, J, hIJ⟩ := sc_minor_of_rank_eq A0 (commutativeRank B) hr0
    apply sc_rank_of_minor _ I J
    rw [hdet]
    intro h0
    have hp : ((scPP B A).submatrix I J).det = 0 := scψ_inj m (h0.trans (map_zero _).symm)
    apply hIJ
    rw [← hpt, ← scPP_ev, submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hp,
      map_zero]
end C43
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n)
    (hA : A ∈ matrixSpace B) :
    (affinePencil (A.map (algebraMap ℚ (RationalFunctions m))) (genericPencil B)).rank =
      commutativeRank B := sc_claim_4_3 B A hA
