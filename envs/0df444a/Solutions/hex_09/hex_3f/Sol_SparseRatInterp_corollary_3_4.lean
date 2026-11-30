-- Prove2me | solution 1 for SparseRatInterp.corollary_3_4
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T14:47:58.897412+00:00
-- url     : https://prove2.me/submissions/b485e89f-80f5-4920-bd26-a03f7504b718

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

section -- SparseUniSpecialization


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

noncomputable def splitAt {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) F →ₐ[F] Polynomial (MvPolynomial {k : Fin n // k ≠ i} F) :=
  (optionEquivLeft F _).toAlgHom.comp (rename (Equiv.optionSubtypeNe i).symm)

theorem splitAt_injective {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    Function.Injective (splitAt (F := F) i) :=
  (optionEquivLeft F _).injective.comp
    (rename_injective _ (Equiv.optionSubtypeNe i).symm.injective)

theorem uniIn_eq_map_splitAt {F : Type} [Field F] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) :
    uniIn i p = (splitAt i p).map (rename (R := F) (Subtype.val : {k : Fin n // k ≠ i} → Fin n)).toRingHom := by
  change aeval (fun k : Fin n => if k = i then Polynomial.X else Polynomial.C (X k)) p =
    ((Polynomial.mapAlgHom (rename (R := F) (Subtype.val : {k : Fin n // k ≠ i} → Fin n))).comp
      (splitAt i)) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k = i
  · subst k
    simp [splitAt]
  · simp [splitAt, hk, Equiv.optionSubtypeNe_symm_of_ne hk]

theorem uniIn_injective {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    Function.Injective (uniIn (F := F) i) := by
  intro p q h
  rw [uniIn_eq_map_splitAt, uniIn_eq_map_splitAt] at h
  exact splitAt_injective i (Polynomial.map_injective _ (rename_injective _ Subtype.val_injective) h)

theorem uniIn_natDegree {F : Type} [Field F] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) :
    (uniIn i p).natDegree = p.degreeOf i := by
  rw [uniIn_eq_map_splitAt, Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective)]
  exact (degreeOf_eq_natDegree i p).symm

/-- All coefficients of the univariate presentation have a common set of tail
exponents, with at most as many elements as the original support. -/
theorem uniIn_support_envelope {F : Type} [Field F] {n s d : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) (hp : InP s d p) :
    ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧ (∀ μ ∈ A, ∀ j, μ j ≤ d) ∧
      ∀ k, ((uniIn i p).coeff k).support ⊆ A := by
  classical
  let f := (Equiv.optionSubtypeNe i).symm
  let e : {k : Fin n // k ≠ i} → Fin n := Subtype.val
  let drop (μ : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
    Finsupp.mapDomain e (Finsupp.some (Finsupp.mapDomain f μ))
  refine ⟨p.support.image drop, Finset.card_image_le.trans hp.1, ?_, ?_⟩
  · intro μ hμ j
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hμ
    by_cases hj : j = i
    · subst j
      have hi : i ∉ Set.range e := by
        rintro ⟨u, hu⟩
        exact u.property hu
      simp only [drop, Finsupp.mapDomain_of_notMem_range _ _ hi, Nat.zero_le]
    · have hj' : f j = some ⟨j, hj⟩ := Equiv.optionSubtypeNe_symm_of_ne hj
      change drop a (e ⟨j, hj⟩) ≤ d
      dsimp only [drop]
      rw [Finsupp.mapDomain_apply Subtype.val_injective, Finsupp.some_apply, ← hj',
        Finsupp.mapDomain_apply f.injective]
      exact (monomial_le_degreeOf j ha).trans (hp.2 j)
  · intro k
    rw [uniIn_eq_map_splitAt, Polynomial.coeff_map]
    change (rename e ((splitAt i p).coeff k)).support ⊆ _
    rw [support_rename_of_injective Subtype.val_injective]
    intro μ hμ
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hμ
    have hb' : b.optionElim k ∈ (rename f p).support :=
      (mem_support_coeff_optionEquivLeft F).mp hb
    rw [support_rename_of_injective f.injective] at hb'
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb'
    refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
    change Finsupp.mapDomain e (Finsupp.some (Finsupp.mapDomain f a)) = Finsupp.mapDomain e b
    rw [hab, Finsupp.some_optionElim]

theorem revGen_eq_map_uniIn {F : Type} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    aeval (revGen n m q α β i) p = (uniIn i p).map (bind₁ (ksGen n m q α β)).toRingHom := by
  change aeval (revGen n m q α β i) p =
    ((Polynomial.mapAlgHom (bind₁ (ksGen n m q α β))).comp
      (aeval (fun k : Fin n => if k = i then Polynomial.X else Polynomial.C (X k)))) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  by_cases hk : k = i <;> simp [revGen, hk]

theorem leadingCoeff_uniIn_inP {F : Type} [Field F] {n s d : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) F) (hp : InP s d p) :
    InP s d (uniIn i p).leadingCoeff := by
  obtain ⟨A, hA, hdeg, hs⟩ := uniIn_support_envelope i p hp
  refine ⟨(Finset.card_le_card (hs _)).trans hA, ?_⟩
  intro j
  rw [degreeOf_le_iff]
  exact fun μ hμ => hdeg μ (hs _ hμ) j

theorem aeval_revGen_degree_of_hit {F : Type} [Field F] {n m q s d : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n)
    (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) (hpP : InP s d p)
    (hit : ∀ f : MvPolynomial (Fin n) F, f ≠ 0 → InP s d f → bind₁ (ksGen n m q α β) f ≠ 0) :
    (aeval (revGen n m q α β i) p).natDegree = (uniIn i p).natDegree ∧
      aeval (revGen n m q α β i) p ≠ 0 := by
  have hU : uniIn i p ≠ 0 := by
    intro h
    apply hp
    apply uniIn_injective i
    simpa [uniIn] using h
  have hlead := hit _ (Polynomial.leadingCoeff_ne_zero.mpr hU) (leadingCoeff_uniIn_inP i p hpP)
  rw [revGen_eq_map_uniIn]
  refine ⟨Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlead, ?_⟩
  intro h
  apply hlead
  have hc := congrArg (fun r : Polynomial (MvPolynomial (Fin 4) F) =>
      r.coeff (uniIn i p).natDegree) h
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
  exact hc

end SparseRatInterp

end

section -- SparseDeterminant


set_option autoImplicit false

open scoped BigOperators
open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

/-- One exponent choice per column accounts for all determinant monomials. -/
theorem claim_3_3_minor_bounds {F : Type} [Field F] (n a b s d : ℕ)
    (M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) F))
    (hcol : ∀ j : Fin b, ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧
      (∀ μ ∈ A, ∀ i, μ i ≤ d) ∧ ∀ r : Fin a, (M r j).support ⊆ A) :
    ∀ (k : ℕ) (ρ : Fin k → Fin a) (κ : Fin k → Fin b),
      IsSparse (s ^ k) (M.submatrix ρ κ).det ∧ IndDegLE (k * d) (M.submatrix ρ κ).det := by
  classical
  intro k ρ κ
  choose A hAcard hAdeg hAsupport using hcol
  let B : Fin k → Finset (Fin n →₀ ℕ) := fun j => A (κ j)
  let N := M.submatrix ρ κ
  let rowTerm (j : Fin k) (e : Fin n →₀ ℕ) (i : Fin k) : MvPolynomial (Fin n) F :=
    monomial e (coeff e (M (ρ i) (κ j)))
  let Q (μ : Fin k → Fin n →₀ ℕ) : Matrix (Fin k) (Fin k) F :=
    Matrix.of fun j i => coeff (μ j) (M (ρ i) (κ j))
  have hrows : N.transpose = (fun j => ∑ e ∈ B j, rowTerm j e) := by
    apply Matrix.ext
    intro j i
    change M (ρ i) (κ j) = (∑ e ∈ B j, rowTerm j e) i
    rw [Finset.sum_apply]
    refine (MvPolynomial.as_sum _).trans (Finset.sum_subset (hAsupport (κ j) (ρ i)) ?_)
    intro e _ he
    change monomial e (coeff e (M (ρ i) (κ j))) = 0
    rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
  have hfactor (μ : Fin k → Fin n →₀ ℕ) :
      (Matrix.of fun j => rowTerm j (μ j)).det = monomial (∑ j, μ j) (Q μ).det := by
    let R : F →+* MvPolynomial (Fin n) F := MvPolynomial.C
    have hM : (Matrix.of fun j => rowTerm j (μ j)) =
        Matrix.of (fun j i => monomial (μ j) (1 : F) * (R.mapMatrix (Q μ)) j i) := by
      apply Matrix.ext
      intro j i
      change monomial (μ j) (coeff (μ j) (M (ρ i) (κ j))) =
        monomial (μ j) (1 : F) * C (coeff (μ j) (M (ρ i) (κ j)))
      rw [mul_comm, C_mul_monomial, mul_one]
    rw [hM, Matrix.det_mul_column, ← R.map_det, mul_comm]
    exact (monomial_sum_index Finset.univ μ (Q μ).det).symm
  have hexpand : N.det =
      ∑ μ ∈ Fintype.piFinset B, monomial (∑ j, μ j) (Q μ).det := by
    rw [← Matrix.det_transpose N]
    change Matrix.detRowAlternating.toMultilinearMap N.transpose = _
    rw [hrows, MultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl (fun μ _ => hfactor μ)
  have hsupport : N.det.support ⊆ (Fintype.piFinset B).image (fun μ => ∑ j, μ j) := by
    rw [hexpand]
    intro e he
    obtain ⟨μ, hμ, heμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heμ)
    exact Finset.mem_image.mpr ⟨μ, hμ, heq.symm⟩
  refine ⟨?_, ?_⟩
  · change N.det.support.card ≤ s ^ k
    calc
      N.det.support.card ≤ ((Fintype.piFinset B).image (fun μ => ∑ j, μ j)).card :=
        Finset.card_le_card hsupport
      _ ≤ (Fintype.piFinset B).card := Finset.card_image_le
      _ = ∏ j : Fin k, (B j).card := Fintype.card_piFinset _
      _ ≤ ∏ _j : Fin k, s := Finset.prod_le_prod' (fun j _ => hAcard (κ j))
      _ = s ^ k := by simp
  · intro i
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro e he
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (hsupport he)
    rw [Finsupp.finsetSum_apply]
    calc
      (∑ j : Fin k, μ j i) ≤ ∑ _j : Fin k, d :=
        Finset.sum_le_sum (fun j _ => hAdeg (κ j) (μ j) (Fintype.mem_piFinset.mp hμ j) i)
      _ = k * d := by simp

#print axioms claim_3_3_minor_bounds

end SparseRatInterp

end

section -- SparseRankCertificate


set_option autoImplicit false

private theorem sparseRank_selectLinearIndependent
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    (v : ι → V) {r : ℕ}
    (h : Module.finrank K (Submodule.span K (Set.range v)) = r) :
    ∃ f : Fin r → ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨ι', f, hf, hspan, hind⟩ := exists_linearIndependent' K v
  letI : Finite ι' := Finite.of_injective f hf
  letI : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = r := by
    rw [← finrank_span_eq_card hind, hspan, h]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨f ∘ e, hind.comp e e.injective⟩

private theorem sparseRank_existsNonzeroMinor
    {K : Type*} [Field K] {a b r : ℕ} (A : Matrix (Fin a) (Fin b) K) (hr : A.rank = r) :
    ∃ (ρ : Fin r → Fin a) (κ : Fin r → Fin b), (A.submatrix ρ κ).det ≠ 0 := by
  obtain ⟨κ, hk⟩ := sparseRank_selectLinearIndependent A.col
    ((Matrix.rank_eq_finrank_span_cols A).symm.trans hr)
  let C := A.submatrix (id : Fin a → Fin a) κ
  have hcol : LinearIndependent K C.col := hk
  have hc : C.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol, Fintype.card_fin]
  obtain ⟨ρ, hρ⟩ := sparseRank_selectLinearIndependent C.row
    ((Matrix.rank_eq_finrank_span_row C).symm.trans hc)
  have hrow : LinearIndependent K (A.submatrix ρ κ).row := hρ
  exact ⟨ρ, κ, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrow)).ne_zero⟩

private theorem sparseRank_det_map
    {R S : Type*} [CommRing R] [CommRing S] {a b k : ℕ}
    (M : Matrix (Fin a) (Fin b) R) (f : R →+* S)
    (ρ : Fin k → Fin a) (κ : Fin k → Fin b) :
    ((M.map f).submatrix ρ κ).det = f (M.submatrix ρ κ).det :=
  (f.map_det (M.submatrix ρ κ)).symm

/-- A maximal nonzero minor over a domain certifies the fraction-field rank at every
specialization to a field in which the minor stays nonzero. -/
theorem sparseRank_certificate
    {R : Type*} [CommRing R] [IsDomain R] {a b r : ℕ}
    (M : Matrix (Fin a) (Fin b) R)
    (hr : (M.map (algebraMap R (FractionRing R))).rank = r) :
    ∃ (ρ : Fin r → Fin a) (κ : Fin r → Fin b),
      (M.submatrix ρ κ).det ≠ 0 ∧
      ∀ (L : Type*) [Field L] (σ : R →+* L),
        σ (M.submatrix ρ κ).det ≠ 0 → (M.map σ).rank = r := by
  let i := algebraMap R (FractionRing R)
  obtain ⟨ρ, κ, hnz⟩ := sparseRank_existsNonzeroMinor (M.map i) hr
  refine ⟨ρ, κ, ?_, ?_⟩
  · intro h
    exact hnz (by rw [sparseRank_det_map, h, map_zero])
  intro L _ σ hσ
  have hdet : ((M.map σ).submatrix ρ κ).det ≠ 0 := by
    rwa [sparseRank_det_map]
  have hlower := Matrix.rank_submatrix_le (M.map σ) ρ κ
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hlower
  refine le_antisymm ?_ hlower
  obtain ⟨ρ', κ', hs⟩ := sparseRank_existsNonzeroMinor (M.map σ) rfl
  have hraw : (M.submatrix ρ' κ').det ≠ 0 := by
    intro h
    exact hs (by rw [sparseRank_det_map, h, map_zero])
  have hfrac : ((M.map i).submatrix ρ' κ').det ≠ 0 := by
    rw [sparseRank_det_map]
    exact fun h => hraw (IsFractionRing.to_map_eq_zero_iff.mp h)
  have hle := Matrix.rank_submatrix_le (M.map i) ρ' κ'
  have hi : (M.map i).rank = r := hr
  rwa [Matrix.rank_of_det_ne_zero hfrac, Fintype.card_fin, hi] at hle

#print axioms sparseRank_certificate

end

section -- SparseSylvesterSpecialization


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

/-- Column supports in the native Sylvester ordering. Mathlib places the shifts
of the second polynomial first, then the shifts of the first. -/
theorem sylvester_uniIn_support {F : Type} [Field F] {n s d : ℕ}
    (i : Fin n) (p q : MvPolynomial (Fin n) F)
    (hp : InP s d p) (hq : InP s d q) (a b : ℕ) :
    ∀ j : Fin (a + b), ∃ A : Finset (Fin n →₀ ℕ), A.card ≤ s ∧
      (∀ μ ∈ A, ∀ k, μ k ≤ d) ∧ ∀ r,
        ((Polynomial.sylvester (uniIn i p) (uniIn i q) a b) r j).support ⊆ A := by
  obtain ⟨P, hP, hPd, hPa⟩ := uniIn_support_envelope i p hp
  obtain ⟨Q, hQ, hQd, hQa⟩ := uniIn_support_envelope i q hq
  intro j
  induction j using Fin.addCases with
  | left k =>
    refine ⟨Q, hQ, hQd, fun r => ?_⟩
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · exact hQa _
    · simp
  | right k =>
    refine ⟨P, hP, hPd, fun r => ?_⟩
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · exact hPa _
    · simp

/-- A parameterized proof of the rank equality in Corollary 3.4.
The hitting property is stated on the actual rank-sized minor class. -/
theorem sylvester_uniIn_rank_of_hit {F : Type} [Field F] {n m q s d : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n)
    (p p' : MvPolynomial (Fin n) F) (hp : InP s d p) (hp' : InP s d p')
    (hit : ∀ (r : ℕ), r ≤ 2 * d → ∀ f : MvPolynomial (Fin n) F,
      f ≠ 0 → IsSparse (s ^ r) f → IndDegLE (r * d) f →
      bind₁ (ksGen n m q α β) f ≠ 0) :
    let a := (uniIn i p).natDegree
    let b := (uniIn i p').natDegree
    (Polynomial.sylvester
      ((aeval (revGen n m q α β i) p).map
        (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))))
      ((aeval (revGen n m q α β i) p').map
        (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))))
      a b).rank =
    (Polynomial.sylvester
      ((uniIn i p).map
        (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
      ((uniIn i p').map
        (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
      a b).rank := by
  dsimp only
  let U := uniIn i p
  let V := uniIn i p'
  let a := U.natDegree
  let b := V.natDegree
  let A := MvPolynomial (Fin n) F
  let B := MvPolynomial (Fin 4) F
  let M := Polynomial.sylvester U V a b
  let σ : A →+* FractionRing B :=
    (algebraMap B (FractionRing B)).comp (bind₁ (ksGen n m q α β)).toRingHom
  have hcomp (g : MvPolynomial (Fin n) F) :
      (aeval (revGen n m q α β i) g).map (algebraMap B (FractionRing B)) =
        (uniIn i g).map σ := by
    rw [revGen_eq_map_uniIn, Polynomial.map_map]
  rw [hcomp p, hcomp p', Polynomial.sylvester_map_map, Polynomial.sylvester_map_map]
  change (M.map σ).rank = (M.map (algebraMap A (FractionRing A))).rank
  let r := (M.map (algebraMap A (FractionRing A))).rank
  obtain ⟨I, J, hminor, hcert⟩ := sparseRank_certificate (r := r) M rfl
  have hr₀ : r ≤ a + b := by
    simpa [r, Fintype.card_fin] using (M.map (algebraMap A (FractionRing A))).rank_le_card_height
  have ha : a ≤ d := (uniIn_natDegree i p).trans_le (hp.2 i)
  have hb : b ≤ d := (uniIn_natDegree i p').trans_le (hp'.2 i)
  obtain ⟨hs, hd⟩ := claim_3_3_minor_bounds n (a + b) (a + b) s d M
    (sylvester_uniIn_support i p p' hp hp' a b) r I J
  have hcast := hit r (by omega) (M.submatrix I J).det hminor hs hd
  apply hcert _ σ
  exact fun h => hcast (IsFractionRing.to_map_eq_zero_iff.mp h)

end SparseRatInterp

end

section -- SparseCorollary34Core


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg
open Classical

/-- The rank identity and the bounded sparse hitting property constitute the
two algebraic inputs to the degree assertion of Corollary 3.4. -/
theorem corollary34_core {F : Type} [Field F] {n m q s d : ℕ}
    (α : Fin m → F) (β : Fin n → F) (i : Fin n)
    (p p' : MvPolynomial (Fin n) F) (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hpP : InP s d p) (hpP' : InP s d p')
    (hit : ∀ (r : ℕ), r ≤ 2 * d → ∀ f : MvPolynomial (Fin n) F,
      f ≠ 0 → IsSparse (s ^ r) f → IndDegLE (r * d) f →
      bind₁ (ksGen n m q α β) f ≠ 0)
    (hitLead : ∀ f : MvPolynomial (Fin n) F, f ≠ 0 → InP s d f →
      bind₁ (ksGen n m q α β) f ≠ 0)
    (rankFormula : ∀ (K : Type) [Field K] (U V : Polynomial K), U ≠ 0 → V ≠ 0 →
      (EuclideanDomain.gcd U V).natDegree = U.natDegree + V.natDegree -
        (Polynomial.sylvester U V U.natDegree V.natDegree).rank) :
    gcdDeg
      ((aeval (revGen n m q α β i) p).map
        (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))))
      ((aeval (revGen n m q α β i) p').map
        (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)))) =
    gcdDeg
      ((uniIn i p).map
        (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
      ((uniIn i p').map
        (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))) := by
  let A := MvPolynomial (Fin n) F
  let B := MvPolynomial (Fin 4) F
  let L := FractionRing A
  let E := FractionRing B
  let u := algebraMap A L
  let v := algebraMap B E
  let P := (uniIn i p).map u
  let Q := (uniIn i p').map u
  let PP := (aeval (revGen n m q α β i) p).map v
  let QQ := (aeval (revGen n m q α β i) p').map v
  let a := (uniIn i p).natDegree
  let b := (uniIn i p').natDegree
  have hu : Function.Injective u := IsFractionRing.injective A L
  have hv : Function.Injective v := IsFractionRing.injective B E
  have degreeOf (g : MvPolynomial (Fin n) F) (hg : g ≠ 0) (hgP : InP s d g) :
      ((aeval (revGen n m q α β i) g).map v).natDegree = (uniIn i g).natDegree ∧
      (aeval (revGen n m q α β i) g).map v ≠ 0 := by
    obtain ⟨hd, hn⟩ := aeval_revGen_degree_of_hit α β i g hg hgP hitLead
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hv]
      exact hd
    · exact fun eq => hn ((Polynomial.map_injective v hv) (eq.trans (Polynomial.map_zero v).symm))
  have hUni (g : MvPolynomial (Fin n) F) (hg : g ≠ 0) :
      ((uniIn i g).map u).natDegree = (uniIn i g).natDegree ∧ (uniIn i g).map u ≠ 0 := by
    refine ⟨Polynomial.natDegree_map_eq_of_injective hu _, ?_⟩
    intro eq
    have h : (uniIn i g).map u = (uniIn i 0).map u := by simpa [uniIn] using eq
    exact hg (uniIn_injective i (Polynomial.map_injective u hu h))
  have applyRank {K : Type} [Field K] (X Y : Polynomial K) (hx : X ≠ 0) (hy : Y ≠ 0)
      (c e : ℕ) (hc : X.natDegree = c) (he : Y.natDegree = e) :
      gcdDeg X Y = c + e - (Polynomial.sylvester X Y c e).rank := by
    subst c
    subst e
    exact rankFormula K X Y hx hy
  obtain ⟨ha, hp₀⟩ := hUni p hp
  obtain ⟨hb, hq₀⟩ := hUni p' hp'
  obtain ⟨ha', hpp₀⟩ := degreeOf p hp hpP
  obtain ⟨hb', hqq₀⟩ := degreeOf p' hp' hpP'
  change gcdDeg PP QQ = gcdDeg P Q
  rw [applyRank PP QQ hpp₀ hqq₀ a b ha' hb', applyRank P Q hp₀ hq₀ a b ha hb]
  rw [sylvester_uniIn_rank_of_hit α β i p p' hpP hpP' hit]

end SparseRatInterp

end

section -- SparseGeneratorSpecialize


open MvPolynomial
open scoped BigOperators

namespace SparseRatInterp

/-- Fix the KS interpolation node and set the selector variable to one,
leaving only the power parameter as a univariate indeterminate. -/
noncomputable def ksLine {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) (j : Fin m) : Fin 4 → Polynomial F :=
  ![Polynomial.X, Polynomial.C (α j), 0, 1]

theorem ksGen_aeval_line {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α)
    (j : Fin m) (k : Fin n) :
    MvPolynomial.aeval (ksLine α j) (ksGen n m q α β k) =
      Polynomial.X ^ (((j : ℕ) + 1) ^ ((k : ℕ) + 1) % q) := by
  classical
  have hnode (i : Fin m) :
      MvPolynomial.aeval (ksLine α j)
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 4) F) (Lagrange.basis Finset.univ α i)) =
        if i = j then 1 else 0 := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (Polynomial.C (α j)) (Lagrange.basis Finset.univ α i) = _
    rw [← Polynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    by_cases hij : i = j
    · subst i
      rw [Lagrange.eval_basis_self hα.injOn (Finset.mem_univ j), map_one, if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), map_zero, if_neg hij]
  have hzero : ksLine α j 0 = Polynomial.X := rfl
  have hthree : ksLine α j 3 = 1 := rfl
  unfold ksGen
  simp only [map_sum, map_mul, map_add, map_sub, map_one, map_pow,
    MvPolynomial.aeval_X, hthree, sub_self, mul_zero, add_zero, mul_one, hzero, hnode]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg hi, zero_mul]
  · simp

/-- Setting the Shpilka–Volkovich power variable to zero recovers the
four-seed Klivans–Spielman generator. -/
noncomputable def dropSV {F : Type*} [Field F] (j : Fin 6) : MvPolynomial (Fin 4) F :=
  if hj : (j : ℕ) < 4 then X ⟨j.val, hj⟩ else 0

theorem gen_aeval_dropSV {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (k : Fin n) :
    MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F) (gen n m q α β γ k) =
      ksGen n m q α β k := by
  have he : (dropSV : Fin 6 → MvPolynomial (Fin 4) F) ∘
      Fin.castLE (by norm_num : 4 ≤ 6) = X := by
    funext i
    change (if h : (i : ℕ) < 4 then X ⟨i.val, h⟩ else 0) = X i
    rw [dif_pos i.isLt]
  have h4 : (dropSV (F := F) 4 : MvPolynomial (Fin 4) F) = 0 := rfl
  unfold gen
  rw [map_add, MvPolynomial.aeval_rename, he, MvPolynomial.aeval_X_left_apply]
  simp only [svGen, map_mul, MvPolynomial.aeval_X, h4, mul_zero, add_zero]

theorem bind_gen_ne_zero_of_bind_ksGen_ne_zero {F : Type*} [Field F] (n m q : ℕ)
    (α : Fin m → F) (β γ : Fin n → F) (f : MvPolynomial (Fin n) F)
    (hf : bind₁ (ksGen n m q α β) f ≠ 0) :
    bind₁ (gen n m q α β γ) f ≠ 0 := by
  intro hz
  apply hf
  have hv := congrArg (MvPolynomial.aeval (dropSV : Fin 6 → MvPolynomial (Fin 4) F)) hz
  rw [map_zero, MvPolynomial.aeval_bind₁] at hv
  simpa only [gen_aeval_dropSV, MvPolynomial.bind₁] using hv

end SparseRatInterp

#print axioms SparseRatInterp.ksGen_aeval_line
#print axioms SparseRatInterp.gen_aeval_dropSV
#print axioms SparseRatInterp.bind_gen_ne_zero_of_bind_ksGen_ne_zero

end

section -- SparsePowerProbe


open MvPolynomial
open scoped BigOperators

namespace SparseRatInterp

/-- A monomial goes to its ordinary weighted degree under a power substitution. -/
theorem monomial_aeval_power {F : Type*} [Field F] {n : ℕ} (w : Fin n → ℕ)
    (a : Fin n →₀ ℕ) (c : F) :
    MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) (monomial a c) =
      Polynomial.C c * Polynomial.X ^ (∑ k : Fin n, a k * w k) := by
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k _
  rw [← pow_mul, Nat.mul_comm]

/-- Separating the exponents of one support suffices to detect that polynomial. -/
theorem power_probe_ne_zero {F : Type*} [Field F] {n : ℕ} (w : Fin n → ℕ)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0)
    (hsep : Set.InjOn (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * w k)
      (f.support : Set (Fin n →₀ ℕ))) :
    MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) f ≠ 0 := by
  classical
  let e (a : Fin n →₀ ℕ) := ∑ k : Fin n, a k * w k
  let P := MvPolynomial.aeval (fun k => (Polynomial.X : Polynomial F) ^ w k) f
  have hP : P = ∑ a ∈ f.support, Polynomial.C (f.coeff a) * Polynomial.X ^ e a := by
    unfold P
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => monomial_aeval_power w a (f.coeff a)
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hf
  have hcoeff : P.coeff (e a) = f.coeff a := by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro b hb hba
      have hab : e a ≠ e b := fun h => hba ((hsep ha hb h).symm)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hab]
    · exact fun h => (h ha).elim
  intro hz
  have hzero : P = 0 := hz
  exact (MvPolynomial.mem_support_iff.mp ha) (by simpa only [hzero, Polynomial.coeff_zero] using hcoeff.symm)

theorem bind_ksGen_ne_zero_of_separating_line {F : Type*} [Field F] {n m q : ℕ}
    (α : Fin m → F) (β : Fin n → F) (hα : Function.Injective α)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (j : Fin m)
    (hsep : Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * (((j : ℕ) + 1) ^ ((k : ℕ) + 1) % q))
      (f.support : Set (Fin n →₀ ℕ))) :
    bind₁ (ksGen n m q α β) f ≠ 0 := by
  intro hz
  have hv := congrArg (MvPolynomial.aeval (ksLine α j)) hz
  rw [map_zero, MvPolynomial.aeval_bind₁] at hv
  simp only [ksGen_aeval_line n m q α β hα j] at hv
  exact power_probe_ne_zero _ f hf hsep hv

end SparseRatInterp

#print axioms SparseRatInterp.monomial_aeval_power
#print axioms SparseRatInterp.power_probe_ne_zero
#print axioms SparseRatInterp.bind_ksGen_ne_zero_of_separating_line

end

section -- SparseSeparator


set_option autoImplicit false

open scoped BigOperators

namespace SparseRatInterp

private noncomputable def exponentDifference {n : ℕ} (q : ℕ) (a b : Fin n →₀ ℕ) :
    Polynomial (ZMod q) :=
  ∑ k : Fin n, Polynomial.monomial (k.val + 1) ((a k : ZMod q) - (b k : ZMod q))

private theorem exponentDifference_ne_zero {n q : ℕ} {a b : Fin n →₀ ℕ}
    (ha : ∀ k, a k < q) (hb : ∀ k, b k < q) (hab : a ≠ b) :
    exponentDifference q a b ≠ 0 := by
  classical
  intro h
  apply hab
  ext k
  have hc : (exponentDifference q a b).coeff (k.val + 1) =
      (a k : ZMod q) - (b k : ZMod q) := by
    rw [exponentDifference, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k, Polynomial.coeff_monomial_same]
    · intro j _ hj
      apply Polynomial.coeff_monomial_of_ne
      intro he
      exact hj (Fin.ext (by omega))
    · simp
  rw [h, Polynomial.coeff_zero] at hc
  have hz : (a k : ZMod q) = (b k : ZMod q) := sub_eq_zero.mp hc.symm
  exact (ZMod.val_natCast_of_lt (ha k)).symm.trans
    ((congrArg ZMod.val hz).trans (ZMod.val_natCast_of_lt (hb k)))

private theorem exponentDifference_natDegree_le {n q : ℕ} (a b : Fin n →₀ ℕ) :
    (exponentDifference q a b).natDegree ≤ n := by
  classical
  unfold exponentDifference
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact Polynomial.natDegree_monomial_le _ |>.trans (Nat.succ_le_of_lt k.isLt)

private theorem exponentDifference_eval_of_collision {n m q : ℕ} (a b : Fin n →₀ ℕ)
    (j : Fin m)
    (h : (∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)) =
      ∑ k : Fin n, b k * ((j.val + 1) ^ (k.val + 1) % q)) :
    (exponentDifference q a b).eval ((j.val + 1 : ℕ) : ZMod q) = 0 := by
  have hz := congrArg (fun c : ℕ => (c : ZMod q)) h
  push_cast at hz
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hz
  simp only [exponentDifference, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Nat.cast_add, Nat.cast_one, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact hz

/-- The ordered distinct pairs exclude a diagonal pair, so the union of their collision sets
contains fewer than `n * A.card ^ 2` evaluation indices. -/
theorem exists_ks_exponent_injOn_of_card {n m q : ℕ} (A : Finset (Fin n →₀ ℕ))
    (hA : A.Nonempty) (hn : 0 < n) (hcount : n * A.card ^ 2 ≤ m) (hmq : m ≤ q)
    (hq : q.Prime) (hdigits : ∀ a ∈ A, ∀ k, a k < q) :
    ∃ j : Fin m, Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑A : Set (Fin n →₀ ℕ)) := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  let x : Fin m ↪ ZMod q := ⟨fun j => ((j.val + 1 : ℕ) : ZMod q), by
    intro i j h
    apply Fin.ext
    change ((i.val + 1 : ℕ) : ZMod q) = ((j.val + 1 : ℕ) : ZMod q) at h
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    have hi : i.val + 1 ≤ q := i.isLt.trans_le hmq
    have hj : j.val + 1 ≤ q := j.isLt.trans_le hmq
    rcases hi.lt_or_eq with hi | hi <;> rcases hj.lt_or_eq with hj | hj
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      omega
    · rw [Nat.mod_eq_of_lt hi, hj, Nat.mod_self] at hmod
      omega
    · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt hj] at hmod
      omega
    · omega⟩
  let wt (j : Fin m) (a : Fin n →₀ ℕ) : ℕ :=
    ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q)
  let pairs := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let bad (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : Finset (Fin m) :=
    Finset.univ.filter (fun j => wt j p.1 = wt j p.2)
  have hbad : ∀ p ∈ pairs, (bad p).card ≤ n := by
    intro p hp
    have hpair := Finset.mem_filter.mp hp
    have hmem := Finset.mem_product.mp hpair.1
    let P := exponentDifference q p.1 p.2
    have hP : P ≠ 0 := exponentDifference_ne_zero
      (hdigits _ hmem.1) (hdigits _ hmem.2) hpair.2
    have hmap : ((bad p).map x).card ≤ P.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hy)
      apply (Polynomial.mem_roots hP).mpr
      exact exponentDifference_eval_of_collision p.1 p.2 j (Finset.mem_filter.mp hj).2
    rw [Finset.card_map] at hmap
    exact hmap.trans (exponentDifference_natDegree_le p.1 p.2)
  have hpairs : pairs.card < A.card ^ 2 := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    obtain ⟨a, ha⟩ := hA
    intro he
    have hmem : (a, a) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨ha, ha⟩
    rw [← he] at hmem
    exact (Finset.mem_filter.mp hmem).2 rfl
  have htotal : (pairs.biUnion bad).card < (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    calc
      (pairs.biUnion bad).card ≤ pairs.card * n :=
        Finset.card_biUnion_le_card_mul _ _ _ hbad
      _ < A.card ^ 2 * n := Nat.mul_lt_mul_of_pos_right hpairs hn
      _ ≤ m := by simpa only [Nat.mul_comm] using hcount
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨j, ?_⟩
  intro a ha b hb he
  by_contra hab
  apply hj
  exact Finset.mem_biUnion.mpr ⟨(a, b),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩⟩

#print axioms exists_ks_exponent_injOn_of_card

end SparseRatInterp

end

section -- SparseSeparatorInP


set_option autoImplicit false

open scoped BigOperators

namespace SparseRatInterp

/-- A nonzero sparse polynomial admits a KS index whose integer weights distinguish
its support. The prime can be any prime at least the number of indices. -/
theorem exists_ks_exponent_injOn {F : Type*} [CommSemiring F] {n s d q : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hp : InP s d f)
    (hm : 0 < ksM n s d) (hq : q.Prime) (hmq : ksM n s d ≤ q) :
    ∃ j : Fin (ksM n s d), Set.InjOn
      (fun a : Fin n →₀ ℕ => ∑ k : Fin n, a k * ((j.val + 1) ^ (k.val + 1) % q))
      (↑f.support : Set (Fin n →₀ ℕ)) := by
  have hprod : 0 < n * d * s := by
    by_contra! h
    have hz : n * d * s = 0 := Nat.eq_zero_of_le_zero h
    simp [ksM, hz] at hm
  have hnd : 0 < n * d := Nat.pos_of_mul_pos_right hprod
  have hs : 0 < s := Nat.pos_of_mul_pos_left hprod
  have hn : 0 < n := Nat.pos_of_mul_pos_right hnd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hnd
  have hnd_ge_n : n ≤ n * d := Nat.le_mul_of_pos_right n hd
  have hnd_ge_d : d ≤ n * d := Nat.le_mul_of_pos_left d hn
  have hN : n * d ≤ n * d * s := Nat.le_mul_of_pos_right _ hs
  have hd_le : d ≤ n * d * s := hnd_ge_d.trans hN
  have hdq : d < q := by
    by_cases hd1 : d = 1
    · simpa [hd1] using hq.one_lt
    · have hdsq : d * d ≤ ksM n s d := by
        simpa only [ksM, pow_two] using Nat.mul_le_mul hd_le hd_le
      have hdlt : d < d * d := by
        have h := Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) hd
        simpa using h
      exact hdlt.trans_le (hdsq.trans hmq)
  have hsparse : f.support.card ≤ s := hp.1
  have hn2 : n ≤ (n * d) ^ 2 := by
    rw [pow_two]
    exact hnd_ge_n.trans (Nat.le_mul_of_pos_right _ hnd)
  have hcount : n * f.support.card ^ 2 ≤ ksM n s d := by
    calc
      n * f.support.card ^ 2 ≤ (n * d) ^ 2 * s ^ 2 := by gcongr
      _ = ksM n s d := by simp only [ksM, mul_pow]
  apply exists_ks_exponent_injOn_of_card f.support (MvPolynomial.support_nonempty.mpr hf)
    hn hcount hmq hq
  intro a ha k
  exact ((MvPolynomial.le_degreeOf_of_mem_support k ha).trans (hp.2 k)).trans_lt hdq

#print axioms exists_ks_exponent_injOn

end SparseRatInterp

end

section -- SparseKSMain


namespace SparseRatInterp

open MvPolynomial

/-- The KS substitution detects each nonzero sparse polynomial by one
monomial-separating power line selected from the original seed grid. -/
theorem ks_hit {F : Type*} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hm : 0 < ksM n s d) (hmq : ksM n s d ≤ q)
    (α : Fin (ksM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (g : MvPolynomial (Fin n) F) (hg : g ≠ 0) (hp : InP s d g) :
    bind₁ (ksGen n (ksM n s d) q α β) g ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ks_exponent_injOn hg hp hm hq hmq
  exact bind_ksGen_ne_zero_of_separating_line α β hα g hg j hj

end SparseRatInterp

#print axioms SparseRatInterp.ks_hit

end

section -- SparseParamHit


set_option autoImplicit false

namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

/-- The prime-range hypothesis forces positive input degree because the seed
grid is empty when the degree bound is zero. -/
theorem paramM_pos_degree (n s d q : ℕ) (hq : q.Prime)
    (hq2 : q ≤ 2 * paramM n s d) : 0 < d := by
  by_contra! hd
  have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
  have hq0 : q ≤ 0 := by simpa [paramM, hd0] using hq2
  exact (Nat.not_lt_of_ge hq0) hq.pos

/-- A minor of order at most twice the input individual-degree bound stays
inside the sparse class of the fixed seed grid in equation (4). -/
theorem hitmap {F : Type} [Field F] (n s d q : ℕ) (hq : q.Prime)
    (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    {r : ℕ} (hr : r ≤ 2 * d) (Φ : MvPolynomial (Fin n) F) (hΦ : Φ ≠ 0)
    (hSparse : IsSparse (s ^ r) Φ) (hDeg : IndDegLE (r * d) Φ) :
    aeval (ksGen n (paramM n s d) q α β) Φ ≠ 0 := by
  have hd := paramM_pos_degree n s d q hq hq2
  have hm : 0 < paramM n s d := by
    have hqpos := hq.pos
    omega
  have hs : 0 < s := by
    by_contra! h
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero h
    have hExp : 2 * d ≠ 0 := by omega
    simp [paramM, hs0, zero_pow hExp] at hm
  have hSparse' : IsSparse (s ^ (2 * d)) Φ :=
    hSparse.trans (Nat.pow_le_pow_right hs hr)
  have hDegreeBound : r * d ≤ 2 * d ^ 2 := by
    calc
      r * d ≤ (2 * d) * d := Nat.mul_le_mul_right d hr
      _ = 2 * d ^ 2 := by ring
  have hP : InP (s ^ (2 * d)) (2 * d ^ 2) Φ :=
    ⟨hSparse', fun i => (hDeg i).trans hDegreeBound⟩
  exact ks_hit n (s ^ (2 * d)) (2 * d ^ 2) q hq hm hmq α β hα Φ hΦ hP

/-- The same fixed grid detects the nonzero sparse leading coefficients of
the input polynomials. -/
theorem hitmap_inP {F : Type} [Field F] (n s d q : ℕ) (hq : q.Prime)
    (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (f : MvPolynomial (Fin n) F) (hf : f ≠ 0) (hP : InP s d f) :
    aeval (ksGen n (paramM n s d) q α β) f ≠ 0 := by
  have hd := paramM_pos_degree n s d q hq hq2
  exact hitmap n s d q hq hmq hq2 α β hα (r := 1) (by omega) f hf
    (by simpa only [pow_one] using hP.1) (by simpa only [one_mul] using hP.2)

end SparseRatInterp

#print axioms SparseRatInterp.hitmap
#print axioms SparseRatInterp.hitmap_inP

end

section -- SylvGcd


open Polynomial
open scoped Polynomial

namespace SylvGcd

variable {K : Type*} [Field K]

private lemma mul_mem_degreeLT_iff (a t : K[X]) (ha : a ≠ 0) (k : ℕ) :
    a * t ∈ degreeLT K (a.natDegree + k) ↔ t ∈ degreeLT K k := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero ha ht),
      ← natDegree_lt_iff_degree_lt ht,
      natDegree_mul ha ht, Nat.add_lt_add_iff_left]

open Classical in
/-- The nullity of the Sylvester matrix of two nonzero polynomials is the degree of
their gcd. The size and the two blocks use the actual degrees of the input polynomials. -/
theorem natDegree_gcd_eq_sub_rank (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (EuclideanDomain.gcd p q).natDegree =
      p.natDegree + q.natDegree - (Polynomial.sylvester p q p.natDegree q.natDegree).rank := by
  classical
  let d := EuclideanDomain.gcd p q
  obtain ⟨a, ha⟩ : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b, hb⟩ : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hd : d ≠ 0 := fun h => hp (by simp [ha, h])
  have ha0 : a ≠ 0 := fun h => hp (by simp [ha, h])
  have hb0 : b ≠ 0 := fun h => hq (by simp [hb, h])
  have hda : p.natDegree = a.natDegree + d.natDegree := by
    rw [ha, mul_comm, natDegree_mul ha0 hd]
  have hdb : q.natDegree = b.natDegree + d.natDegree := by
    rw [hb, mul_comm, natDegree_mul hb0 hd]
  have hcop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hd
    rw [mul_add]
    calc
      d * (EuclideanDomain.gcdA p q * a) + d * (EuclideanDomain.gcdB p q * b) =
          p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by
            rw [ha, hb]
            ring
      _ = d * 1 := by simpa [d] using (EuclideanDomain.gcd_eq_gcd_ab p q).symm
  let S := Polynomial.sylvesterMap p q le_rfl le_rfl
  let T : degreeLT K d.natDegree →ₗ[K] degreeLT K p.natDegree × degreeLT K q.natDegree :=
    { toFun := fun t ↦
        (⟨a * t, by
            rw [hda]
            exact (mul_mem_degreeLT_iff a t ha0 d.natDegree).mpr t.property⟩,
          ⟨-(b * t), by
            rw [hdb]
            exact (degreeLT K _).neg_mem ((mul_mem_degreeLT_iff b t hb0 d.natDegree).mpr t.property)⟩)
      map_add' := by
        intro x y
        apply Prod.ext <;> apply Subtype.ext <;> change _ = _
        · change a * ((x : K[X]) + y) = a * (x : K[X]) + a * (y : K[X])
          rw [mul_add]
        · change -(b * ((x : K[X]) + y)) = -(b * (x : K[X])) + -(b * (y : K[X]))
          rw [mul_add, neg_add]
      map_smul' := by
        intro c x
        apply Prod.ext <;> apply Subtype.ext <;> change _ = _
        · simp [Algebra.smul_def]
          ring
        · simp [Algebra.smul_def]
          ring }
  have hT : ∀ t, T t ∈ LinearMap.ker S := by
    intro t
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change p * -(b * (t : K[X])) + q * (a * (t : K[X])) = 0
    rw [ha, hb]
    ring
  let U := T.codRestrict (LinearMap.ker S) hT
  have hUinj : Function.Injective U := by
    intro x y h
    apply Subtype.ext
    apply mul_left_cancel₀ ha0
    exact congrArg (fun z : LinearMap.ker S => (z.val.1 : K[X])) h
  have cancelGcd (x y : K[X]) (h : p * y + q * x = 0) : a * y + b * x = 0 := by
    rw [ha, hb, mul_assoc, mul_assoc, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  have hUsurj : Function.Surjective U := by
    rintro ⟨⟨x, y⟩, hxy⟩
    have hc : p * (y : K[X]) + q * (x : K[X]) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hxy)
    have he : a * (y : K[X]) + b * (x : K[X]) = 0 := cancelGcd x y hc
    have hdvd : a ∣ (x : K[X]) := hcop.dvd_of_dvd_mul_left (by
      rw [eq_neg_of_add_eq_zero_right he, ← mul_neg]
      exact dvd_mul_right a (-(y : K[X])))
    obtain ⟨t, ht⟩ := hdvd
    have htdeg : t ∈ degreeLT K d.natDegree := (mul_mem_degreeLT_iff a t ha0 _).mp (by
      rw [← hda, ← ht]
      exact x.property)
    refine ⟨⟨t, htdeg⟩, Subtype.ext (Prod.ext (Subtype.ext ht.symm) (Subtype.ext ?_))⟩
    have hy : a * (y : K[X]) = a * -(b * t) := calc
      _ = -(b * (x : K[X])) := eq_neg_of_add_eq_zero_left he
      _ = _ := by rw [ht]; ring
    exact (mul_left_cancel₀ ha0 hy).symm
  let e := LinearEquiv.ofBijective U ⟨hUinj, hUsurj⟩
  have hk : Module.finrank K (LinearMap.ker S) = d.natDegree := by
    rw [← e.finrank_eq, Module.finrank_eq_card_basis (degreeLT.basis K _), Fintype.card_fin]
  have hr : (Polynomial.sylvester p q p.natDegree q.natDegree).rank =
      Module.finrank K (LinearMap.range S) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (degreeLT.basis K _) (degreeLT.basisProd K _ _),
      ← Polynomial.toMatrix_sylvesterMap' p q le_rfl le_rfl, degreeLT.basisProd,
      Matrix.toLin_toMatrix]
  have h := LinearMap.finrank_range_add_finrank_ker S
  rw [hk, ← hr, Module.finrank_eq_card_basis (degreeLT.basisProd K _ _), Fintype.card_fin] at h
  change d.natDegree = _
  omega

end SylvGcd

end

section -- SparseCorollary34


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

theorem corollary34_checked {F : Type} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α)
    (p p' : MvPolynomial (Fin n) F) (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hpP : InP s d p) (hpP' : InP s d p') (i : Fin n) :
    gcdDeg
        ((MvPolynomial.aeval (revGen n (paramM n s d) q α β i) p).map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))))
        ((MvPolynomial.aeval (revGen n (paramM n s d) q α β i) p').map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)))) =
      gcdDeg
        ((uniIn i p).map
          (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
        ((uniIn i p').map
          (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))) :=
  corollary34_core α β i p p' hp hp' hpP hpP'
    (fun r hr f hf hs hd => hitmap n s d q hq hmq hq2 α β hα hr f hf hs hd)
    (hitmap_inP n s d q hq hmq hq2 α β hα)
    (fun _ _ U V hu hv => SylvGcd.natDegree_gcd_eq_sub_rank U V hu hv)

end SparseRatInterp

end

namespace SparseRatInterp

theorem _root_.solution {F : Type} [Field F] (n s d q : ℕ)
    (hq : q.Prime) (hmq : paramM n s d ≤ q) (hq2 : q ≤ 2 * paramM n s d)
    (α : Fin (paramM n s d) → F) (β : Fin n → F)
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (p p' : MvPolynomial (Fin n) F) (hp : p ≠ 0) (hp' : p' ≠ 0)
    (hpP : InP s d p) (hpP' : InP s d p') (i : Fin n) :
    gcdDeg
        ((MvPolynomial.aeval (revGen n (paramM n s d) q α β i) p).map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F))))
        ((MvPolynomial.aeval (revGen n (paramM n s d) q α β i) p').map
          (algebraMap (MvPolynomial (Fin 4) F) (FractionRing (MvPolynomial (Fin 4) F)))) =
      gcdDeg
        ((uniIn i p).map
          (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))))
        ((uniIn i p').map
          (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))) := corollary34_checked n s d q hq hmq hq2 α β hα p p' hp hp' hpP hpP' i

end SparseRatInterp
