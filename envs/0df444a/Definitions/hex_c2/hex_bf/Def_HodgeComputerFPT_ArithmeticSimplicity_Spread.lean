-- Prove2me | Definitions.hex_c2.hex_bf.Def_HodgeComputerFPT_ArithmeticSimplicity_Spread
-- name    : HodgeComputerFPT_ArithmeticSimplicity_Spread
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:03:00.354508+00:00
-- url     : https://prove2.me/theorems/c2bfb7ad-c5fe-5b63-8a8a-24bfa47fb748
-- title:
--   HodgeComputer definitions: ArithmeticSimplicity Spread
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ArithmeticSimplicity_Spread` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptArithmeticSimplicity.lean

import Definitions.hex_04.hex_7e.Def_HodgeComputerFPT_ArithmeticSimplicity_Descent
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.RingTheory.FinitePresentation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false

noncomputable section

namespace FptArithmeticSimplicity

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame
open scoped BigOperators

section ArithmeticSpreading

open FirstOrder FirstOrder.Language FirstOrder.Ring

private def polynomialTerm {σ : Type*} [Finite σ] (p : MvPolynomial σ ℤ) :
    Language.ring.Term σ :=
  termOfFreeCommRing ((freeCommRingEquivMvPolynomialInt σ).symm p)

private theorem polynomialTerm_realize {σ K : Type*} [Finite σ]
    [CommRing K] [CompatibleRing K] (p : MvPolynomial σ ℤ) (v : σ → K) :
    (polynomialTerm p).realize v = eval₂Hom (Int.castRingHom K) v p := by
  rw [polynomialTerm, realize_termOfFreeCommRing]
  have h : (eval₂Hom (Int.castRingHom K) v).comp
      (freeCommRingEquivMvPolynomialInt σ).toRingHom = FreeCommRing.lift v := by
    apply FreeCommRing.hom_ext
    intro i
    simp [freeCommRingEquivMvPolynomialInt]
  rw [← h, RingHom.comp_apply]
  exact congrArg (eval₂Hom (Int.castRingHom K) v)
    ((freeCommRingEquivMvPolynomialInt σ).apply_symm_apply p)

private def systemFormula {σ ι κ : Type*} [Finite σ] [Finite ι] [Finite κ]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) : Language.ring.Formula σ :=
  Formula.iInf (fun i => (polynomialTerm (E i)).equal 0) ⊓
    Formula.iInf (fun j => ((polynomialTerm (N j)).equal 0).not)

private theorem systemFormula_realize {σ ι κ K : Type*} [Finite σ] [Finite ι] [Finite κ]
    [CommRing K] [CompatibleRing K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) (v : σ → K) :
    (systemFormula E N).Realize v ↔
      (∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0) ∧
      (∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) := by
  simp only [systemFormula, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_equal, Formula.realize_not, polynomialTerm_realize, realize_zero]

private def systemSentence {σ ι κ : Type*} [Finite σ] [Finite ι] [Finite κ]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) : Language.ring.Sentence :=
  Formula.iExs σ ((systemFormula E N).relabel Sum.inr)

private theorem systemSentence_realize {σ ι κ K : Type*} [Finite σ] [Finite ι] [Finite κ]
    [CommRing K] [CompatibleRing K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ) :
    K ⊨ systemSentence E N ↔ ∃ v : σ → K,
      (∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0) ∧
      (∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) := by
  simp only [systemSentence, Sentence.Realize, Formula.realize_iExs,
    Formula.realize_relabel, Sum.elim_comp_inr, systemFormula_realize]

theorem polynomial_system_spreads {σ ι κ K : Type*} [Finite σ] [Finite ι] [Finite κ]
    [Field K] [CharZero K]
    (E : ι → MvPolynomial σ ℤ) (N : κ → MvPolynomial σ ℤ)
    (v : σ → K) (hE : ∀ i, eval₂Hom (Int.castRingHom K) v (E i) = 0)
    (hN : ∀ j, eval₂Hom (Int.castRingHom K) v (N j) ≠ 0) :
    ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
      ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
        ∃ w : σ → L,
          (∀ i, eval₂Hom (Int.castRingHom L) w (E i) = 0) ∧
          (∀ j, eval₂Hom (Int.castRingHom L) w (N j) ≠ 0) := by
  classical
  let Kbar := AlgebraicClosure K
  let f : K →+* Kbar := algebraMap K Kbar
  let v' : σ → Kbar := fun i => f (v i)
  have heval : eval₂Hom (Int.castRingHom Kbar) v' = f.comp (eval₂Hom (Int.castRingHom K) v) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro i; simp [v']
  have hE' : ∀ i, eval₂Hom (Int.castRingHom Kbar) v' (E i) = 0 := fun i => by
    rw [heval, RingHom.comp_apply, hE i, map_zero]
  have hN' : ∀ j, eval₂Hom (Int.castRingHom Kbar) v' (N j) ≠ 0 := fun j hj => by
    rw [heval, RingHom.comp_apply] at hj
    exact hN j (f.injective (hj.trans (map_zero f).symm))
  let _ := compatibleRingOfRing Kbar
  have hzero : Theory.ACF 0 ⊨ᵇ systemSentence E N :=
    (Field.ACF_isComplete (p := 0) (Or.inr rfl)).realize_sentence_iff
      (systemSentence E N) Kbar |>.mp ((systemSentence_realize E N).mpr ⟨v', hE', hN'⟩)
  let hbad := Field.finite_ACF_prime_not_realize_of_ACF_zero_realize (systemSentence E N) hzero
  refine ⟨hbad.toFinset, fun p hp L _ _ _ => ?_⟩
  let _ := compatibleRingOfRing L
  have hprime : Theory.ACF (p : ℕ) ⊨ᵇ systemSentence E N := by
    by_contra hn
    exact hp (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hn)
  exact (systemSentence_realize E N).mp (hprime.realize_sentence L)

theorem exists_rank_witness {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (M : Matrix m n K) :
    ∃ (rows : Fin M.rank → m) (columns : Fin M.rank → n) (Q : Matrix (Fin M.rank) n K),
      (M.submatrix rows columns).det ≠ 0 ∧ M = (M.submatrix id columns) * Q := by
  classical
  have hb := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [← M.rank_eq_finrank_span_cols] at hb
  obtain ⟨b, hb, hspan, _⟩ := hb
  choose columns hcolumns using hb
  let P : Matrix m (Fin M.rank) K := M.submatrix id columns
  have hcol : P.col = b := funext hcolumns
  have hP : P.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, hcol, hspan, ← M.rank_eq_finrank_span_cols]
  have hrange : LinearMap.range P.mulVecLin = Submodule.span K (Set.range M.col) := by
    rw [Matrix.range_mulVecLin, hcol, hspan]
  have hc (j : n) : ∃ c : Fin M.rank → K, P.mulVec c = M.col j := by
    change ∃ c : Fin M.rank → K, P.mulVecLin c = M.col j
    apply LinearMap.mem_range.mp
    rw [hrange]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose c hc using hc
  let Q : Matrix (Fin M.rank) n K := fun i j => c j i
  have hQ : M = P * Q := by
    ext i j
    exact (congrFun (hc j) i).symm
  have hd : Module.finrank K (Submodule.span K (Set.range P.row)) = M.rank :=
    P.rank_eq_finrank_span_row.symm.trans hP
  have hr := Submodule.exists_fun_fin_finrank_span_eq K (Set.range P.row)
  rw [hd] at hr
  obtain ⟨b', hb', _, hli'⟩ := hr
  choose rows hrows using hb'
  have hdet : (P.submatrix rows id).det ≠ 0 := by
    intro h0
    have he : (P.submatrix rows id).row = b' := funext hrows
    rw [← Matrix.det_transpose] at h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv_ne
    ext i
    have hlin := Fintype.linearIndependent_iff.mp (he ▸ hli') v
    apply hlin
    ext j
    have hj := congrFun hv0 j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hj
  exact ⟨rows, columns, Q, hdet, hQ⟩

theorem rank_map_of_witness {A L m n : Type*} [CommRing A] [Field L] [Fintype m] [Fintype n]
    (M : Matrix m n A) (r : ℕ) (rows : Fin r → m) (columns : Fin r → n)
    (Q : Matrix (Fin r) n A) (hQ : M = (M.submatrix id columns) * Q)
    (ρ : A →+* L) (hdet : ρ (M.submatrix rows columns).det ≠ 0) :
    (M.map ρ).rank = r := by
  classical
  have hminor : ((M.map ρ).submatrix rows columns).det ≠ 0 := by
    have hd : ((M.map ρ).submatrix rows columns).det = ρ (M.submatrix rows columns).det :=
      (ρ.map_det (M.submatrix rows columns)).symm
    rw [hd]
    exact hdet
  have hlower : r ≤ (M.map ρ).rank := by
    have he : ((M.map ρ).submatrix rows columns).rank = r := by
      simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hminor
    rw [← he]
    exact Matrix.rank_submatrix_le _ _ _
  have hf : M.map ρ = ((M.map ρ).submatrix id columns) * Q.map ρ := by
    have hsub : (M.submatrix id columns).map ρ = (M.map ρ).submatrix id columns := rfl
    rw [← hsub, ← Matrix.map_mul, ← hQ]
  have hupper : (M.map ρ).rank ≤ r := by
    calc
      _ = (((M.map ρ).submatrix id columns) * Q.map ρ).rank := congrArg Matrix.rank hf
      _ ≤ ((M.map ρ).submatrix id columns).rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := by simpa only [Fintype.card_fin] using
        (((M.map ρ).submatrix id columns).rank_le_card_width)
  exact le_antisymm hupper hlower

theorem finite_type_spreads {A K : Type*} [CommRing A] [Algebra ℤ A]
    [Algebra.FiniteType ℤ A] [Field K] [CharZero K]
    (point : A →+* K) (s : Finset A) (hs : ∀ a ∈ s, point a ≠ 0) :
    ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
      ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
        ∃ ρ : A →+* L, ∀ a ∈ s, ρ a ≠ 0 := by
  classical
  have : Algebra.FinitePresentation ℤ A :=
    (Algebra.FinitePresentation.of_finiteType (R := ℤ) (A := A)).mp inferInstance
  obtain ⟨n, f, hf, hker⟩ := Algebra.FinitePresentation.out (R := ℤ) (A := A)
  obtain ⟨m, rel, hrel⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hker
  choose lifts hlifts using fun a : s => hf (a : A)
  let v : Fin n → K := fun i => point (f (X i))
  have heval : eval₂Hom (Int.castRingHom K) v = point.comp f.toRingHom := by
    ext i <;> simp [v]
  have hE (i : Fin m) : eval₂Hom (Int.castRingHom K) v (rel i) = 0 := by
    rw [heval, RingHom.comp_apply]
    have hi : rel i ∈ RingHom.ker f.toRingHom := by rw [← hrel]; exact Ideal.subset_span ⟨i, rfl⟩
    change f (rel i) = 0 at hi
    change point (f (rel i)) = 0
    rw [hi, map_zero]
  have hN (a : s) : eval₂Hom (Int.castRingHom K) v (lifts a) ≠ 0 := by
    rw [heval, RingHom.comp_apply]
    change point (f (lifts a)) ≠ 0
    rw [hlifts]
    exact hs a.val a.property
  obtain ⟨bad, hbad⟩ := polynomial_system_spreads rel lifts v hE hN
  refine ⟨bad, fun p hp L _ _ _ => ?_⟩
  obtain ⟨w, hwE, hwN⟩ := hbad p hp L
  let ev : MvPolynomial (Fin n) ℤ →+* L := eval₂Hom (Int.castRingHom L) w
  have hfactor : RingHom.ker f.toRingHom ≤ RingHom.ker ev := by
    rw [← hrel]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hwE i
  let e := f.toRingHom.quotientKerEquivOfSurjective hf
  let ρ : A →+* L := (Ideal.Quotient.lift _ ev (fun q hq => hfactor hq)).comp e.symm.toRingHom
  have hρ (q : MvPolynomial (Fin n) ℤ) : ρ (f q) = ev q := by
    change (Ideal.Quotient.lift _ ev (fun q hq => hfactor hq)) (e.symm (f q)) = ev q
    rw [show e.symm (f q) = Ideal.Quotient.mk _ q from
      RingHom.quotientKerEquivOfSurjective_symm_apply hf q]
    rfl
  refine ⟨ρ, fun a ha => ?_⟩
  change ρ (⟨a, ha⟩ : s).val ≠ 0
  rw [← hlifts ⟨a, ha⟩, hρ]
  exact hwN ⟨a, ha⟩

def coefficientModel {K : Type*} [Field K] (s : Finset K) : Subalgebra ℤ K :=
  Algebra.adjoin ℤ (s : Set K)

instance coefficientModel_finiteType {K : Type*} [Field K] (s : Finset K) :
    Algebra.FiniteType ℤ (coefficientModel s) :=
  Algebra.FiniteType.adjoin_of_finite s.finite_toSet

theorem finite_matrices_spread {K ι m n : Type*} [Field K] [CharZero K]
    [Fintype ι] [Fintype m] [Fintype n]
    (M : ι → Matrix m n K) (extra : Finset K) :
    ∃ S : Subalgebra ℤ K, Algebra.FiniteType ℤ S ∧
      (∀ x ∈ extra, x ∈ S) ∧
      ∃ P : ι → Matrix m n S,
        (∀ i, (P i).map S.val.toRingHom = M i) ∧
        ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
          ∀ (L : Type*) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
            ∃ ρ : S →+* L, ∀ i, ((P i).map ρ).rank = (M i).rank := by
  classical
  choose rows columns Q hdet hQ using fun i => exists_rank_witness (M i)
  let Index := (ι × m × n) ⊕ (Σ i : ι, Fin (M i).rank × n)
  let value : Index → K := fun x => match x with
    | Sum.inl (i, a, b) => M i a b
    | Sum.inr ⟨i, a, b⟩ => Q i a b
  let s : Finset K := extra ∪ Finset.univ.image value
  let S := coefficientModel s
  have hM (i : ι) (a : m) (b : n) : M i a b ∈ S :=
    Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Sum.inl (i, a, b), Finset.mem_univ _, rfl⟩))
  have hcoeff (i : ι) (a : Fin (M i).rank) (b : n) : Q i a b ∈ S :=
    Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨Sum.inr ⟨i, a, b⟩, Finset.mem_univ _, rfl⟩))
  let P : ι → Matrix m n S := fun i a b => ⟨M i a b, hM i a b⟩
  let Q' : ∀ i, Matrix (Fin (M i).rank) n S := fun i a b => ⟨Q i a b, hcoeff i a b⟩
  have hfactor (i : ι) : P i = ((P i).submatrix id (columns i)) * Q' i := by
    ext a b
    change (P i).map S.val.toRingHom a b =
      (((P i).submatrix id (columns i)) * Q' i).map S.val.toRingHom a b
    rw [Matrix.map_mul]
    exact congrArg (fun B : Matrix m n K => B a b) (hQ i)
  let δ : ι → S := fun i => ((P i).submatrix (rows i) (columns i)).det
  have hδ (i : ι) : S.val.toRingHom (δ i) ≠ 0 := by
    change S.val.toRingHom ((P i).submatrix (rows i) (columns i)).det ≠ 0
    rw [RingHom.map_det]
    exact hdet i
  let selected : Finset S := Finset.univ.image δ
  have hselected : ∀ a ∈ selected, S.val.toRingHom a ≠ 0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hδ i
  obtain ⟨bad, hbad⟩ := finite_type_spreads S.val.toRingHom selected hselected
  refine ⟨S, inferInstance, fun x hx => Algebra.subset_adjoin (Finset.mem_union_left _ hx),
    P, fun _ => rfl, bad, fun p hp L _ _ _ => ?_⟩
  obtain ⟨ρ, hρ⟩ := hbad p hp L
  refine ⟨ρ, fun i => ?_⟩
  exact rank_map_of_witness (P i) (M i).rank (rows i) (columns i) (Q' i) (hfactor i) ρ
    (hρ (δ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

section ParameterLocalization

variable {A B σ : Type*} [CommRing A] [CommRing B]

def parameterPartial [DecidableEq σ] (d : MvPolynomial σ A) (i : σ) :
    Derivation ℤ (Localization.Away d) (Localization.Away d) :=
  localizedDerivation (Submonoid.powers d) (pderivInt i)

@[simp] theorem parameterPartial_algebraMap [DecidableEq σ] (d : MvPolynomial σ A) (i : σ)
    (p : MvPolynomial σ A) :
    parameterPartial d i (algebraMap (MvPolynomial σ A) (Localization.Away d) p) =
      algebraMap (MvPolynomial σ A) (Localization.Away d) (pderiv i p) := by
  unfold parameterPartial
  rw [localizedDerivation_algebraMap, pderivInt_apply]

def coefficientOpenMap (θ : A →+* B) (d : MvPolynomial σ A) (e : MvPolynomial σ B)
    (h : MvPolynomial.map θ d = e) : Localization.Away d →+* Localization.Away e :=
  IsLocalization.Away.lift d
    (g := (algebraMap (MvPolynomial σ B) (Localization.Away e)).comp (MvPolynomial.map θ))
    (by
      change IsUnit (algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ d))
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit e)

@[simp] theorem coefficientOpenMap_algebraMap (θ : A →+* B) (d : MvPolynomial σ A)
    (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e) (p : MvPolynomial σ A) :
    coefficientOpenMap θ d e h (algebraMap (MvPolynomial σ A) (Localization.Away d) p) =
      algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ p) :=
  IsLocalization.Away.lift_eq d _ p

theorem coefficientOpenMap_injective (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e) :
    Function.Injective (coefficientOpenMap θ d e h) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)
    (coefficientOpenMap θ d e h)).mpr
  intro a b
  constructor
  · exact congrArg (coefficientOpenMap θ d e h)
  · intro hab
    rw [coefficientOpenMap_algebraMap, coefficientOpenMap_algebraMap] at hab
    obtain ⟨r, hr⟩ := IsLocalization.Away.exists_of_eq e hab
    apply (IsLocalization.eq_iff_exists (Submonoid.powers d) (Localization.Away d)).mpr
    refine ⟨⟨d ^ r, ⟨r, rfl⟩⟩, ?_⟩
    apply MvPolynomial.map_injective θ hθ
    simpa only [map_mul, map_pow, h] using hr

theorem coefficientOpenMap_partial [DecidableEq σ] (θ : A →+* B)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (i : σ) (z : Localization.Away d) :
    parameterPartial e i (coefficientOpenMap θ d e h z) =
      coefficientOpenMap θ d e h (parameterPartial d i z) := by
  apply derivation_commutes_of_algebraMap (Submonoid.powers d)
    (parameterPartial d i) (parameterPartial e i) (coefficientOpenMap θ d e h) _ z
  intro p
  rw [coefficientOpenMap_algebraMap, parameterPartial_algebraMap,
    parameterPartial_algebraMap, coefficientOpenMap_algebraMap, pderiv_map]

theorem coefficientOpenMap_fraction (θ : A →+* B) (d : MvPolynomial σ A)
    (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (p : MvPolynomial σ A) (r : ℕ) :
    coefficientOpenMap θ d e h
        (IsLocalization.mk' (Localization.Away d) p
          (⟨d ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers d)) *
        (algebraMap (MvPolynomial σ B) (Localization.Away e) e) ^ r =
      algebraMap (MvPolynomial σ B) (Localization.Away e) (MvPolynomial.map θ p) := by
  have hs := congrArg (coefficientOpenMap θ d e h)
    (IsLocalization.mk'_spec (Localization.Away d) p (⟨d ^ r, ⟨r, rfl⟩⟩ : Submonoid.powers d))
  simpa only [map_mul, coefficientOpenMap_algebraMap, map_pow, h] using hs

theorem connection_identity_descends [DecidableEq σ] {n s : Type*} [Fintype n] [Fintype s]
    (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (i : σ) (P : Matrix n s (Localization.Away d))
    (U : Matrix n n (Localization.Away d)) (V : Matrix s s (Localization.Away d))
    (hid : (P.map (coefficientOpenMap θ d e h)).map (parameterPartial e i) =
      P.map (coefficientOpenMap θ d e h) * V.map (coefficientOpenMap θ d e h) -
        U.map (coefficientOpenMap θ d e h) * P.map (coefficientOpenMap θ d e h)) :
    P.map (parameterPartial d i) = P * V - U * P := by
  classical
  ext a b
  apply coefficientOpenMap_injective θ hθ d e h
  have he := congrArg (fun M : Matrix n s (Localization.Away e) => M a b) hid
  change parameterPartial e i (coefficientOpenMap θ d e h (P a b)) =
    (∑ j, coefficientOpenMap θ d e h (P a j) * coefficientOpenMap θ d e h (V j b)) -
      (∑ j, coefficientOpenMap θ d e h (U a j) * coefficientOpenMap θ d e h (P j b)) at he
  simpa only [coefficientOpenMap_partial, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
    map_sub, map_sum, map_mul] using he

theorem connection_identity_map [DecidableEq σ] {n s : Type*} [Fintype n] [Fintype s]
    (θ : A →+* B) (d : MvPolynomial σ A) (e : MvPolynomial σ B)
    (h : MvPolynomial.map θ d = e) (i : σ) (P : Matrix n s (Localization.Away d))
    (U : Matrix n n (Localization.Away d)) (V : Matrix s s (Localization.Away d))
    (hid : P.map (parameterPartial d i) = P * V - U * P) :
    (P.map (coefficientOpenMap θ d e h)).map (parameterPartial e i) =
      P.map (coefficientOpenMap θ d e h) * V.map (coefficientOpenMap θ d e h) -
        U.map (coefficientOpenMap θ d e h) * P.map (coefficientOpenMap θ d e h) := by
  classical
  ext a b
  have he := congrArg (fun M : Matrix n s (Localization.Away d) =>
    coefficientOpenMap θ d e h (M a b)) hid
  simpa only [coefficientOpenMap_partial, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
    map_sub, map_sum, map_mul] using he

def integerEvaluation (A : Type*) [CommRing A] (t : σ → ℤ) : MvPolynomial σ A →+* A :=
  eval (fun i => (t i : A))

theorem integerEvaluation_map (θ : A →+* B) (t : σ → ℤ) (p : MvPolynomial σ A) :
    integerEvaluation B t (MvPolynomial.map θ p) = θ (integerEvaluation A t p) := by
  have hc : (⇑θ ∘ fun i => (t i : A)) = (fun i => (t i : B)) := funext fun i => by simp
  rw [integerEvaluation, integerEvaluation, ← hc, ← MvPolynomial.map_eval]

def localizedIntegerEvaluation (d : MvPolynomial σ A) (t : σ → ℤ)
    (hd : integerEvaluation A t d = 1) : Localization.Away d →+* A :=
  IsLocalization.Away.lift d (g := integerEvaluation A t) (by rw [hd]; exact isUnit_one)

@[simp] theorem localizedIntegerEvaluation_algebraMap (d : MvPolynomial σ A) (t : σ → ℤ)
    (hd : integerEvaluation A t d = 1) (p : MvPolynomial σ A) :
    localizedIntegerEvaluation d t hd
      (algebraMap (MvPolynomial σ A) (Localization.Away d) p) = integerEvaluation A t p :=
  IsLocalization.Away.lift_eq d _ p

theorem integerEvaluation_eq_one_of_map (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (he : integerEvaluation B t e = 1) : integerEvaluation A t d = 1 := by
  apply hθ
  rw [← integerEvaluation_map θ t d, h, he, map_one]

theorem coefficientOpenMap_integerEvaluation (θ : A →+* B)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (hd : integerEvaluation A t d = 1) (he : integerEvaluation B t e = 1)
    (z : Localization.Away d) :
    localizedIntegerEvaluation e t he (coefficientOpenMap θ d e h z) =
      θ (localizedIntegerEvaluation d t hd z) := by
  have hhom : (localizedIntegerEvaluation e t he).comp (coefficientOpenMap θ d e h) =
      θ.comp (localizedIntegerEvaluation d t hd) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro p
    change localizedIntegerEvaluation e t he
      (coefficientOpenMap θ d e h (algebraMap (MvPolynomial σ A) (Localization.Away d) p)) =
        θ (localizedIntegerEvaluation d t hd
          (algebraMap (MvPolynomial σ A) (Localization.Away d) p))
    rw [coefficientOpenMap_algebraMap, localizedIntegerEvaluation_algebraMap,
      localizedIntegerEvaluation_algebraMap, integerEvaluation_map]
  exact RingHom.congr_fun hhom z

theorem integerEvaluation_matrix_identify {m n : Type*}
    (θ : A →+* B) (hθ : Function.Injective θ)
    (d : MvPolynomial σ A) (e : MvPolynomial σ B) (h : MvPolynomial.map θ d = e)
    (t : σ → ℤ) (hd : integerEvaluation A t d = 1) (he : integerEvaluation B t e = 1)
    (P : Matrix m n (Localization.Away d)) (Q : Matrix m n A)
    (hq : Q.map θ = (P.map (coefficientOpenMap θ d e h)).map (localizedIntegerEvaluation e t he)) :
    P.map (localizedIntegerEvaluation d t hd) = Q := by
  ext a b
  apply hθ
  have hentry := congrArg (fun M : Matrix m n B => M a b) hq
  simp only [Matrix.map_apply] at hentry
  rw [coefficientOpenMap_integerEvaluation] at hentry
  change θ (localizedIntegerEvaluation d t hd (P a b)) = θ (Q a b)
  exact hentry.symm

def openEquation {A : Type*} [CommRing A] (d : MvPolynomial (Fin 44) A) :
    MvPolynomial (Fin 4) (Localization.Away d) :=
  MvPolynomial.map (algebraMap (MvPolynomial (Fin 44) A) (Localization.Away d)) (universalH A)

theorem openEquation_map (θ : A →+* B) (d : MvPolynomial (Fin 44) A)
    (e : MvPolynomial (Fin 44) B) (h : MvPolynomial.map θ d = e) :
    MvPolynomial.map (coefficientOpenMap θ d e h) (openEquation d) = openEquation e := by
  have he : (coefficientOpenMap θ d e h).comp
      (algebraMap (MvPolynomial (Fin 44) A) (Localization.Away d)) =
      (algebraMap (MvPolynomial (Fin 44) B) (Localization.Away e)).comp (MvPolynomial.map θ) := by
    apply RingHom.ext
    intro p
    exact coefficientOpenMap_algebraMap θ d e h p
  change MvPolynomial.map (coefficientOpenMap θ d e h)
    (MvPolynomial.map (algebraMap (MvPolynomial (Fin 44) A) (Localization.Away d)) (universalH A)) =
      MvPolynomial.map (algebraMap (MvPolynomial (Fin 44) B) (Localization.Away e)) (universalH B)
  rw [MvPolynomial.map_map, he, ← MvPolynomial.map_map, universalH_map_constants]

theorem openEquation_velocity (d : MvPolynomial (Fin 44) A) (e : Fin 44) :
    coefficientDerivation (parameterPartial d e) (openEquation d) =
      mon (Localization.Away d) (E44 e) := by
  classical
  simp only [openEquation, universalH, map_sum, map_monomial, coefficientDerivation_monomial,
    parameterPartial_algebraMap]
  rw [Finset.sum_eq_single e]
  · rw [pderiv_X_self, map_one]; rfl
  · intro j _ hje; rw [pderiv_X_of_ne hje, map_zero, map_zero]
  · simp

theorem open_frame_connection_map (θ : A →+* B) (d : MvPolynomial (Fin 44) A)
    (e : MvPolynomial (Fin 44) B) (h : MvPolynomial.map θ d = e) (a : Fin 44)
    (U : Matrix Label Label (Localization.Away d))
    (w : Label → RelationWitness (Localization.Away d))
    (hw : ∀ j, relationMap (openEquation d) (w j) =
      connectionDefect (parameterPartial d a) (openEquation d) U j) :
    ∀ v : Label → Localization.Away e,
      vectorRealize (openEquation e)
        (fun i => parameterPartial e a (v i) + (U.map (coefficientOpenMap θ d e h)).mulVec v i) =
      connection (parameterPartial e a) (openEquation e) (vectorRealize (openEquation e) v) := by
  rw [← openEquation_map θ d e h]
  exact frame_connection_map (coefficientOpenMap θ d e h)
    (parameterPartial d a) (parameterPartial e a) (coefficientOpenMap_partial θ d e h a)
    (openEquation d) U w hw

end ParameterLocalization

section OpenDataLift

variable {K σ ι : Type*} [Field K] [CharZero K] [Fintype ι]

def openDataConstants (d : MvPolynomial σ K) (x : ι → Localization.Away d) : Finset K := by
  classical
  exact d.coeffs ∪ Finset.univ.biUnion fun i => (IsLocalization.Away.sec d (x i)).1.coeffs

omit [CharZero K] in
theorem polynomial_lift (S : Subalgebra ℤ K) (p : MvPolynomial σ K)
    (h : ∀ c ∈ p.coeffs, c ∈ S) :
    ∃ q : MvPolynomial σ S, MvPolynomial.map S.val.toRingHom q = p := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

omit [CharZero K] in
theorem openData_lift (S : Subalgebra ℤ K) (d : MvPolynomial σ K)
    (x : ι → Localization.Away d) (h : ∀ c ∈ openDataConstants d x, c ∈ S) :
    ∃ (dS : MvPolynomial σ S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
      (y : ι → Localization.Away dS),
      ∀ i, coefficientOpenMap S.val.toRingHom dS d hdS (y i) = x i := by
  classical
  obtain ⟨dS, hdS⟩ := polynomial_lift S d (fun c hc => h c (Finset.mem_union_left _ hc))
  have hn (i : ι) : ∃ p : MvPolynomial σ S,
      MvPolynomial.map S.val.toRingHom p = (IsLocalization.Away.sec d (x i)).1 := by
    apply polynomial_lift
    intro c hc
    exact h c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))
  choose p hp using hn
  let y : ι → Localization.Away dS := fun i =>
    IsLocalization.mk' (Localization.Away dS) (p i)
      (⟨dS ^ (IsLocalization.Away.sec d (x i)).2, ⟨(IsLocalization.Away.sec d (x i)).2, rfl⟩⟩ :
        Submonoid.powers dS)
  refine ⟨dS, hdS, y, fun i => ?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit d).pow
    (IsLocalization.Away.sec d (x i)).2).mul_right_cancel
  calc
    _ = algebraMap (MvPolynomial σ K) (Localization.Away d)
        (MvPolynomial.map S.val.toRingHom (p i)) :=
      coefficientOpenMap_fraction S.val.toRingHom dS d hdS (p i) _
    _ = algebraMap (MvPolynomial σ K) (Localization.Away d)
        (IsLocalization.Away.sec d (x i)).1 := by rw [hp]
    _ = _ := by simpa only [map_pow] using (IsLocalization.Away.sec_spec d (x i)).symm

end OpenDataLift
end ArithmeticSpreading

end FptArithmeticSimplicity


