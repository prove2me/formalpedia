-- Prove2me | Definitions.hex_da.hex_a7.Def_ALMC_025
-- name    : ALMC_025
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:30:03.299796+00:00
-- url     : https://prove2.me/theorems/daa743b8-7f7a-5545-9b77-3f720b94a36c
-- title:
--   Almost-linear modular composition library, part 025
-- statement:
--   Part `ALMC_025` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.LinearLifting`, `Solutions.AL.TruncatedSeries`, `Solutions.AL.SourceCircuit`, `Solutions.M.AL3Source`, `Solutions.AL.ProductBasis`, `Solutions.AL.HenselQuotient`, `Solutions.AL.DeformedTargetCircuit`, `Solutions.M.AL3Targets`, `Solutions.PF.PolyAL3T`, `Solutions.AL.TruncatedHankel`, `Solutions.M.AL1Hankel`, `Solutions.M.AL1Moment`, `Solutions.AL.CoordinateChange`, `Solutions.AL.CoordinateCircuit`, `Solutions.AL.BasisChain`, `Solutions.AL.BasisChainDigits`, `Solutions.AL.BasisChainStep`, `Solutions.AL.BasisChainMoments`, `Solutions.AL.BasisChainIndices`, `Solutions.AL.BasisChainArray`, `Solutions.AL.BasisMomentSeed`, `Solutions.AL.BasisSeedTargets` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_021`, `Definitions.Def_ALMC_022`, `Definitions.Def_ALMC_023`, `Definitions.Def_ALMC_027`, `Definitions.Def_ALMC_028`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_53.hex_6d.Def_ALMC_021
import Definitions.hex_34.hex_3c.Def_ALMC_022
import Definitions.hex_7c.hex_88.Def_ALMC_023
import Definitions.hex_4d.hex_d0.Def_ALMC_027
import Definitions.hex_05.hex_36.Def_ALMC_028

section
namespace AlmostLinear
export DivisionFree.Lifting
  (isUnit_one_add_smul hensel_correction linear_solution_unique isUnit_add_smul)
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix
variable (R : Type*) [CommRing R]
abbrev Truncated (L : ℕ) := AdjoinRoot ((X : R[X]) ^ L)
namespace Truncated
noncomputable def parameter (L : ℕ) : Truncated R L := AdjoinRoot.root _
theorem parameter_pow (L : ℕ) : parameter R L ^ L = 0 := by
  rw [parameter, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
noncomputable def constantTerm (L : ℕ) (hL : 0 < L) : Truncated R L →+* R :=
  AdjoinRoot.lift (RingHom.id R) 0 (by simp [Nat.ne_of_gt hL])
theorem constantTerm_mk (L : ℕ) (hL : 0 < L) (p : R[X]) :
    constantTerm R L hL (AdjoinRoot.mk _ p) = p.coeff 0 := by
  simp [constantTerm, AdjoinRoot.lift_mk]
variable {R}
theorem exists_parameter_mul (L : ℕ) (hL : 0 < L) (z : Truncated R L)
    (hz : constantTerm R L hL z = 0) : ∃ y, z = parameter R L * y := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    rw [constantTerm_mk] at hz
    obtain ⟨q, hq⟩ := X_dvd_iff.mpr hz
    refine ⟨AdjoinRoot.mk _ q, ?_⟩
    rw [hq, map_mul, AdjoinRoot.mk_X]
    rfl
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem matrix_eq_one_add_parameter (L : ℕ) (hL : 0 < L)
    (E : Matrix ι ι (Truncated R L))
    (hE : E.map (constantTerm R L hL) = 1) :
    ∃ A : Matrix ι ι (Truncated R L), E = 1 + parameter R L • A := by
  classical
  have hex : ∀ i j, ∃ y, E i j - (1 : Matrix ι ι (Truncated R L)) i j =
      parameter R L * y := by
    intro i j
    apply exists_parameter_mul L hL
    rw [map_sub]
    have hij := congrFun (congrFun hE i) j
    change constantTerm R L hL (E i j) = (1 : Matrix ι ι R) i j at hij
    rw [hij]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  choose A hA using hex
  refine ⟨A, ?_⟩
  ext i j
  change E i j = (1 : Matrix ι ι (Truncated R L)) i j + parameter R L * A i j
  rw [← hA]
  exact (add_sub_cancel _ _).symm
theorem matrix_isUnit_of_constantTerm (L : ℕ) (hL : 0 < L)
    (E : Matrix ι ι (Truncated R L))
    (hE : E.map (constantTerm R L hL) = 1) : IsUnit E := by
  obtain ⟨A, rfl⟩ := matrix_eq_one_add_parameter L hL E hE
  exact isUnit_one_add_smul _ A L (parameter_pow R L)
end Truncated
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
universe u
def sourceDigitSum (ds : List ℕ) (e : ℕ) : ℕ :=
  ∑ i : Fin ds.length, finiteDigit ds e i
def sourceShift (ds : List ℕ) (e : ℕ) : ℕ :=
  digitDegree ds - sourceDigitSum ds e
theorem sourceShift_lt_precision (ds : List ℕ) (e : ℕ) :
    sourceShift ds e < digitPrecision ds := by
  unfold sourceShift digitPrecision
  omega
noncomputable def sourceCircuit (es : List ℕ) :
    Circuit (Fin (2 ^ es.sum)) (Fin (2 ^ es.sum) × Fin (digitPrecision (dyadicRadices es))) :=
  Circuit.partialWire fun p =>
    if p.2.val = sourceShift (dyadicRadices es) p.1.val then some p.1 else none
theorem sourceCircuit_cost (es : List ℕ) : (sourceCircuit es).cost = 0 := by
  simp [sourceCircuit]
theorem sourceCircuit_constantBits (es : List ℕ) :
    (sourceCircuit es).constantBits = 0 := by
  simp [sourceCircuit]
theorem sourceCircuit_eval {R : Type u} [CommRing R]
    (es : List ℕ) (g : Fin (2 ^ es.sum) → R)
    (e : Fin (2 ^ es.sum)) (t : Fin (digitPrecision (dyadicRadices es))) :
    (sourceCircuit es).eval g (e, t) =
      if t.val = sourceShift (dyadicRadices es) e.val then g e else 0 := by
  by_cases h : t.val = sourceShift (dyadicRadices es) e.val <;>
    simp [sourceCircuit, Circuit.partialWire_eval, h]
theorem vectorPolynomial_singleCoefficient {R : Type u} [CommRing R]
    (L shift : ℕ) (hshift : shift < L) (c : R) :
    vectorPolynomial L (fun j : Fin L => if j.val = shift then c else 0) =
      Polynomial.monomial shift c := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k < L
  · rw [vectorPolynomial_coeff_of_lt L k _ hk]
    simp [Polynomial.coeff_monomial, eq_comm]
  · rw [vectorPolynomial_coeff_eq_zero_of_ge L k _ (Nat.le_of_not_gt hk)]
    have hne : shift ≠ k := by omega
    simp [Polynomial.coeff_monomial, hne]
theorem sourceCircuit_row {R : Type u} [CommRing R]
    (es : List ℕ) (g : Fin (2 ^ es.sum) → R) (e : Fin (2 ^ es.sum)) :
    toTruncated (fun t : Fin (digitPrecision (dyadicRadices es)) =>
      (sourceCircuit es).eval g (e, t)) =
      algebraMap R (Truncated R (digitPrecision (dyadicRadices es))) (g e) *
        Truncated.parameter R (digitPrecision (dyadicRadices es)) ^
          sourceShift (dyadicRadices es) e.val := by
  let ds := dyadicRadices es
  let L := digitPrecision ds
  have hshift : sourceShift ds e.val < L := sourceShift_lt_precision ds e.val
  have hvec : vectorPolynomial L (fun t : Fin L =>
      (sourceCircuit es).eval g (e, t)) = Polynomial.monomial
        (sourceShift ds e.val) (g e) := by
    calc
      vectorPolynomial L (fun t : Fin L => (sourceCircuit es).eval g (e, t)) =
          vectorPolynomial L (fun t : Fin L =>
            if t.val = sourceShift ds e.val then g e else 0) := by
              congr 1
              funext t
              simpa [ds, L] using sourceCircuit_eval es g e t
      _ = Polynomial.monomial (sourceShift ds e.val) (g e) :=
        vectorPolynomial_singleCoefficient L _ hshift _
  change AdjoinRoot.mk ((Polynomial.X : Polynomial R) ^ L)
    (vectorPolynomial L (fun t : Fin L => (sourceCircuit es).eval g (e, t))) = _
  rw [hvec, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C,
    map_pow, AdjoinRoot.mk_X]
  rfl
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC AlmostLinear
theorem rep_mapN {I O : Type} {a b : ℕ} (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b)
    (N : ℕ) (f : ℕ → ℕ) (hN : N = b) (h : ∀ o, f (eO o).val = (eI (select o)).val) :
    PRep [.wire ((List.range N).map f)] (.wire select) eI eO := by
  subst hN; exact rep_wire_map select eI eO f h
theorem rep_rangeN {I O : Type} {a b : ℕ} (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b)
    (N : ℕ) (hN : N = b) (h : ∀ o, (eO o).val = (eI (select o)).val) :
    PRep [.wire (List.range N)] (.wire select) eI eO := by
  have := rep_mapN select eI eO N id hN h
  simpa using this
theorem getD_ofFn {d : ℕ} (r : Fin d → ℕ) (i : Fin d) : (List.ofFn r).getD i.val 0 = r i := by
  simp [List.getD_eq_getElem?_getD]

theorem divmod_pair' {L i j : ℕ} (hj : j < L) : (i * L + j) / L = i ∧ (i * L + j) % L = j := by
  have hL : 0 < L := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
def digitDegreeL (ds : List ℕ) : ℕ := (ds.map (· - 1)).sum
theorem digitDegree_eq (ds : List ℕ) : digitDegree ds = digitDegreeL ds := by
  unfold digitDegree digitDegreeL finiteRadix
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp
def digitPrecisionL (ds : List ℕ) : ℕ := digitDegreeL ds + 1
theorem digitPrecision_eq (ds : List ℕ) : digitPrecision ds = digitPrecisionL ds := by
  unfold digitPrecision digitPrecisionL; rw [digitDegree_eq]
def sourceShiftL (ds : List ℕ) (e : ℕ) : ℕ := digitDegreeL ds - (MixedRadix.digits ds e).sum
theorem sourceShift_eq (ds : List ℕ) (e : ℕ) : sourceShift ds e = sourceShiftL ds e := by
  unfold sourceShift sourceShiftL sourceDigitSum finiteDigit
  rw [digitDegree_eq, ← List.sum_ofFn]
  congr 2
  apply List.ext_getElem <;> simp [mixedRadix_digits_length]
def dyadicRadicesL (es : List ℕ) : List ℕ := es.map (fun e => 2 ^ e)
theorem dyadicRadices_eq (es : List ℕ) : dyadicRadices es = dyadicRadicesL es := rfl
def mSourceCircuit (es : List ℕ) : List Instr :=
  mPartialWire (2 ^ es.sum)
    ((List.range (2 ^ es.sum * digitPrecisionL (dyadicRadicesL es))).map fun m =>
      if m % digitPrecisionL (dyadicRadicesL es) =
          sourceShiftL (dyadicRadicesL es) (m / digitPrecisionL (dyadicRadicesL es))
      then m / digitPrecisionL (dyadicRadicesL es) else 2 ^ es.sum)
theorem mSourceCircuit_rep (es : List ℕ) :
    PRep (mSourceCircuit es) (sourceCircuit es)
      (en (Fin (2 ^ es.sum))) (en (Fin (2 ^ es.sum) × Fin (digitPrecision (dyadicRadices es)))) := by
  have hP := digitPrecision_eq (dyadicRadices es)
  unfold mSourceCircuit sourceCircuit
  rw [← dyadicRadices_eq, ← hP]
  refine mPartialWire_rep (I := Fin (2 ^ es.sum))
    (O := Fin (2 ^ es.sum) × Fin (digitPrecision (dyadicRadices es))) _ _ ?_ ?_
  · simp
  rintro ⟨p1, p2⟩
  have h2 := p2.isLt
  have h1 := p1.isLt
  have hpos : 0 < digitPrecision (dyadicRadices es) := by omega
  have hlt : p1.val * digitPrecision (dyadicRadices es) + p2.val <
      2 ^ es.sum * digitPrecision (dyadicRadices es) := by
    calc p1.val * digitPrecision (dyadicRadices es) + p2.val
        < p1.val * digitPrecision (dyadicRadices es) + digitPrecision (dyadicRadices es) := by omega
      _ = (p1.val + 1) * digitPrecision (dyadicRadices es) := by ring
      _ ≤ 2 ^ es.sum * digitPrecision (dyadicRadices es) := Nat.mul_le_mul_right _ h1
  have hdm := divmod_pair' (i := p1.val) h2
  have key : (en (Fin (2 ^ es.sum) × Fin (digitPrecision (dyadicRadices es))) (p1, p2)).val =
      p1.val * digitPrecision (dyadicRadices es) + p2.val := by (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)); ring
  rw [key, List.getElem?_map, List.getElem?_range hlt, Option.map_some, hdm.1, hdm.2,
    ← sourceShift_eq]
  split_ifs <;> (((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega))
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinear
open Polynomial Matrix
open DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R : Type*} [CommRing R]
noncomputable def productTarget (L w : ℕ) (b : R[X]) : (Truncated R L)[X] :=
  X ^ w + C (Truncated.parameter R L) * b.map (algebraMap R (Truncated R L))
theorem productTarget_constantTerm (L : ℕ) (hL : 0 < L) (w : ℕ) (b : R[X]) :
    (productTarget L w b).map (Truncated.constantTerm R L hL) = X ^ w := by
  have ht : Truncated.constantTerm R L hL (Truncated.parameter R L) = 0 := by
    simp [Truncated.constantTerm, Truncated.parameter]
  simp [productTarget, ht]
noncomputable def digitBasisMatrix (n L : ℕ) (ds : List ℕ)
    (a : Fin n → R) (b : Fin ds.length → R[X]) :
    Matrix (Fin n) (Fin n) (Truncated R L) :=
  fun i e =>
    ((∏ j : Fin ds.length, productTarget L (finiteWeight ds j) (b j) ^
      finiteDigit ds e.val j) %ₘ
        (monicPolynomial n a).map (algebraMap R (Truncated R L))).coeff i.val
theorem digitBasisMatrix_constantTerm (n L : ℕ) (hL : 0 < L) (ds : List ℕ)
    (hcapacity : MixedRadix.capacity ds = n)
    (a : Fin n → R) (b : Fin ds.length → R[X]) :
    (digitBasisMatrix n L ds a b).map (Truncated.constantTerm R L hL) = 1 := by
  classical
  let φ := Truncated.constantTerm R L hL
  have hcomp : φ.comp (algebraMap R (Truncated R L)) = RingHom.id R := by
    ext r
    simp [φ, Truncated.constantTerm]
  have hmodulus : ((monicPolynomial n a).map (algebraMap R (Truncated R L))).map φ =
      monicPolynomial n a := by
    rw [Polynomial.map_map, hcomp, Polynomial.map_id]
  have hproduct (e : Fin n) :
      (∏ j : Fin ds.length, productTarget L (finiteWeight ds j) (b j) ^
        finiteDigit ds e.val j).map φ = (X : R[X]) ^ e.val := by
    simp only [Polynomial.map_prod, Polynomial.map_pow,
      productTarget_constantTerm, φ]
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [finiteDigits_weighted_sum ds e.val (by rw [hcapacity]; exact e.isLt)]
  ext i e
  change φ ((digitBasisMatrix n L ds a b) i e) = (1 : Matrix (Fin n) (Fin n) R) i e
  unfold digitBasisMatrix
  rw [← Polynomial.coeff_map,
    Polynomial.map_modByMonic φ ((monicPolynomial_monic n a).map _), hmodulus, hproduct]
  nontriviality R
  have hrem : ((X : R[X]) ^ e.val) %ₘ monicPolynomial n a = X ^ e.val := by
    apply (Polynomial.modByMonic_eq_self_iff (monicPolynomial_monic n a)).2
    rw [Polynomial.degree_X_pow, monicPolynomial_degree]
    exact_mod_cast e.isLt
  rw [hrem, Polynomial.coeff_X_pow]
  simp [Matrix.one_apply, Fin.ext_iff]
theorem digitBasisMatrix_isUnit (n L : ℕ) (hL : 0 < L) (ds : List ℕ)
    (hcapacity : MixedRadix.capacity ds = n)
    (a : Fin n → R) (b : Fin ds.length → R[X]) :
    IsUnit (digitBasisMatrix n L ds a b) := by
  apply Truncated.matrix_isUnit_of_constantTerm L hL
  exact digitBasisMatrix_constantTerm n L hL ds hcapacity a b
end AlmostLinear
end
section
namespace AlmostLinear.Hensel
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R : Type*} [CommRing R] {P : Type} [Fintype P] {n q : ℕ}
noncomputable def quotientSystemMatrix (G : Matrix (Fin n) (Fin n) R[X]) :
    Matrix (Fin n) (Fin n) (TruncatedRing R q) :=
  G.map (AdjoinRoot.mk ((X : R[X]) ^ q))
noncomputable def quotientBlock (x : Block n q → R) : Fin n → TruncatedRing R q :=
  fun i => toTruncated (fun j => x (i, j))
theorem quotientBlock_eq_mk (x : Block n q → R) (i : Fin n) :
    quotientBlock x i = AdjoinRoot.mk ((X : R[X]) ^ q) (polynomialBlock x i) := rfl
theorem quotientSystemMatrix_mulVec (G : Matrix (Fin n) (Fin n) R[X])
    (x : Block n q → R) :
    quotientSystemMatrix G *ᵥ quotientBlock x =
      fun i => AdjoinRoot.mk ((X : R[X]) ^ q) ((G *ᵥ polynomialBlock x) i) := by
  ext i
  simp [quotientSystemMatrix, quotientBlock, toTruncated, polynomialBlock,
    Matrix.mulVec, dotProduct, map_sum]
theorem solves_iff_quotientEquation (G : Matrix (Fin n) (Fin n) R[X])
    (b x : Block n q → R) :
    Solves G b x ↔ quotientSystemMatrix G *ᵥ quotientBlock x = quotientBlock b := by
  constructor
  · intro hx
    ext i
    rw [quotientSystemMatrix_mulVec, quotientBlock_eq_mk]
    exact ((AdjoinRoot.mk_eq_mk).2 (hx i)).symm
  · intro h i
    have hi := congrFun h i
    rw [quotientSystemMatrix_mulVec, quotientBlock_eq_mk] at hi
    exact (AdjoinRoot.mk_eq_mk).1 hi.symm
theorem solves_unique (G : Matrix (Fin n) (Fin n) R[X])
    (hunit : IsUnit (quotientSystemMatrix (q := q) G))
    {b x y : Block n q → R} (hx : Solves G b x) (hy : Solves G b y) : x = y := by
  have hxq := (solves_iff_quotientEquation G b x).1 hx
  have hyq := (solves_iff_quotientEquation G b y).1 hy
  have hxy : quotientBlock x = quotientBlock y :=
    Matrix.mulVec_injective_of_isUnit hunit (hxq.trans hyq.symm)
  funext ij
  rcases ij with ⟨i, j⟩
  have hrow := congrFun hxy i
  change toTruncated (fun j => x (i, j)) = toTruncated (fun j => y (i, j)) at hrow
  exact congrFun (toTruncated_injective q hrow) j
private theorem quotientBlock_add (x y : Block n q → R) :
    quotientBlock (x + y) = quotientBlock x + quotientBlock y := by
  ext i
  change toTruncated (fun j => x (i, j) + y (i, j)) = _
  exact toTruncated_add (fun j => x (i, j)) (fun j => y (i, j))
theorem solves_add (G : Matrix (Fin n) (Fin n) R[X])
    {b₁ x₁ b₂ x₂ : Block n q → R}
    (h₁ : Solves G b₁ x₁) (h₂ : Solves G b₂ x₂) :
    Solves G (b₁ + b₂) (x₁ + x₂) := by
  apply (solves_iff_quotientEquation G (b₁ + b₂) (x₁ + x₂)).2
  have h₁q := (solves_iff_quotientEquation G b₁ x₁).1 h₁
  have h₂q := (solves_iff_quotientEquation G b₂ x₂).1 h₂
  rw [quotientBlock_add, Matrix.mulVec_add, h₁q, h₂q, quotientBlock_add]
private theorem toTruncated_smul (c : R) (x : Fin q → R) :
    toTruncated (fun i => c * x i) =
      algebraMap R (TruncatedRing R q) c * toTruncated x := by
  have hpoly : vectorPolynomial q (fun i => c * x i) =
      C c * vectorPolynomial q x := by
    apply Polynomial.ext
    intro d
    by_cases hd : d < q
    · simp [vectorPolynomial_coeff_of_lt, hd]
    · have hd' : q ≤ d := Nat.le_of_not_gt hd
      simp [vectorPolynomial_coeff_eq_zero_of_ge, hd']
  change AdjoinRoot.mk ((X : R[X]) ^ q) (vectorPolynomial q (fun i => c * x i)) = _
  rw [hpoly, map_mul, AdjoinRoot.mk_C]
  rfl
private theorem quotientBlock_smul (c : R) (x : Block n q → R) :
    quotientBlock (c • x) =
      (algebraMap R (TruncatedRing R q) c) • quotientBlock x := by
  ext i
  change toTruncated (fun j => c * x (i, j)) = _
  rw [toTruncated_smul]
  rfl
theorem solves_smul (G : Matrix (Fin n) (Fin n) R[X]) (c : R)
    {b x : Block n q → R} (hx : Solves G b x) :
    Solves G (c • b) (c • x) := by
  apply (solves_iff_quotientEquation G (c • b) (c • x)).2
  have hxq := (solves_iff_quotientEquation G b x).1 hx
  rw [quotientBlock_smul, Matrix.mulVec_smul, hxq, quotientBlock_smul]
variable (G : Matrix (Fin n) (Fin n) R[X])
variable (base : Circuit (P ⊕ Block n 1) (Block n 1))
variable (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
variable (d : P → R)
variable (hb : ∀ b, Solves G b (base.eval (Sum.elim d b)))
variable (ha : ∀ q v i j, (action q).eval (Sum.elim d v) (i, j) =
  ((G *ᵥ polynomialBlock v) i).coeff j.val)
theorem solve_eq_of_solves
    (hb : ∀ b, Solves G b (base.eval (Sum.elim d b)))
    (ha : ∀ q v i j, (action q).eval (Sum.elim d v) (i, j) =
      ((G *ᵥ polynomialBlock v) i).coeff j.val)
    (hunit : IsUnit (quotientSystemMatrix (q := q) G))
    (b x : Block n q → R) (hx : Solves G b x) :
    x = (solve n base action q).eval (Sum.elim d b) := by
  apply solves_unique G hunit hx
  exact solve_correct G base action d hb ha q b
theorem solve_add
    (hb : ∀ b, Solves G b (base.eval (Sum.elim d b)))
    (ha : ∀ q v i j, (action q).eval (Sum.elim d v) (i, j) =
      ((G *ᵥ polynomialBlock v) i).coeff j.val)
    (hunit : IsUnit (quotientSystemMatrix (q := q) G)) (b₁ b₂ : Block n q → R) :
    (solve n base action q).eval (Sum.elim d (b₁ + b₂)) =
      (solve n base action q).eval (Sum.elim d b₁) +
        (solve n base action q).eval (Sum.elim d b₂) := by
  apply (solve_eq_of_solves (G := G) (base := base) (action := action)
    (d := d) hb ha hunit (b₁ + b₂) _ ?_).symm
  apply solves_add G
  · exact solve_correct G base action d hb ha q b₁
  · exact solve_correct G base action d hb ha q b₂
theorem solve_smul
    (hb : ∀ b, Solves G b (base.eval (Sum.elim d b)))
    (ha : ∀ q v i j, (action q).eval (Sum.elim d v) (i, j) =
      ((G *ᵥ polynomialBlock v) i).coeff j.val)
    (hunit : IsUnit (quotientSystemMatrix (q := q) G)) (c : R) (b : Block n q → R) :
    (solve n base action q).eval (Sum.elim d (c • b)) =
      c • (solve n base action q).eval (Sum.elim d b) := by
  apply (solve_eq_of_solves (G := G) (base := base) (action := action)
    (d := d) hb ha hunit (c • b) _ ?_).symm
  exact solves_smul G c (solve_correct G base action d hb ha q b)
end AlmostLinear.Hensel
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
universe u
def deformedTargetEntry (n L w : ℕ) (_hw : w ≤ n)
    (ij : Fin n × Fin L) : Circuit (Fin n ⊕ Fin n) PUnit :=
  if ij.2.val = 0 then
    if w < n then
      Circuit.integer (if ij.1.val = w then 1 else 0)
    else
      Circuit.negative (Circuit.wire fun _ : PUnit => Sum.inl ij.1)
  else if ij.2.val = 1 then
    Circuit.wire fun _ : PUnit => Sum.inr ij.1
  else
    Circuit.zero
noncomputable def deformedTargetCircuit (n L w : ℕ) (hw : w ≤ n) :
    Circuit (Fin n ⊕ Fin n) (Fin n × Fin L) :=
  .comp (.bundle (deformedTargetEntry n L w hw))
    (.wire fun ij : Fin n × Fin L => (ij, PUnit.unit))
theorem deformedTargetCircuit_cost_le (n L w : ℕ) (hw : w ≤ n) :
    (deformedTargetCircuit n L w hw).cost ≤ n := by
  classical
  simp only [deformedTargetCircuit, Circuit.comp_cost, Circuit.wire_cost,
    Circuit.bundle_cost, Nat.add_zero]
  rw [Fintype.sum_prod_type]
  cases L with
  | zero =>
      calc
        _ = 0 := by simp [Finset.sum_empty]
        _ ≤ n := Nat.zero_le _
  | succ L =>
    calc
      _ ≤ ∑ i : Fin n, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hcost : ∀ j : Fin (L + 1),
            (deformedTargetEntry n (L + 1) w hw (i, j)).cost ≤
              (if j.val = 0 then 1 else 0) := by
          intro j
          by_cases hj : j.val = 0
          · simp only [deformedTargetEntry]
            split_ifs <;> norm_num [Circuit.cost, Circuit.additions, Circuit.negations,
              Circuit.multiplications, Circuit.negative]
          · simp only [deformedTargetEntry]
            split_ifs <;> norm_num [Circuit.cost, Circuit.additions, Circuit.negations,
              Circuit.multiplications, Circuit.negative]
        calc
          _ ≤ ∑ j : Fin (L + 1), (if j.val = 0 then 1 else 0) :=
            Finset.sum_le_sum fun j hj => hcost j
          _ = 1 := by
            let j0 : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
            have hcond : ∀ j : Fin (L + 1), (j.val = 0) ↔ j = j0 := by
              intro j
              constructor
              · intro hj
                apply Fin.ext
                simp [j0, hj]
              · intro hj
                rw [hj]
            simp_rw [hcond]
            simp
      _ = n := by simp
theorem deformedTargetCircuit_constantBits_le (n L w : ℕ) (hw : w ≤ n)
    (_hn : 0 < n) :
    (deformedTargetCircuit n L w hw).constantBits ≤ 2 * n * L := by
  classical
  simp only [deformedTargetCircuit, Circuit.comp_constantBits, Circuit.constantBits,
    Nat.add_zero]
  have hbound : ∀ ij : Fin n × Fin L,
      (deformedTargetEntry n L w hw ij).constantBits ≤ 2 := by
    intro ij
    by_cases hzero : ij.2.val = 0
    · by_cases hwlt : w < n
      · simp [deformedTargetEntry, hzero, hwlt, Circuit.integer_constantBits]
        split_ifs <;> decide
      · simp [deformedTargetEntry, hzero, hwlt, Circuit.negative, Circuit.constantBits]
    · simp [deformedTargetEntry, hzero]
      split_ifs <;> simp [Circuit.constantBits]
  calc
    _ ≤ ∑ _ij : Fin n × Fin L, 2 := Finset.sum_le_sum fun ij hij => hbound ij
    _ = 2 * n * L := by simp [mul_assoc]; ring
private theorem toTruncated_oneHot_one {R : Type u} [CommRing R]
    (L : ℕ) (c : R) :
    toTruncated (fun j : Fin L => if j.val = 1 then c else 0) =
      (AdjoinRoot.root ((X : R[X]) ^ L)) *
        algebraMap R (TruncatedRing R L) c := by
  classical
  change AdjoinRoot.mk ((X : R[X]) ^ L)
      (vectorPolynomial L (fun j : Fin L => if j.val = 1 then c else 0)) = _
  have hmap : algebraMap R (TruncatedRing R L) c =
      AdjoinRoot.mk ((X : R[X]) ^ L) (C c) := by
    simp
  rw [← AdjoinRoot.mk_X, hmap, ← map_mul, AdjoinRoot.mk_eq_mk]
  apply (Polynomial.X_pow_dvd_iff).2
  intro k hk
  rw [Polynomial.coeff_sub,
    vectorPolynomial_coeff_of_lt L k (fun j : Fin L => if j.val = 1 then c else 0) hk]
  simp [Polynomial.coeff_X, eq_comm]
private theorem deformedTargetRemainder {R : Type u} [CommRing R]
    (n L w : ℕ) (_hn : 0 < n) (hw : w ≤ n)
    (a b : Fin n → R) :
    (productTarget L w (vectorPolynomial n b) %ₘ
      monicPolynomial n (fun i => algebraMap R (TruncatedRing R L) (a i))) =
      if w < n then
        (X : (Truncated R L)[X]) ^ w +
          C (Truncated.parameter R L) *
            (vectorPolynomial n b).map (algebraMap R (Truncated R L))
      else
        -vectorPolynomial n (fun i => algebraMap R (Truncated R L) (a i)) +
          C (Truncated.parameter R L) *
            (vectorPolynomial n b).map (algebraMap R (Truncated R L)) := by
  classical
  let T := Truncated R L
  letI : CommRing T := inferInstance
  rcases subsingleton_or_nontrivial T with hsub | hnontriv
  · letI := hsub
    exact Subsingleton.elim _ _
  · letI := hnontriv
    let aT : Fin n → T := fun i => algebraMap R T (a i)
    let bT : Polynomial T := (vectorPolynomial n b).map (algebraMap R T)
    let F : Polynomial T := monicPolynomial n aT
    let U : Polynomial T := C (Truncated.parameter R L) * bT
    let r : Polynomial T := if w < n then X ^ w + U else -vectorPolynomial n aT + U
    have hF : F.Monic := by simpa [F, aT] using monicPolynomial_monic n aT
    have hdiff : F ∣ productTarget L w (vectorPolynomial n b) - r := by
      by_cases hwn : w < n
      · simp [F, r, U, bT, aT, productTarget, hwn, T]
      · have hEq : w = n := by omega
        subst w
        refine ⟨1, ?_⟩
        simp [F, r, U, bT, aT, productTarget, monicPolynomial, sub_eq_add_neg, T,
          add_assoc, add_left_comm, add_comm]
    have hbdeg : bT.degree < n := by
      change ((vectorPolynomial n b).map (algebraMap R T)).degree < n
      rw [vectorPolynomial_map]
      simpa [vectorPolynomial, T] using
        (Polynomial.ofFn_degree_lt (fun i : Fin n => algebraMap R T (b i)))
    have hadeg : (vectorPolynomial n aT).degree < n := by
      simpa [vectorPolynomial, T] using Polynomial.ofFn_degree_lt aT
    have hudeg : U.degree < n := by
      have hmul := Polynomial.degree_mul_le (C (Truncated.parameter R L)) bT
      have hC : (C (Truncated.parameter R L) : Polynomial T).degree ≤ 0 :=
        Polynomial.degree_C_le
      have hdegree : (C (Truncated.parameter R L)).degree + bT.degree ≤ bT.degree := by
        calc
          _ = bT.degree + (C (Truncated.parameter R L)).degree := add_comm _ _
          _ ≤ bT.degree + 0 := add_le_add_right hC bT.degree
          _ = bT.degree := add_zero _
      exact lt_of_le_of_lt (le_trans hmul hdegree) (by simpa using hbdeg)
    have hrdeg : r.degree < n := by
      by_cases hwn : w < n
      · change (if w < n then X ^ w + U else -vectorPolynomial n aT + U).degree < n
        rw [if_pos hwn]
        exact (Polynomial.degree_add_le _ _).trans_lt
          (max_lt (by rw [Polynomial.degree_X_pow]; exact_mod_cast hwn) hudeg)
      · change (if w < n then X ^ w + U else -vectorPolynomial n aT + U).degree < n
        rw [if_neg hwn]
        exact (Polynomial.degree_add_le _ _).trans_lt
          (max_lt (by simpa using hadeg) hudeg)
    have hFdeg : F.degree = n := by
      change (monicPolynomial n aT).degree = n
      exact monicPolynomial_degree n aT
    have hrrem : r %ₘ F = r := by
      apply (Polynomial.modByMonic_eq_self_iff hF).2
      rw [hFdeg]
      exact hrdeg
    have hrem : productTarget L w (vectorPolynomial n b) %ₘ F = r := by
      rw [Polynomial.modByMonic_eq_of_dvd_sub hF hdiff, hrrem]
    simpa [T, F, r, U, bT, aT] using hrem
theorem deformedTargetCircuit_eval {R : Type u} [CommRing R]
    (n L w : ℕ) (hw : w ≤ n) (a b : Fin n → R) (ij : Fin n × Fin L) :
    (deformedTargetCircuit n L w hw).eval (Sum.elim a b) ij =
      if ij.2.val = 0 then
        if w < n then (if ij.1.val = w then 1 else 0) else -(a ij.1)
      else if ij.2.val = 1 then b ij.1 else 0 := by
  classical
  simp [deformedTargetCircuit, deformedTargetEntry, Circuit.negative,
    Circuit.eval_comp, Circuit.eval_wire]; split_ifs <;> simp
theorem deformedTargetCircuit_correct {R : Type u} [CommRing R]
    (n L w : ℕ) (hn : 0 < n) (hw : w ≤ n)
    (a b : Fin n → R) (i : Fin n) :
    toTruncated (fun j : Fin L =>
      (deformedTargetCircuit n L w hw).eval (Sum.elim a b) (i, j)) =
      (productTarget L w (vectorPolynomial n b) %ₘ
        monicPolynomial n (fun k => algebraMap R (TruncatedRing R L) (a k))).coeff i.val := by
  classical
  simp only [deformedTargetCircuit_eval]
  let c : R := if w < n then (if i.val = w then 1 else 0) else -(a i)
  have hvec : (fun j : Fin L =>
      if j.val = 0 then (c : R) else if j.val = 1 then b i else 0) =
      (fun j : Fin L => if j.val = 0 then c else 0) +
        (fun j : Fin L => if j.val = 1 then b i else 0) := by
    funext j
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · by_cases hj1 : j.val = 1
      · simp [hj1]
      · simp [hj0, hj1]
  rw [hvec, toTruncated_add, toTruncated_constant, toTruncated_oneHot_one]
  rw [deformedTargetRemainder n L w hn hw a b]
  by_cases hwlt : w < n
  · simp [hwlt, c, Truncated.parameter, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, vectorPolynomial_coeff_of_lt]
  · simp [hwlt, c, Truncated.parameter, Polynomial.coeff_add, Polynomial.coeff_neg,
      vectorPolynomial_coeff_of_lt, Polynomial.coeff_C_mul]
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC AlmostLinear DivisionFree DivisionFree.PolynomialArithmetic
def mDeformedTargetEntry (n _L w i j : ℕ) : List Instr :=
  if j = 0 then
    if w < n then [.const (if i = w then 1 else 0) 1]
    else mNegative [.wire [i]]
  else if j = 1 then [.wire [n + i]]
  else [.const 0 1]
theorem mDeformedTargetEntry_rep (n L w : ℕ) (hw : w ≤ n) (ij : Fin n × Fin L) :
    PRep (mDeformedTargetEntry n L w ij.1.val ij.2.val) (deformedTargetEntry n L w hw ij)
      (en (Fin n ⊕ Fin n)) eUnit := by
  unfold mDeformedTargetEntry deformedTargetEntry
  split_ifs <;> first
    | exact PRep.integer _ _ _
    | exact PRep.zero _ _
    | exact mNegative_rep (rep_wire' _ _ _ _ rfl (fun _ => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))))
    | exact rep_wire' _ _ _ _ rfl (fun _ => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega)))))
def mDeformedTargetCircuit (n L w : ℕ) : List Instr :=
  pcomp (pbundle ((List.range (n * L)).map fun k => mDeformedTargetEntry n L w (k / L) (k % L)))
    [.wire (List.range (n * L))]
theorem divmod_pair {L i j : ℕ} (hj : j < L) : (i * L + j) / L = i ∧ (i * L + j) % L = j := by
  have hL : 0 < L := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
theorem mDeformedTargetCircuit_rep (n L w : ℕ) (hw : w ≤ n) :
    PRep (mDeformedTargetCircuit n L w) (deformedTargetCircuit n L w hw)
      (en (Fin n ⊕ Fin n)) (en (Fin n × Fin L)) := by
  unfold mDeformedTargetCircuit deformedTargetCircuit
  refine rep_comp (rep_bundle (en (Fin n × Fin L)) _ (eO := eUnit) ?_) ?_
  · rintro ⟨i, j⟩
    have h := divmod_pair (i := i.val) j.isLt
    have key : (en (Fin n × Fin L) (i, j)).val = i.val * L + j.val := by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
    show PRep (mDeformedTargetEntry n L w ((en (Fin n × Fin L) (i, j)).val / L)
      ((en (Fin n × Fin L) (i, j)).val % L)) _ _ _
    rw [key, h.1, h.2]
    exact mDeformedTargetEntry_rep n L w hw (i, j)
  · exact rep_rangeN _ _ _ _ rfl (fun o => by simp)
def mPreparedTargetPowers (n : ℕ) : ℕ → List Instr
  | 0 => [.wire ((List.range ((0 + 1) * n)).map (n + n + ·))]
  | k + 1 =>
    pcomp (ppair [.wire (List.range (n + n + n))] (mPreparedTargetPowers n k))
      (pcomp
        (ppair [.wire ((List.range ((k + 1) * n)).map (n + n + n + ·))]
          (pcomp [.wire ((List.range (n + n + 2 * n)).map fun m =>
              if m < n + n then m else n + n + n + (k * n + (m - (n + n)) % n))]
            (mPreparedQuotientProduct n)))
        [.wire (List.range ((k + 1 + 1) * n))])
theorem mPreparedTargetPowers_rep (n : ℕ) : ∀ k : ℕ,
    PRep (mPreparedTargetPowers n k) (preparedTargetPowers.{0} n k)
      (en ((Fin n ⊕ Fin n) ⊕ Fin n)) (en (Fin (k + 1) × Fin n))
  | 0 => by
    unfold mPreparedTargetPowers preparedTargetPowers
    refine rep_mapN _ _ _ _ _ rfl ?_
    rintro ⟨r, j⟩
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
  | k + 1 => by
    unfold mPreparedTargetPowers
    rw [preparedTargetPowers]
    refine rep_comp (eJ := eSum (en ((Fin n ⊕ Fin n) ⊕ Fin n)) (en (Fin (k + 1) × Fin n)))
      (rep_pair (rep_rangeN _ _ _ _ rfl (fun o => rfl))
        (mPreparedTargetPowers_rep n k)) ?_
    refine rep_comp (eJ := eSum (en (Fin (k + 1) × Fin n)) (en (Fin n)))
      (rep_pair ?_ (rep_comp (eJ := en ((Fin n ⊕ Fin n) ⊕ (Bool × Fin n))) ?_
        (mPreparedQuotientProduct_rep n))) ?_
    · refine rep_mapN _ _ _ _ _ rfl (fun o => ?_)
      simp
    · refine rep_mapN _ _ _ _ _ rfl (fun o => ?_)
      rcases o with (a | a) | ⟨b, j⟩
      · simp only [powerRowInput]; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
      · simp only [powerRowInput]; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
      · have hj := j.isLt
        have hlt : ¬ (n + n + ((if b then 1 else 0) * n + j.val) < n + n) := by omega
        have hmod : ((if b then 1 else 0) * n + j.val) % n = j.val := (divmod_pair hj).2
        have key : (en ((Fin n ⊕ Fin n) ⊕ Bool × Fin n) (Sum.inr (b, j))).val
            = n + n + ((if b then 1 else 0) * n + j.val) := by cases b <;> (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
        rw [key]
        beta_reduce
        rw [if_neg hlt, Nat.add_sub_cancel_left, hmod]
        simp only [powerRowInput, eSum_inr_val]
        (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
    · refine rep_rangeN _ _ _ _ rfl (fun o => ?_)
      rcases o with ⟨r, j⟩
      simp only [joinPowerRows]
      split_ifs with hr
      · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
      · have : r = ⟨k + 1, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
        clear hr
        subst this
        (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
def mTargetPowersCircuit (n k : ℕ) : List Instr :=
  pcomp (ppair (pcomp [.wire (List.range n)] (mMonicPrepare n))
      [.wire ((List.range n).map (n + ·))])
    (mPreparedTargetPowers n k)
theorem mTargetPowersCircuit_rep (n k : ℕ) :
    PRep (mTargetPowersCircuit n k) (targetPowersCircuit.{0} n k)
      (en (Fin n ⊕ Fin n)) (en (Fin (k + 1) × Fin n)) := by
  unfold mTargetPowersCircuit targetPowersCircuit
  refine rep_comp (eJ := en ((Fin n ⊕ Fin n) ⊕ Fin n)) (rep_pair
    (rep_comp (rep_rangeN _ _ (en (Fin n)) _ rfl (fun o => rfl)) (mMonicPrepare_rep n))
    (rep_mapN _ _ (en (Fin n)) _ _ rfl (fun o => (en_inr (Fin n) (Fin n) o).symm)))
    (mPreparedTargetPowers_rep n k)
def mDigitTargetsCircuit (n : ℕ) (es : List ℕ) : List Instr :=
  pcomp (mTargetPowersCircuit n es.sum)
    [.wire ((List.range (es.length * n)).map fun m => (es.take (m / n)).sum * n + m % n)]
theorem mDigitTargetsCircuit_rep (n : ℕ) (es : List ℕ) :
    PRep (mDigitTargetsCircuit n es) (digitTargetsCircuit.{0} n es)
      (en (Fin n ⊕ Fin n)) (en (Fin (dyadicRadices es).length × Fin n)) := by
  unfold mDigitTargetsCircuit digitTargetsCircuit
  refine rep_comp (mTargetPowersCircuit_rep n es.sum) ?_
  refine rep_mapN _ _ _ _ _
    (by show es.length * n = (dyadicRadices es).length * n; simp [dyadicRadices]) (fun o => ?_)
  rcases o with ⟨i, j⟩
  have h := divmod_pair (i := i.val) j.isLt
  have key : (en (Fin (dyadicRadices es).length × Fin n) (i, j)).val = i.val * n + j.val := by
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
  have key2 : ∀ a : Fin (es.sum + 1), (en (Fin (es.sum + 1) × Fin n) (a, j)).val =
      a.val * n + j.val := fun a => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
  rw [key]
  beta_reduce
  rw [h.1, h.2, key2]
  rfl
def mQuotientFactorOne (n : ℕ) : List Instr :=
  pcomp (pbundle ((List.range n).map fun i => if i = 0 then [.const 1 1] else [.const 0 1]))
    [.wire (List.range n)]
theorem mQuotientFactorOne_rep (P : Type) [HasEnum P] (n : ℕ) :
    PRep (mQuotientFactorOne n) (quotientFactorOne P n) (en P) (en (Fin n)) := by
  unfold mQuotientFactorOne quotientFactorOne
  refine rep_comp (rep_bundle (en (Fin n)) _ (eO := eUnit) (fun i => ?_))
    (rep_rangeN _ _ _ _ rfl (fun o => by simp))
  show PRep (if (en (Fin n) i).val = 0 then [Instr.const 1 1] else [Instr.const 0 1]) _ _ _
  rw [show (en (Fin n) i).val = i.val from rfl]
  split_ifs
  · exact PRep.integer _ _ _
  · exact PRep.zero _ _
def mQuotientFactorProductStep (a n : ℕ) (sel f : List ℕ) : List Instr :=
  pcomp [.wire ((List.range (n + n + 2 * n)).map fun m =>
      if m < n + n then sel.getD m 0
      else if m < n + n + n then f.getD (m - (n + n)) 0 else a + (m - (n + n + n)))]
    (mPreparedQuotientProduct n)
theorem mQuotientFactorProductStep_rep (R : Type) [CommRing R] {P : Type} [HasEnum P] (n : ℕ)
    (selectData : (Fin n ⊕ Fin n) → P) (f : Fin n → P) (sel t : List ℕ)
    (hsel : ∀ d, sel.getD (en (Fin n ⊕ Fin n) d).val 0 = (en P (selectData d)).val)
    (ht : ∀ i : Fin n, t.getD i.val 0 = (en P (f i)).val) :
    PRep (mQuotientFactorProductStep (HasEnum.card P) n sel t)
      (quotientFactorProductStep n selectData f R) (en (P ⊕ Fin n)) (en (Fin n)) := by
  unfold mQuotientFactorProductStep quotientFactorProductStep
  refine rep_comp ?_ (mPreparedQuotientProduct_rep n)
  refine rep_mapN _ _ _ _ _ rfl (fun o => ?_)
  rcases o with data | ⟨b, j⟩
  · have := (en (Fin n ⊕ Fin n) data).isLt
    simp only [card_sum, card_fin] at this
    simp only [en_inl, this, if_true, quotientFactorProductSelect, hsel]
  · have hj := j.isLt
    cases b
    · have key : (en ((Fin n ⊕ Fin n) ⊕ Bool × Fin n) (Sum.inr (false, j))).val =
          n + n + j.val := by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
      rw [key]
      beta_reduce
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, ht j]
      simp only [quotientFactorProductSelect]
      rw [en_inl]
    · have key : (en ((Fin n ⊕ Fin n) ⊕ Bool × Fin n) (Sum.inr (true, j))).val =
          n + n + (n + j.val) := by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
      rw [key]
      beta_reduce
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [quotientFactorProductSelect]
      rw [en_inr, en_fin]
      omega
def mPreparedFactorProduct (a n : ℕ) (sel : List ℕ) : List (List ℕ) → List Instr
  | [] => mQuotientFactorOne n
  | t :: ts => pcomp (ppair [.wire (List.range a)] (mPreparedFactorProduct a n sel ts))
      (mQuotientFactorProductStep a n sel t)
theorem mPreparedFactorProduct_rep (R : Type) [CommRing R] {P : Type} [Fintype P] [HasEnum P]
    (n : ℕ) (selectData : (Fin n ⊕ Fin n) → P) (sel : List ℕ)
    (hsel : ∀ d, sel.getD (en (Fin n ⊕ Fin n) d).val 0 = (en P (selectData d)).val) :
    ∀ (ts : List (List ℕ)) (fs : List (Fin n → P)),
      List.Forall₂ (fun t f => ∀ i : Fin n, t.getD i.val 0 = (en P (f i)).val) ts fs →
      PRep (mPreparedFactorProduct (HasEnum.card P) n sel ts)
        (preparedFactorProduct R n selectData fs) (en P) (en (Fin n))
  | [], [], _ => by
    unfold mPreparedFactorProduct preparedFactorProduct
    exact mQuotientFactorOne_rep P n
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | t :: ts, f :: fs, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    unfold mPreparedFactorProduct
    rw [preparedFactorProduct]
    exact rep_comp (eJ := en (P ⊕ Fin n))
      (rep_pair (rep_rangeN _ _ (en P) _ rfl (fun o => rfl))
        (mPreparedFactorProduct_rep R n selectData sel hsel ts fs h2))
      (mQuotientFactorProductStep_rep R n selectData f sel t hsel h1)
def mPreparedDyadicFactor (n _d : ℕ) (r ε : List ℕ) (i : ℕ) : List Instr :=
  if ε.getD i 0 = 0 then mQuotientFactorOne n else
    pcomp [.wire ((List.range (n + n + n)).map fun m => if m < n + n then m else m + i * n)]
      (pcomp (mPreparedTargetPowers n (r.getD i 0 + 1))
        [.wire ((List.range n).map fun j =>
          (r.getD i 0 + if ε.getD i 0 = 2 then 1 else 0) * n + j)])
theorem mPreparedDyadicFactor_rep (n d : ℕ) (r ε : Fin d → ℕ) (i : Fin d) :
    PRep (mPreparedDyadicFactor n d (List.ofFn r) (List.ofFn ε) i.val)
      (preparedDyadicFactor.{0} n d r ε i) (en (DyadicFactorInput n d)) (en (Fin n)) := by
  unfold mPreparedDyadicFactor preparedDyadicFactor
  simp only [getD_ofFn]
  by_cases h0 : ε i = 0
  · rw [if_pos h0, if_pos h0]
    exact mQuotientFactorOne_rep _ n
  · rw [if_neg h0, if_neg h0]
    refine rep_comp (eJ := en ((Fin n ⊕ Fin n) ⊕ Fin n)) ?_
      (rep_comp (mPreparedTargetPowers_rep n (r i + 1)) ?_)
    · refine rep_mapN _ _ _ _ _ rfl (fun o => ?_)
      rcases o with (a | a) | j
      · simp only [dyadicFactorSelect, Sum.elim_inl]; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
      · simp only [dyadicFactorSelect, Sum.elim_inl]; (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
      · have key : (en ((Fin n ⊕ Fin n) ⊕ Fin n) (Sum.inr j)).val = n + n + j.val := by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
        rw [key]
        beta_reduce
        rw [if_neg (by omega)]
        simp only [dyadicFactorSelect, Sum.elim_inr]
        have key2 : (en (DyadicFactorInput n d) (Sum.inr (i, j))).val =
            n + n + (i.val * n + j.val) := by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
        rw [key2]; ring
    · refine rep_mapN _ _ _ _ _ rfl (fun o => ?_)
      split_ifs <;> (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
def mPreparedDyadicFactors (n d : ℕ) (r ε : List ℕ) : List Instr :=
  pbundle ((List.range d).map (mPreparedDyadicFactor n d r ε))
theorem mPreparedDyadicFactors_rep (n d : ℕ) (r ε : Fin d → ℕ) :
    PRep (mPreparedDyadicFactors n d (List.ofFn r) (List.ofFn ε))
      (preparedDyadicFactors.{0} n d r ε) (en (DyadicFactorInput n d)) (en (Fin d × Fin n)) := by
  unfold mPreparedDyadicFactors preparedDyadicFactors
  exact rep_bundle (en (Fin d)) _ (fun i => mPreparedDyadicFactor_rep n d r ε i)
theorem forall₂_range_ofFn {α β : Type} {Rel : α → β → Prop} (d : ℕ) (g : ℕ → α)
    (f : Fin d → β) (h : ∀ i : Fin d, Rel (g i.val) (f i)) :
    List.Forall₂ Rel ((List.range d).map g) (List.ofFn f) := by
  induction d generalizing g with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ_eq_map, List.ofFn_succ, List.map_cons, List.map_map]
    exact List.Forall₂.cons (h 0) (ih (g ∘ Nat.succ) (fun i => f i.succ) (fun i => h i.succ))
def mPreparedDyadicProduct (n d : ℕ) (r ε : List ℕ) : List Instr :=
  pcomp (ppair [.wire (List.range (n + n))] (mPreparedDyadicFactors n d r ε))
    (mPreparedFactorProduct (n + n + d * n) n (List.range (n + n))
      ((List.range d).map fun i => (List.range n).map fun j => n + n + (i * n + j)))
theorem mPreparedDyadicProduct_rep (R : Type) [CommRing R] (n d : ℕ) (r ε : Fin d → ℕ) :
    PRep (mPreparedDyadicProduct n d (List.ofFn r) (List.ofFn ε))
      (preparedDyadicProduct R n d r ε) (en (DyadicFactorInput n d)) (en (Fin n)) := by
  unfold mPreparedDyadicProduct preparedDyadicProduct
  refine rep_comp (eJ := en (DyadicFactorInput n d))
    (rep_pair (rep_rangeN _ _ (en (Fin n ⊕ Fin n)) _ rfl (fun o => rfl))
      (mPreparedDyadicFactors_rep n d r ε)) ?_
  refine mPreparedFactorProduct_rep R (P := DyadicFactorInput n d) n Sum.inl _
    (fun dd => ?_) _ _ ?_
  · have := (en (Fin n ⊕ Fin n) dd).isLt
    simp only [card_sum, card_fin] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_range this, Option.getD_some, en_inl]
  · refine forall₂_range_ofFn d _ _ (fun i j => ?_)
    beta_reduce
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    simp only [Option.map_some, Option.getD_some]
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
def mDyadicProductCircuit (n d : ℕ) (r ε : List ℕ) : List Instr :=
  pcomp (ppair (pcomp [.wire (List.range n)] (mMonicPrepare n))
      [.wire ((List.range (d * n)).map (n + ·))])
    (mPreparedDyadicProduct n d r ε)
theorem mDyadicProductCircuit_rep (R : Type) [CommRing R] (n d : ℕ) (r ε : Fin d → ℕ) :
    PRep (mDyadicProductCircuit n d (List.ofFn r) (List.ofFn ε))
      (dyadicProductCircuit R n d r ε) (en (Fin n ⊕ (Fin d × Fin n))) (en (Fin n)) := by
  unfold mDyadicProductCircuit dyadicProductCircuit
  refine rep_comp (eJ := en (DyadicFactorInput n d)) (rep_pair
    (rep_comp (rep_rangeN _ _ (en (Fin n)) _ rfl (fun o => rfl)) (mMonicPrepare_rep n))
    (rep_mapN _ _ (en (Fin d × Fin n)) _ _ rfl (fun o => (en_inr (Fin n) (Fin d × Fin n) o).symm)))
    (mPreparedDyadicProduct_rep R n d r ε)
end AlmostLinearModComp.Composition.M
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition M AlmostLinear
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem add_pt {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => a x + b x) encIn encUnary :=
  ComputableTidilyInPolyTime.unary_add.comp (ha.prod hb)
theorem mul_pt {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => a x * b x) encIn encUnary :=
  ComputableTidilyInPolyTime.unary_mul.comp (ha.prod hb)
theorem sub_pt {a b : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => a x - b x) encIn encUnary :=
  ComputableTidilyInPolyTime.unary_sub.comp (ha.prod hb)
theorem wireRange_pt {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => [Instr.wire (List.range (n x))]) encIn encProg :=
  sing (Instr.wire_pt' (ComputableTidilyInPolyTime.range.comp hn))
theorem mDeformedTargetEntry_pt' {n L w i j : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hw : ComputableTidilyInPolyTime w encIn encUnary)
    (hi : ComputableTidilyInPolyTime i encIn encUnary) (hj : ComputableTidilyInPolyTime j encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mDeformedTargetEntry (n x) (L x) (w x) (i x) (j x)) encIn
      encProg := by
  unfold mDeformedTargetEntry
  refine ComputableTidilyInPolyTime.ite_decide (decEq_pt hj (ComputableTidilyInPolyTime.const 0)) ?_
    (ComputableTidilyInPolyTime.ite_decide (decEq_pt hj (ComputableTidilyInPolyTime.const 1))
      (wire1_pt (add_pt hn hi)) (cP _))
  refine ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' hw hn)
    (sing (Instr.const_pt' ?_ (ComputableTidilyInPolyTime.const 1))) (mNegative_pt' (wire1_pt hi))
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt hi hw) (ComputableTidilyInPolyTime.const _)
    (ComputableTidilyInPolyTime.const _)
theorem mDeformedTargetCircuit_pt' {n L w : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hw : ComputableTidilyInPolyTime w encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mDeformedTargetCircuit (n x) (L x) (w x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => pcomp (pbundle ((List.range (n x * L x)).map fun k =>
    mDeformedTargetEntry (n x) (L x) (w x) (k / L x) (k % L x))) [.wire (List.range (n x * L x))])
    encIn encProg
  exact pcomp_pt' (pbundleR_pt (mul_pt hn hL) (mDeformedTargetEntry_pt' (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop))) (wireRange_pt (mul_pt hn hL))
def ptpStep (n j : ℕ) (P : List Instr) : List Instr :=
  pcomp (ppair [.wire (List.range (n + n + n))] P)
    (pcomp
      (ppair [.wire ((List.range ((j + 1) * n)).map (n + n + n + ·))]
        (pcomp [.wire ((List.range (n + n + 2 * n)).map fun m =>
            if m < n + n then m else n + n + n + (j * n + (m - (n + n)) % n))]
          (mPreparedQuotientProduct n)))
      [.wire (List.range ((j + 1 + 1) * n))])
theorem mPreparedTargetPowers_fold (n : ℕ) : ∀ k, mPreparedTargetPowers n k =
    ((List.range k).map fun j => (n, j)).foldl (fun P a => ptpStep a.1 a.2 P) (mPreparedTargetPowers n 0)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, ← mPreparedTargetPowers_fold n k]
    rfl
theorem ptpStep_pt' {n j : γ → ℕ} {P : γ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hj : ComputableTidilyInPolyTime j encIn encUnary)
    (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => ptpStep (n x) (j x) (P x)) encIn encProg := by
  unfold ptpStep
  refine pcomp_pt' (ppair_pt' (wireRange_pt (by fun_prop)) hP)
    (pcomp_pt' (ppair_pt' (wireTab_pt (by fun_prop) (by fun_prop))
      (pcomp_pt' (wireTab_pt (by fun_prop) ?_) (mPreparedQuotientProduct_pt.comp hn)))
      (wireRange_pt (by fun_prop)))
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' (by fun_prop)
    (by fun_prop)) (by fun_prop) (by fun_prop)
theorem sz_ptpStep (n j : ℕ) (P : List Instr) : sz (ptpStep n j P) ≤ sz (ptpStep n j []) + 1 * sz P := by
  simp only [ptpStep, pcomp, ppair, sz_append, sz_nil]; omega
theorem mPreparedTargetPowers_pt' {n k : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPreparedTargetPowers (n x) (k x)) encIn encProg := by
  have e : (fun x => mPreparedTargetPowers (n x) (k x)) = fun x =>
      ((List.range (k x)).map fun j => (n x, j)).foldl (fun P a => ptpStep a.1 a.2 P)
        [.wire ((List.range ((0 + 1) * n x)).map (n x + n x + ·))] :=
    funext fun x => mPreparedTargetPowers_fold _ _
  rw [e]
  refine linFold_pt (k := fun _ => 1) (K := fun _ => 1)
    (ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hk) (by fun_prop))
    (wireTab_pt (by fun_prop) (by fun_prop))
    (ptpStep_pt' (by fun_prop) (by fun_prop) (by fun_prop)) (fun a P => sz_ptpStep _ _ _)
    (fun _ => le_rfl) (PolyBounded.const 1) (fun x => le_of_eq (List.prod_eq_one (by simp)))
theorem mTargetPowersCircuit_pt' {n k : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hk : ComputableTidilyInPolyTime k encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mTargetPowersCircuit (n x) (k x)) encIn encProg :=
  pcomp_pt' (ppair_pt' (pcomp_pt' (wireRange_pt hn) (mMonicPrepare_pt.comp hn))
    (wireTab_pt hn (by fun_prop))) (mPreparedTargetPowers_pt' hn hk)
theorem mDigitTargetsCircuit_pt' {n : γ → ℕ} {es : γ → List ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => mDigitTargetsCircuit (n x) (es x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => pcomp (mTargetPowersCircuit (n x) (es x).sum)
    [.wire ((List.range ((es x).length * n x)).map fun m =>
      ((es x).take (m / n x)).sum * n x + m % n x)]) encIn encProg
  refine pcomp_pt' (mTargetPowersCircuit_pt' hn (listSum_pt' hes))
    (wireTab_pt (mul_pt (length_pt' hes) hn) ?_)
  have hs : ComputableTidilyInPolyTime (fun p : γ × ℕ => ((es p.1).take (p.2 / n p.1)).sum)
      (encPair encIn encUnary) encUnary :=
    listSum_pt' (ComputableTidilyInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop))
  exact add_pt (mul_pt hs (by fun_prop)) (by fun_prop)
theorem mQuotientFactorOne_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mQuotientFactorOne (n x)) encIn encProg := by
  unfold mQuotientFactorOne
  exact pcomp_pt' (pbundleR_pt hn (ComputableTidilyInPolyTime.ite_decide (decEq_pt (by fun_prop)
    (ComputableTidilyInPolyTime.const 0)) (cP _) (cP _))) (wireRange_pt hn)
theorem mQuotientFactorProductStep_pt' {a n : γ → ℕ} {sel f : γ → List ℕ}
    (ha : ComputableTidilyInPolyTime a encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hsel : ComputableTidilyInPolyTime sel encIn (encList encUnary))
    (hf : ComputableTidilyInPolyTime f encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => mQuotientFactorProductStep (a x) (n x) (sel x) (f x)) encIn
      encProg := by
  unfold mQuotientFactorProductStep
  refine pcomp_pt' (wireTab_pt (by fun_prop) ?_) (mPreparedQuotientProduct_pt.comp hn)
  refine ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' (by fun_prop)
    (by fun_prop)) (listGetD_pt' 0 (by fun_prop) (by fun_prop)) ?_
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' (by fun_prop)
    (by fun_prop)) (listGetD_pt' 0 (by fun_prop) (by fun_prop)) (by fun_prop)
def pfStep (a n : ℕ) (sel t : List ℕ) (P : List Instr) : List Instr :=
  pcomp (ppair [.wire (List.range a)] P) (mQuotientFactorProductStep a n sel t)
theorem mPreparedFactorProduct_fold (a n : ℕ) (sel : List ℕ) (ts : List (List ℕ)) :
    mPreparedFactorProduct a n sel ts =
      (ts.reverse.map fun t => ((a, n), (sel, t))).foldl
        (fun P e => pfStep e.1.1 e.1.2 e.2.1 e.2.2 P) (mQuotientFactorOne n) := by
  rw [List.foldl_map, List.foldl_reverse]
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.foldr_cons, ← ih]; rfl
theorem mPreparedFactorProduct_pt' {a n : γ → ℕ} {sel : γ → List ℕ} {ts : γ → List (List ℕ)}
    (ha : ComputableTidilyInPolyTime a encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hsel : ComputableTidilyInPolyTime sel encIn (encList encUnary))
    (hts : ComputableTidilyInPolyTime ts encIn (encList (encList encUnary))) :
    ComputableTidilyInPolyTime (fun x => mPreparedFactorProduct (a x) (n x) (sel x) (ts x)) encIn
      encProg := by
  have e : (fun x => mPreparedFactorProduct (a x) (n x) (sel x) (ts x)) = fun x =>
      ((ts x).reverse.map fun t => ((a x, n x), (sel x, t))).foldl
        (fun P e => pfStep e.1.1 e.1.2 e.2.1 e.2.2 P) (mQuotientFactorOne (n x)) :=
    funext fun x => mPreparedFactorProduct_fold _ _ _ _
  rw [e]
  have hl : ComputableTidilyInPolyTime (fun x => (ts x).reverse.map fun t => ((a x, n x), (sel x, t)))
      encIn (encList (encPair (encPair encUnary encUnary) (encPair (encList encUnary) (encList encUnary)))) :=
    ComputableTidilyInPolyTime.mapWithInput
      ((ComputableTidilyInPolyTime.listReverse (encList encUnary)).comp hts) (by fun_prop)
  have hF : ComputableTidilyInPolyTime
      (fun q : List Instr × ((ℕ × ℕ) × (List ℕ × List ℕ)) => pfStep q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2 q.1)
      (encPair encProg (encPair (encPair encUnary encUnary) (encPair (encList encUnary) (encList encUnary))))
      encProg :=
    pcomp_pt' (ppair_pt' (wireRange_pt (by fun_prop)) (by fun_prop))
      (mQuotientFactorProductStep_pt' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  refine linFold_pt (k := fun _ => 1) (K := fun _ => 1) hl (mQuotientFactorOne_pt' hn) hF ?_
    (fun _ => le_rfl) (PolyBounded.const 1) (fun x => le_of_eq (List.prod_eq_one (by simp)))
  intro e P
  simp only [pfStep, pcomp, ppair, sz_append, sz_nil]; omega
theorem mPreparedDyadicFactor_pt' {n d i : γ → ℕ} {r ε : γ → List ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hi : ComputableTidilyInPolyTime i encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn (encList encUnary))
    (hε : ComputableTidilyInPolyTime ε encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => mPreparedDyadicFactor (n x) (d x) (r x) (ε x) (i x)) encIn
      encProg := by
  unfold mPreparedDyadicFactor
  have hεi : ComputableTidilyInPolyTime (fun x => (ε x).getD (i x) 0) encIn encUnary :=
    listGetD_pt' 0 hε hi
  have hri : ComputableTidilyInPolyTime (fun x => (r x).getD (i x) 0) encIn encUnary :=
    listGetD_pt' 0 hr hi
  refine ComputableTidilyInPolyTime.ite_decide (decEq_pt hεi (ComputableTidilyInPolyTime.const 0))
    (mQuotientFactorOne_pt' hn) ?_
  refine pcomp_pt' (wireTab_pt (by fun_prop) ?_)
    (pcomp_pt' (mPreparedTargetPowers_pt' hn (add_pt hri (ComputableTidilyInPolyTime.const 1)))
      (wireTab_pt hn ?_))
  · exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' (by fun_prop)
      (by fun_prop)) (by fun_prop) (by fun_prop)
  · have hc : ComputableTidilyInPolyTime (fun p : γ × ℕ => if (ε p.1).getD (i p.1) 0 = 2 then 1 else 0)
        (encPair encIn encUnary) encUnary :=
      ComputableTidilyInPolyTime.ite_decide (decEq_pt (hεi.comp (ComputableTidilyInPolyTime.fst _ _))
        (ComputableTidilyInPolyTime.const 2)) (ComputableTidilyInPolyTime.const 1)
        (ComputableTidilyInPolyTime.const 0)
    exact add_pt (mul_pt (add_pt (hri.comp (ComputableTidilyInPolyTime.fst _ _)) hc) (by fun_prop))
      (by fun_prop)
theorem mDyadicProductCircuit_pt' {n d : γ → ℕ} {r ε : γ → List ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hd : ComputableTidilyInPolyTime d encIn encUnary)
    (hr : ComputableTidilyInPolyTime r encIn (encList encUnary))
    (hε : ComputableTidilyInPolyTime ε encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => mDyadicProductCircuit (n x) (d x) (r x) (ε x)) encIn encProg := by
  have hts : ComputableTidilyInPolyTime (fun x => (List.range (d x)).map fun i =>
      (List.range (n x)).map fun j => n x + n x + (i * n x + j)) encIn (encList (encList encUnary)) :=
    ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hd)
      (tab_pt (by fun_prop) (by fun_prop))
  have hfac : ComputableTidilyInPolyTime (fun x => mPreparedDyadicFactors (n x) (d x) (r x) (ε x)) encIn
      encProg :=
    pbundleR_pt hd (mPreparedDyadicFactor_pt' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hprod : ComputableTidilyInPolyTime (fun x => mPreparedDyadicProduct (n x) (d x) (r x) (ε x)) encIn
      encProg :=
    pcomp_pt' (ppair_pt' (wireRange_pt (by fun_prop)) hfac)
      (mPreparedFactorProduct_pt' (by fun_prop) hn
        (ComputableTidilyInPolyTime.range.comp (by fun_prop)) hts)
  exact pcomp_pt' (ppair_pt' (pcomp_pt' (wireRange_pt hn) (mMonicPrepare_pt.comp hn))
    (wireTab_pt (by fun_prop) (by fun_prop))) hprod
def dsum (ds : List ℕ) (e : ℕ) : ℕ :=
  (ds.foldl (fun st d => (st.1 / d, st.2 + st.1 % d)) (e, 0)).2
theorem dsum_aux (ds : List ℕ) : ∀ (e acc : ℕ),
    (ds.foldl (fun st d => (st.1 / d, st.2 + st.1 % d)) (e, acc)).2 = acc + (MixedRadix.digits ds e).sum := by
  induction ds with
  | nil => intro e acc; simp [MixedRadix.digits]
  | cons d ds ih => intro e acc; simp only [List.foldl_cons, MixedRadix.digits, List.sum_cons]; rw [ih]; ring
theorem sourceShiftL_eq (ds : List ℕ) (e : ℕ) : sourceShiftL ds e = digitDegreeL ds - dsum ds e := by
  rw [sourceShiftL, dsum, dsum_aux, Nat.zero_add]
theorem dsum_pt' {ds : γ → List ℕ} {e : γ → ℕ}
    (hds : ComputableTidilyInPolyTime ds encIn (encList encUnary))
    (he : ComputableTidilyInPolyTime e encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => dsum (ds x) (e x)) encIn encUnary := by
  have h := ComputableTidilyInPolyTime.foldlWith_of_bounded_growth (par := fun x : γ => x)
    (encP := encIn) (encB := encPair encUnary encUnary) (encA := encUnary) (encL := encList encUnary)
    (list := ds) (init := fun x => (e x, 0))
    (step := fun (_ : γ) (st : ℕ × ℕ) (d : ℕ) => (st.1 / d, st.2 + st.1 % d))
    ComputableTidilyInPolyTime.id' hds (by fun_prop) (by fun_prop) (growth := fun _ => 0)
    (PolyBounded.const 0) (fun x st d _ => by
      simp only [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp; omega
      · have h1 := Nat.div_add_mod st.1 d
        have h2 : st.1 / d ≤ d * (st.1 / d) := Nat.le_mul_of_pos_left _ hd
        omega)
  exact (ComputableTidilyInPolyTime.snd' h)
def srcG (S : ℕ) (ds : List ℕ) : List Instr :=
  mPartialWire S ((List.range (S * digitPrecisionL ds)).map fun m =>
    if m % digitPrecisionL ds = sourceShiftL ds (m / digitPrecisionL ds)
    then m / digitPrecisionL ds else S)
theorem digitDegreeL_pt' {ds : γ → List ℕ} (hds : ComputableTidilyInPolyTime ds encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => digitDegreeL (ds x)) encIn encUnary :=
  listSum_pt' (ComputableTidilyInPolyTime.mapWithInput hds (by fun_prop))
theorem srcG_pt' {S : γ → ℕ} {ds : γ → List ℕ} (hS : ComputableTidilyInPolyTime S encIn encUnary)
    (hds : ComputableTidilyInPolyTime ds encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => srcG (S x) (ds x)) encIn encProg := by
  have hP : ComputableTidilyInPolyTime (fun x => digitPrecisionL (ds x)) encIn encUnary :=
    add_pt (digitDegreeL_pt' hds) (ComputableTidilyInPolyTime.const 1)
  unfold srcG
  refine mPartialWire_pt' hS (tab_pt (mul_pt hS hP) ?_)
  have hP' : ComputableTidilyInPolyTime (fun p : γ × ℕ => digitPrecisionL (ds p.1)) (encPair encIn encUnary)
      encUnary := hP.comp (ComputableTidilyInPolyTime.fst _ _)
  have hq : ComputableTidilyInPolyTime (fun p : γ × ℕ => p.2 / digitPrecisionL (ds p.1))
      (encPair encIn encUnary) encUnary :=
    unary_div_pt.comp ((ComputableTidilyInPolyTime.snd _ _).prod hP')
  have hsh : ComputableTidilyInPolyTime (fun p : γ × ℕ => sourceShiftL (ds p.1) (p.2 / digitPrecisionL (ds p.1)))
      (encPair encIn encUnary) encUnary := by
    have e : (fun p : γ × ℕ => sourceShiftL (ds p.1) (p.2 / digitPrecisionL (ds p.1))) = fun p =>
        digitDegreeL (ds p.1) - dsum (ds p.1) (p.2 / digitPrecisionL (ds p.1)) :=
      funext fun p => sourceShiftL_eq _ _
    rw [e]
    exact sub_pt ((digitDegreeL_pt' hds).comp (ComputableTidilyInPolyTime.fst _ _))
      (dsum_pt' (hds.comp (ComputableTidilyInPolyTime.fst _ _)) hq)
  exact ComputableTidilyInPolyTime.ite_decide
    (decEq_pt (unary_mod_pt.comp ((ComputableTidilyInPolyTime.snd _ _).prod hP')) hsh) hq
    (hS.comp (ComputableTidilyInPolyTime.fst _ _))
end
theorem esOK_pow_le {N : ℕ} {es : List ℕ} (h : esOK N es = true) {e : ℕ} (he : e ≤ es.sum) :
    2 ^ e ≤ N + 1 := by
  rw [esOK_iff] at h
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (h.trans (by omega))
def capR (N : ℕ) (es : List ℕ) : List ℕ := es.map fun e => cpowN 2 e (N + 1)
theorem capR_eq {N : ℕ} {es : List ℕ} (h : esOK N es = true) : capR N es = dyadicRadicesL es := by
  unfold capR dyadicRadicesL
  refine List.map_congr_left (fun e he => cpowN_eq (esOK_pow_le h (List.le_sum_of_mem he)))
theorem capR_pt' {γ : Type} {encIn : γ ↪ List Bool} {N : γ → ℕ} {es : γ → List ℕ}
    (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => capR (N x) (es x)) encIn (encList encUnary) :=
  ComputableTidilyInPolyTime.mapWithInput hes (by fun_prop)
theorem mDeformedTargetCircuit_pt :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ × ℕ => mDeformedTargetCircuit x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encProg :=
  mDeformedTargetCircuit_pt' (by fun_prop) (by fun_prop) (by fun_prop)
theorem mDyadicProductCircuit_pt :
    ComputableTidilyInPolyTime
      (fun x : ℕ × ℕ × List ℕ × List ℕ => mDyadicProductCircuit x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encList encUnary)))) encProg :=
  mDyadicProductCircuit_pt' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
theorem mSourceCircuit_pt :
    ComputableTidilyInPolyTime (fun x : ℕ × List ℕ => if esOK x.1 x.2 then mSourceCircuit x.2 else [])
      (encPair encUnary (encList encUnary)) encProg := by
  have e : (fun x : ℕ × List ℕ => if esOK x.1 x.2 then mSourceCircuit x.2 else []) = fun x =>
      if esOK x.1 x.2 then srcG (cpowN 2 x.2.sum (x.1 + 1)) (capR x.1 x.2) else [] := by
    funext x
    split_ifs with h
    · rw [two_pow_sum_eq h, capR_eq h]; rfl
    · rfl
  rw [e]
  exact ComputableTidilyInPolyTime.cond (esOK_pt' (by fun_prop) (by fun_prop))
    (srcG_pt' (cpowN_pt' (by fun_prop) (listSum_pt' (by fun_prop)) (by fun_prop))
      (capR_pt' (by fun_prop) (by fun_prop))) (cP _)
end AlmostLinearModComp.Composition.PF
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
def truncatedHankelInput (n L : ℕ) :
    Circuit (Fin n ⊕ (Fin n × Fin L)) ((Fin n ⊕ Fin n) × Fin L) :=
  Circuit.partialWire fun p : (Fin n ⊕ Fin n) × Fin L =>
    match p.1 with
    | .inl i => if p.2.val = 0 then some (.inl i) else none
    | .inr i => some (.inr (i, p.2))
noncomputable def truncatedHankelCircuit (n L : ℕ) :
    Circuit (Fin n ⊕ (Fin n × Fin L)) (Fin n × Fin L) :=
  .comp (truncatedHankelInput n L)
    (truncatedLift.{u} L (hankelProductCircuit.{u} n))
theorem truncatedHankelCircuit_cost_le (n L : ℕ) :
    (truncatedHankelCircuit.{u} n L).cost ≤
      (L + (fastMultiplier.{u} L).cost) *
        ((fastSeriesInverse.{u} n).cost + (fastMultiplier.{u} n).cost) := by
  simp only [truncatedHankelCircuit, truncatedHankelInput, Circuit.comp_cost, Circuit.partialWire_cost,
    Nat.zero_add]
  simpa only [hankelProductCircuit_cost] using
    truncatedLift_cost_le L (hankelProductCircuit.{u} n)
theorem truncatedHankelCircuit_constantBits (n L : ℕ) :
    (truncatedHankelCircuit.{u} n L).constantBits =
      (hankelProductCircuit.{u} n).constantBits +
        (fastMultiplier.{u} L).circuit.constantBits *
          (hankelProductCircuit.{u} n).multiplications := by
  simp [truncatedHankelCircuit, truncatedLift_constantBits,
    truncatedHankelInput, Circuit.partialWire_constantBits]
theorem truncatedHankelCircuit_correct {R : Type u} [CommRing R]
    (n L : ℕ) (a : Fin n → R) (x : Block n L → R) :
    quotientBlock ((truncatedHankelCircuit.{u} n L).eval (Sum.elim a x)) =
      hankel (monicPolynomial n (fun i =>
        (algebraMap R (TruncatedRing R L)) (a i))) n *ᵥ quotientBlock x := by
  classical
  funext i
  change toTruncated (fun j : Fin L =>
      (truncatedHankelCircuit.{u} n L).eval (Sum.elim a x) (i, j)) = _
  simp only [truncatedHankelCircuit, Circuit.eval_comp_function]
  rw [Circuit.truncatedLift_correct]
  have hinput :
      (fun k : Fin n ⊕ Fin n =>
        toTruncated (fun j : Fin L =>
          (truncatedHankelInput n L).eval (Sum.elim a x) (k, j))) =
        Sum.elim
          (fun t : Fin n => (algebraMap R (TruncatedRing R L)) (a t))
          (fun t : Fin n => toTruncated (fun j : Fin L => x (t, j))) := by
    funext k
    cases k with
    | inl t =>
        have hcoeff :
            (fun j : Fin L =>
              (truncatedHankelInput n L).eval (Sum.elim a x) (.inl t, j)) =
            (fun j : Fin L => if j.val = 0 then a t else 0) := by
          funext j
          by_cases hj : j.val = 0 <;>
            simp [truncatedHankelInput, Circuit.partialWire_eval, hj]
        rw [hcoeff]
        exact toTruncated_constant (a t)
    | inr t =>
        have hcoeff :
            (fun j : Fin L =>
              (truncatedHankelInput n L).eval (Sum.elim a x) (.inr t, j)) =
            (fun j : Fin L => x (t, j)) := by
          funext j
          simp [truncatedHankelInput, Circuit.partialWire_eval]
        rw [hcoeff]
        rfl
  rw [hinput]
  change (hankelProductCircuit.{u} n).eval
      (Sum.elim (fun t => (algebraMap R (TruncatedRing R L)) (a t))
        (fun t => toTruncated (fun j : Fin L => x (t, j)))) i = _
  rw [hankelProductCircuit_correct]
  rfl
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF DivisionFree DivisionFree.PolynomialArithmetic
open AlmostLinear AlmostLinear.Hensel
def mHankelSolveCircuit (n : ℕ) : List Instr :=
  pcomp
    (ppair (pcomp [.wire (List.range n)] (mReverseMonicPrefix n))
      [.wire ((List.range n).map fun i => n + i)])
    (pcomp [.wire (List.range (2 * n))] (pcomp (mFastMultiplier n) (mReverseVector n)))
theorem mHankelSolveCircuit_rep (n : ℕ) :
    PRep (mHankelSolveCircuit n) (hankelSolveCircuit.{0} n) (en (Bool × Fin n)) (en (Fin n)) := by
  unfold mHankelSolveCircuit hankelSolveCircuit
  refine rep_comp (eJ := en (Fin n ⊕ Fin n))
    (rep_pair (rep_comp (rep_wire_range _ _ _ _ rfl (fun i => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))
      (mReverseMonicPrefix_rep n)) (rep_wire_map _ _ _ _ (fun i => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))) ?_
  refine rep_comp (rep_wire_range _ _ _ _ rfl (fun x => ?_))
    (rep_comp (mFastMultiplier_rep n) (mReverseVector_rep n))
  obtain ⟨b, i⟩ := x
  cases b <;> (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
def mHenselBase (cP n : ℕ) (selectModulus : ℕ → ℕ) : List Instr :=
  pcomp [.wire ((List.range (2 * n)).map fun k => if k < n then selectModulus k else cP + (k - n))]
    (pcomp (mHankelSolveCircuit n) [.wire (List.range (n * 1))])
theorem mHenselBase_rep {P : Type} [HasEnum P] (n : ℕ) (selectModulus : Fin n → P)
    (sm : ℕ → ℕ) (hsm : ∀ i : Fin n, sm (en (Fin n) i).val = (en P (selectModulus i)).val) :
    PRep (mHenselBase (HasEnum.card P) n sm) (henselBase.{0} n selectModulus)
      (en (P ⊕ Block n 1)) (en (Block n 1)) := by
  unfold mHenselBase henselBase
  refine rep_comp (rep_wire_map _ _ _ _ (fun x => ?_))
    (rep_comp (mHankelSolveCircuit_rep n) (rep_wire_range _ _ _ _ rfl (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))))
  obtain ⟨b, i⟩ := x
  have hi := i.isLt
  have := hsm i
  cases b
  · simp only [en_fin] at this
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, this]) <;> (try ring_nf) <;> (try omega)))
  · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
def mPreparedHankelProduct (n : ℕ) : List Instr :=
  pcomp [.wire ((List.range (2 * n)).map fun k => if k < n then k else n + (n - 1 - (k - n)))]
    (mFastMultiplier n)
theorem mPreparedHankelProduct_rep (n : ℕ) :
    PRep (mPreparedHankelProduct n) (preparedHankelProduct.{0} n) (en (Fin n ⊕ Fin n))
      (en (Fin n)) := by
  unfold mPreparedHankelProduct preparedHankelProduct
  refine rep_comp (rep_wire_map _ _ _ _ (fun x => ?_)) (mFastMultiplier_rep n)
  obtain ⟨b, i⟩ := x
  have hi := i.isLt
  cases b <;> (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, Fin.rev]) <;> (try ring_nf) <;> (try omega)))
def mHankelProductCircuit (n : ℕ) : List Instr :=
  pcomp
    (ppair (pcomp [.wire (List.range n)] (pcomp (mMonicPrepare n)
        [.wire ((List.range n).map fun i => n + i)]))
      [.wire ((List.range n).map fun i => n + i)])
    (mPreparedHankelProduct n)
theorem mHankelProductCircuit_rep (n : ℕ) :
    PRep (mHankelProductCircuit n) (hankelProductCircuit.{0} n) (en (Fin n ⊕ Fin n))
      (en (Fin n)) := by
  unfold mHankelProductCircuit hankelProductCircuit
  exact rep_comp (rep_pair (rep_comp (rep_wire_range _ _ _ _ rfl (fun i => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))
    (rep_comp (mMonicPrepare_rep n) (rep_wire_map _ _ _ _ (fun i => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))))
    (rep_wire_map _ _ _ _ (fun i => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))) (mPreparedHankelProduct_rep n)
def thiTable (n L : ℕ) : List ℕ :=
  (List.range ((n + n) * L)).map fun k =>
    if k / L < n then (if k % L = 0 then k / L else n + n * L) else n + ((k / L - n) * L + k % L)
def mTruncatedHankelInput (n L : ℕ) : List Instr := mPartialWire (n + n * L) (thiTable n L)
theorem mTruncatedHankelInput_rep (n L : ℕ) :
    PRep (mTruncatedHankelInput n L) (truncatedHankelInput n L) (en (Fin n ⊕ (Fin n × Fin L)))
      (en ((Fin n ⊕ Fin n) × Fin L)) := by
  unfold mTruncatedHankelInput truncatedHankelInput
  refine mPartialWire_rep (I := Fin n ⊕ (Fin n × Fin L)) _ _ (by simp [thiTable]) (fun o => ?_)
  have hk : (en ((Fin n ⊕ Fin n) × Fin L) o).val < (n + n) * L := en_lt o
  rw [thiTable, List.getElem?_map, List.getElem?_range hk]
  obtain ⟨x, j⟩ := o
  have hj := j.isLt
  rcases x with i | i
  · have hi := i.isLt
    have hL : 0 < L := by omega
    by_cases h0 : j.val = 0
    · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, h0, Nat.mul_div_cancel_left _ hL]) <;> (try ring_nf) <;> (try omega)))
    · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, h0]) <;> (try ring_nf) <;> (try omega)))
  · have hi := i.isLt
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
def mTruncatedHankelCircuit (n L : ℕ) : List Instr :=
  pcomp (mTruncatedHankelInput n L) (mTruncatedLift L (mHankelProductCircuit n))
theorem mTruncatedHankelCircuit_rep (n L : ℕ) :
    PRep (mTruncatedHankelCircuit n L) (truncatedHankelCircuit.{0} n L)
      (en (Fin n ⊕ (Fin n × Fin L))) (en (Fin n × Fin L)) := by
  unfold mTruncatedHankelCircuit truncatedHankelCircuit
  exact rep_comp (mTruncatedHankelInput_rep n L)
    (mTruncatedLift_rep L (mHankelProductCircuit_rep n))
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF DivisionFree DivisionFree.PolynomialArithmetic
open AlmostLinear AlmostLinear.Hensel
def miTable (cP cΓ cB L q : ℕ) (sd : ℕ → ℕ) : List ℕ :=
  (List.range ((cΓ + cB) * q)).map fun k =>
    if k / q < cΓ then (if k % q < L then sd (k / q * L + k % q) else cP + cB * q)
    else cP + ((k / q - cΓ) * q + k % q)
def mMomentInputs (cP cΓ cB L q : ℕ) (selectData : ℕ → ℕ) : List Instr :=
  mPartialWire (cP + cB * q) (miTable cP cΓ cB L q selectData)
theorem mMomentInputs_rep {P Γ Β : Type} [Fintype P] [Fintype Β] [HasEnum P] [HasEnum Γ]
    [HasEnum Β] (L q : ℕ) (selectData : Γ × Fin L → P) (sd : ℕ → ℕ)
    (hsd : ∀ x, sd (en (Γ × Fin L) x).val = (en P (selectData x)).val) :
    PRep (mMomentInputs (HasEnum.card P) (HasEnum.card Γ) (HasEnum.card Β) L q sd)
      (momentInputs (Β := Β) L q selectData) (en (P ⊕ (Β × Fin q))) (en ((Γ ⊕ Β) × Fin q)) := by
  unfold mMomentInputs momentInputs
  refine mPartialWire_rep (I := P ⊕ (Β × Fin q)) _ _ (by simp [miTable]) (fun o => ?_)
  have hk : (en ((Γ ⊕ Β) × Fin q) o).val < (HasEnum.card Γ + HasEnum.card Β) * q := en_lt o
  rw [miTable, List.getElem?_map, List.getElem?_range hk]
  obtain ⟨x, j⟩ := o
  have hj := j.isLt
  rcases x with γ | β
  · have hγ := en_lt γ
    by_cases hL : j.val < L
    · have h1 : sd ((en Γ γ).val * L + j.val) = (en P (selectData (γ, ⟨j.val, hL⟩))).val := by
        rw [← hsd]; congr 1; rw [en_pair]; rfl
      (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, hL, h1]) <;> (try ring_nf) <;> (try omega)))
    · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, hL]) <;> (try ring_nf) <;> (try omega)))
  · have hβ := en_lt β
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
def mScatteredPairCircuit (cΓ cB W : ℕ) (f g : ℕ → ℕ) : List Instr :=
  pcomp
    (ppair (pcomp [.wire (List.range cΓ)] (mScatter cΓ W f))
      (pcomp [.wire ((List.range cB).map fun i => cΓ + i)] (mScatter cB W g)))
    (pcomp (pbundle ((List.range (2 * W)).map fun k => [.wire [k]]))
      [.wire (List.range (2 * W))])
theorem mScatteredPairCircuit_rep {Γ Β : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β]
    [DecidableEq Β] [HasEnum Γ] [HasEnum Β] {W : ℕ} (f : Γ → Fin W) (g : Β → Fin W)
    (f' g' : ℕ → ℕ) (hf : ∀ i, f' (en Γ i).val = (f i).val)
    (hg : ∀ i, g' (en Β i).val = (g i).val) :
    PRep (mScatteredPairCircuit (HasEnum.card Γ) (HasEnum.card Β) W f' g')
      (scatteredPairCircuit f g) (en (Γ ⊕ Β)) (en (Bool × Fin W)) := by
  unfold mScatteredPairCircuit scatteredPairCircuit
  dsimp only
  refine rep_comp (rep_pair
    (rep_comp (rep_wire_range _ _ _ _ rfl (fun i => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))
      (mScatter_rep f f' (fun i => by simp only [en_fin]; exact hf i)))
    (rep_comp (rep_wire_map _ _ _ _ (fun i => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))
      (mScatter_rep g g' (fun i => by simp only [en_fin]; exact hg i)))) ?_
  refine rep_comp (rep_bundle (eO := FC.eUnit) (en (Bool × Fin W)) (fun k => [.wire [k]])
    (fun x => ?_)) (rep_wire_range _ _ _ _ rfl (fun x => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))))
  refine rep_wire' _ _ FC.eUnit _ rfl (fun u => ?_)
  obtain ⟨b, i⟩ := x
  cases b <;> (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
def mMomentProductCircuit (cΓ cB W : ℕ) (f g : ℕ → ℕ) : List Instr :=
  pcomp (mScatteredPairCircuit cΓ cB W f g) (mFastFullMultiplier W)
theorem mMomentProductCircuit_rep (R : Type) [CommRing R] {Γ Β : Type} [Fintype Γ]
    [DecidableEq Γ] [Fintype Β] [DecidableEq Β] [HasEnum Γ] [HasEnum Β] (W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W)
    (f' g' : ℕ → ℕ) (hf : ∀ i, f' (en Γ i).val = (f i).val)
    (hg : ∀ i, g' (en Β i).val = (g i).val) :
    PRep (mMomentProductCircuit (HasEnum.card Γ) (HasEnum.card Β) W f' g')
      (momentProductCircuit R W f g) (en (Γ ⊕ Β)) (en (Fin (2 * W))) := by
  unfold mMomentProductCircuit momentProductCircuit
  exact rep_comp (mScatteredPairCircuit_rep f g f' g' hf hg) (mFastFullMultiplier_rep W)
def mMomentLiftCircuit (cΓ cB cA q W : ℕ) (f g select : ℕ → ℕ) : List Instr :=
  pcomp (mTruncatedLift q (mMomentProductCircuit cΓ cB W f g))
    [.wire ((List.range (cA * q)).map fun k => select (k / q) * q + k % q)]
theorem mMomentLiftCircuit_rep (R : Type) [CommRing R] {Γ Β Α : Type} [Fintype Γ]
    [DecidableEq Γ] [Fintype Β] [DecidableEq Β] [HasEnum Γ] [HasEnum Β] [HasEnum Α] (q W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W) (select : Α → Fin (2 * W))
    (f' g' s' : ℕ → ℕ) (hf : ∀ i, f' (en Γ i).val = (f i).val)
    (hg : ∀ i, g' (en Β i).val = (g i).val) (hs : ∀ i, s' (en Α i).val = (select i).val) :
    PRep (mMomentLiftCircuit (HasEnum.card Γ) (HasEnum.card Β) (HasEnum.card Α) q W f' g' s')
      (momentLiftCircuit R q W f g select) (en ((Γ ⊕ Β) × Fin q)) (en (Α × Fin q)) := by
  unfold mMomentLiftCircuit momentLiftCircuit
  refine rep_comp (mTruncatedLift_rep q
    (mMomentProductCircuit_rep (TruncatedRing R q) W f g f' g' hf hg)) ?_
  refine rep_wire_map _ _ _ _ (fun x => ?_)
  obtain ⟨a, j⟩ := x
  have hj := j.isLt
  (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, hs]) <;> (try ring_nf) <;> (try omega)))
def mMomentActionCircuit (cP cΓ n L q W : ℕ) (selectData f g select : ℕ → ℕ) : List Instr :=
  pcomp (mMomentInputs cP cΓ n L q selectData) (mMomentLiftCircuit cΓ n n q W f g select)
theorem mMomentActionCircuit_rep (R : Type) [CommRing R] {P Γ : Type} [Fintype P] [Fintype Γ]
    [DecidableEq Γ] [HasEnum P] [HasEnum Γ] (n L q W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2 * W))
    (sd f' g' s' : ℕ → ℕ) (hsd : ∀ x, sd (en (Γ × Fin L) x).val = (en P (selectData x)).val)
    (hf : ∀ i, f' (en Γ i).val = (f i).val) (hg : ∀ i : Fin n, g' i.val = (g i).val)
    (hs : ∀ i : Fin n, s' i.val = (select i).val) :
    PRep (mMomentActionCircuit (HasEnum.card P) (HasEnum.card Γ) n L q W sd f' g' s')
      (Hensel.momentActionCircuit R n L q W selectData f g select)
      (en (P ⊕ Block n q)) (en (Block n q)) := by
  unfold mMomentActionCircuit Hensel.momentActionCircuit
  exact rep_comp (mMomentInputs_rep (Β := Fin n) L q selectData sd hsd)
    (mMomentLiftCircuit_rep R (Β := Fin n) (Α := Fin n) q W f g select f' g' s' hf
      (fun i => hg i) (fun i => hs i))
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinear
open Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
def gramMatrix (E H : Matrix ι ι R) : Matrix ι ι R := Eᵀ * H * E
theorem gramMatrix_isUnit (E H : Matrix ι ι R) (hE : IsUnit E) (hH : IsUnit H) :
    IsUnit (gramMatrix E H) := by
  exact (((Matrix.isUnit_transpose E).mpr hE).mul hH).mul hE
theorem coordinate_system_iff (E D H : Matrix ι ι R)
    (hE : IsUnit E) (hH : IsUnit H) (x p : ι → R) :
    gramMatrix E H *ᵥ x = (Eᵀ * H) *ᵥ (D *ᵥ p) ↔ E *ᵥ x = D *ᵥ p := by
  rw [gramMatrix, ← mulVec_mulVec]
  exact (mulVec_injective_of_isUnit (((Matrix.isUnit_transpose E).mpr hE).mul hH)).eq_iff
noncomputable def coordinateChange (E D : Matrix ι ι R) : Matrix ι ι R := E⁻¹ * D
theorem coordinateChange_correct (E D : Matrix ι ι R) (hE : IsUnit E) :
    E * coordinateChange E D = D := by
  rw [coordinateChange, ← mul_assoc, mul_nonsing_inv E ((isUnit_iff_isUnit_det E).mp hE),
    one_mul]
def applyChanges (changes : List (Matrix ι ι R)) (p : ι → R) : ι → R :=
  changes.foldr (fun T x => T *ᵥ x) p
theorem applyChanges_eq_product (changes : List (Matrix ι ι R)) (p : ι → R) :
    applyChanges changes p = changes.prod *ᵥ p := by
  induction changes with
  | nil => simp [applyChanges]
  | cons T Ts ih =>
    change T *ᵥ applyChanges Ts p = (T * Ts.prod) *ᵥ p
    rw [ih, mulVec_mulVec]
theorem append_change (changes : List (Matrix ι ι R)) (E D T : Matrix ι ι R)
    (hprefix : changes.prod = E) (hchange : E * T = D) :
    (changes ++ [T]).prod = D := by
  simpa [List.prod_append, hprefix] using hchange
theorem two_pass_evaluation (changes : List (Matrix ι ι R)) (E : Matrix ι ι R)
    (hprepared : changes.prod = E) (p : ι → R) :
    applyChanges changes p = E *ᵥ p := by
  rw [applyChanges_eq_product, hprepared]
theorem transposed_prefix (changes : List (Matrix ι ι R)) :
    (changes.reverse.map Matrix.transpose).prod = changes.prod.transpose := by
  induction changes with
  | nil => simp
  | cons T Ts ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih, transpose_mul]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
variable {P : Type} [Fintype P]
noncomputable def coordinateSolveCircuit (n : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q)) (q : ℕ)
    (rhs : Circuit (P ⊕ Block n q) (Block n q)) :
    Circuit (P ⊕ Block n q) (Block n q) :=
  .comp (.pair (.wire Sum.inl) rhs)
    (Hensel.solve n (henselBase.{u} n selectModulus) action q)
theorem coordinateSolveCircuit_cost (n q : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (rhs : Circuit (P ⊕ Block n q) (Block n q)) :
    (coordinateSolveCircuit.{u} n selectModulus action q rhs).cost = rhs.cost +
      (Hensel.solve n (henselBase.{u} n selectModulus) action q).cost := by
  simp [coordinateSolveCircuit]
theorem coordinateSolveCircuit_constantBits (n q : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (rhs : Circuit (P ⊕ Block n q) (Block n q)) :
    (coordinateSolveCircuit.{u} n selectModulus action q rhs).constantBits =
      rhs.constantBits +
        (Hensel.solve n (henselBase.{u} n selectModulus) action q).constantBits := by
  simp [coordinateSolveCircuit, Circuit.constantBits]
theorem coordinateSolveCircuit_eval {R : Type u} [CommRing R]
    (n q : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (rhs : Circuit (P ⊕ Block n q) (Block n q)) (d : P → R) (p : Block n q → R) :
    (coordinateSolveCircuit.{u} n selectModulus action q rhs).eval (Sum.elim d p) =
      (Hensel.solve n (henselBase.{u} n selectModulus) action q).eval
        (Sum.elim d (rhs.eval (Sum.elim d p))) := by
  simp only [coordinateSolveCircuit, Circuit.eval_comp_function, Circuit.eval_pair_function]
  rfl
theorem coordinateSolveCircuit_correct {R : Type u} [CommRing R]
    (n q : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (rhs : Circuit (P ⊕ Block n q) (Block n q)) (d : P → R)
    (G : Matrix (Fin n) (Fin n) R[X])
    (E D H : Matrix (Fin n) (Fin n) (Truncated R q))
    (hE : IsUnit E) (hH : IsUnit H)
    (hzero : G.map Polynomial.constantCoeff =
      hankel (monicPolynomial n (d ∘ selectModulus)) n)
    (haction : ∀ j v i k, (action j).eval (Sum.elim d v) (i, k) =
      ((G *ᵥ polynomialBlock v) i).coeff k.val)
    (hgram : quotientSystemMatrix G = gramMatrix E H)
    (hrhs : ∀ p, quotientBlock (rhs.eval (Sum.elim d p)) =
      (Eᵀ * H) *ᵥ (D *ᵥ quotientBlock p))
    (p : Block n q → R) :
    E *ᵥ quotientBlock
      ((coordinateSolveCircuit.{u} n selectModulus action q rhs).eval (Sum.elim d p)) =
      D *ᵥ quotientBlock p := by
  rw [coordinateSolveCircuit_eval]
  have hsol := Hensel.solve_correct G (henselBase.{u} n selectModulus) action d
    (fun b => henselBase_solves n selectModulus G d b hzero) haction q
      (rhs.eval (Sum.elim d p))
  have heq := (solves_iff_quotientEquation G _ _).mp hsol
  rw [hgram, hrhs] at heq
  exact (coordinate_system_iff E D H hE hH _ _).mp heq
theorem coordinateSolveCircuit_eq_coordinateChange {R : Type u} [CommRing R]
    (n q : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (rhs : Circuit (P ⊕ Block n q) (Block n q)) (d : P → R)
    (G : Matrix (Fin n) (Fin n) R[X])
    (E D H : Matrix (Fin n) (Fin n) (Truncated R q))
    (hE : IsUnit E) (hH : IsUnit H)
    (hzero : G.map Polynomial.constantCoeff =
      hankel (monicPolynomial n (d ∘ selectModulus)) n)
    (haction : ∀ j v i k, (action j).eval (Sum.elim d v) (i, k) =
      ((G *ᵥ polynomialBlock v) i).coeff k.val)
    (hgram : quotientSystemMatrix G = gramMatrix E H)
    (hrhs : ∀ p, quotientBlock (rhs.eval (Sum.elim d p)) =
      (Eᵀ * H) *ᵥ (D *ᵥ quotientBlock p))
    (p : Block n q → R) :
    quotientBlock
      ((coordinateSolveCircuit.{u} n selectModulus action q rhs).eval (Sum.elim d p)) =
      coordinateChange E D *ᵥ quotientBlock p := by
  apply Matrix.mulVec_injective_of_isUnit hE
  rw [Matrix.mulVec_mulVec, coordinateChange_correct E D hE]
  exact coordinateSolveCircuit_correct n q selectModulus action rhs d G E D H
    hE hH hzero haction hgram hrhs p
theorem coordinateSolveCircuit_cost_le (n q K : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, Circuit (P ⊕ Block n q) (Block n q))
    (rhs : Circuit (P ⊕ Block n q) (Block n q))
    (haction : ∀ j ≤ q, (action j).cost ≤ K*j) :
    (coordinateSolveCircuit.{u} n selectModulus action q rhs).cost ≤
      rhs.cost + q * ((fastMultiplier.{u} n).cost + (K+2*n)*Nat.clog 2 q) := by
  rw [coordinateSolveCircuit_cost]
  apply Nat.add_le_add_left
  simpa only [henselBase_cost, hankelSolveCircuit_cost] using
    Hensel.solve_cost_le n q K (henselBase.{u} n selectModulus) action haction
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix
open DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
abbrev DyadicBlock (S : Type*) [Semiring S] := ℕ × Polynomial S
def blockBits (bs : List (DyadicBlock S)) : ℕ := (bs.map Prod.fst).sum
noncomputable def blockDigitProduct : List (DyadicBlock S) → ℕ → S[X]
  | [], _ => 1
  | (r, z) :: bs, e => z ^ (e % 2 ^ r) * blockDigitProduct bs (e / 2 ^ r)
noncomputable def blockColumn (w : ℕ) : List (DyadicBlock S) → ℕ → ℕ → S[X]
  | [], _, e => X ^ (w * e)
  | (r, z) :: bs, h, e =>
      if h ≤ r then z ^ (e % 2 ^ h) * X ^ (w * 2 ^ h * (e / 2 ^ h))
      else z ^ (e % 2 ^ r) * blockColumn (w * 2 ^ r) bs (h - r) (e / 2 ^ r)
theorem blockDigitProduct_zero (bs : List (DyadicBlock S)) : blockDigitProduct bs 0 = 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rcases b with ⟨r, z⟩; simp [blockDigitProduct, ih]
theorem blockColumn_zero (w : ℕ) (bs : List (DyadicBlock S)) (e : ℕ) :
    blockColumn w bs 0 e = X ^ (w * e) := by
  cases bs with
  | nil => rfl
  | cons b bs => rcases b with ⟨r, z⟩; simp [blockColumn, Nat.mod_one]
theorem blockColumn_cons_of_le (w r h e : ℕ) (z : S[X]) (bs : List (DyadicBlock S))
    (hrh : r ≤ h) :
    blockColumn w ((r, z) :: bs) h e =
      z ^ (e % 2 ^ r) * blockColumn (w * 2 ^ r) bs (h - r) (e / 2 ^ r) := by
  by_cases hhr : h ≤ r
  · have h : h = r := by omega
    subst h
    simp [blockColumn, blockColumn_zero]
  · simp [blockColumn, hhr]
theorem blockColumn_full (w : ℕ) (bs : List (DyadicBlock S)) (h e : ℕ)
    (hh : blockBits bs ≤ h) (he : e < 2 ^ blockBits bs) :
    blockColumn w bs h e = blockDigitProduct bs e := by
  induction bs generalizing w h e with
  | nil =>
      have he0 : e = 0 := by simpa [blockBits] using he
      simp [blockColumn, blockDigitProduct, he0]
  | cons b bs ih =>
      rcases b with ⟨r, z⟩
      have hbits : blockBits ((r, z) :: bs) = r + blockBits bs := by simp [blockBits]
      rw [hbits] at hh he
      rw [blockColumn_cons_of_le w r h e z bs (by omega), blockDigitProduct]
      congr 1
      apply ih
      · omega
      · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ r)).2
        simpa [pow_add, Nat.mul_comm] using he
def BlocksSpecialize (φ : S →+* T) (w : ℕ) : List (DyadicBlock S) → Prop
  | [] => True
  | (r, z) :: bs => z.map φ = X ^ w ∧ BlocksSpecialize φ (w * 2 ^ r) bs
private theorem weighted_division (w e p : ℕ) :
    w * (e % p) + w * p * (e / p) = w * e := by
  calc
    _ = w * (e % p + p * (e / p)) := by ring
    _ = _ := by rw [Nat.mod_add_div]
theorem blockColumn_map (φ : S →+* T) (w : ℕ) (bs : List (DyadicBlock S))
    (hb : BlocksSpecialize φ w bs) (h e : ℕ) :
    (blockColumn w bs h e).map φ = X ^ (w * e) := by
  induction bs generalizing w h e with
  | nil => simp [blockColumn]
  | cons b bs ih =>
      rcases b with ⟨r, z⟩
      obtain ⟨hz, hbs⟩ := hb
      unfold blockColumn
      split_ifs with hhr
      · rw [Polynomial.map_mul, Polynomial.map_pow, hz,
          Polynomial.map_pow, Polynomial.map_X, ← pow_mul, ← pow_add,
          weighted_division]
      · rw [Polynomial.map_mul, Polynomial.map_pow, hz, ih _ hbs,
          ← pow_mul, ← pow_add, weighted_division]
noncomputable def deformedBlocks (L w : ℕ) :
    (es : List ℕ) → (Fin es.length → R[X]) → List (DyadicBlock (Truncated R L))
  | [], _ => []
  | r :: es, b => (r, productTarget L w (b 0)) ::
      deformedBlocks L (w * 2 ^ r) es (fun i => b i.succ)
theorem deformedBlocks_bits (L w : ℕ) (es : List ℕ) (b : Fin es.length → R[X]) :
    blockBits (deformedBlocks L w es b) = es.sum := by
  induction es generalizing w with
  | nil => rfl
  | cons r es ih =>
      change r + blockBits (deformedBlocks L (w * 2 ^ r) es (fun i => b i.succ)) = r + es.sum
      rw [ih]
theorem deformedBlocks_specialize (L : ℕ) (hL : 0 < L) (w : ℕ)
    (es : List ℕ) (b : Fin es.length → R[X]) :
    BlocksSpecialize (Truncated.constantTerm R L hL) w (deformedBlocks L w es b) := by
  induction es generalizing w with
  | nil => simp [BlocksSpecialize, deformedBlocks]
  | cons r es ih =>
      exact ⟨productTarget_constantTerm L hL w (b 0), ih _ _⟩
noncomputable def blockBasisMatrix (n : ℕ) (a : Fin n → S)
    (bs : List (DyadicBlock S)) (h : ℕ) : Matrix (Fin n) (Fin n) S :=
  fun i e => ((blockColumn 1 bs h e.val) %ₘ monicPolynomial n a).coeff i.val
theorem blockBasisMatrix_zero (n : ℕ) (a : Fin n → S) (bs : List (DyadicBlock S)) :
    blockBasisMatrix n a bs 0 = 1 := by
  classical
  nontriviality S
  ext i e
  have hrem : ((X : S[X]) ^ e.val) %ₘ monicPolynomial n a = X ^ e.val := by
    apply (Polynomial.modByMonic_eq_self_iff (monicPolynomial_monic n a)).2
    rw [Polynomial.degree_X_pow, monicPolynomial_degree]
    exact_mod_cast e.isLt
  simp only [blockBasisMatrix, blockColumn_zero, one_mul, hrem, Polynomial.coeff_X_pow]
  simp [Matrix.one_apply, Fin.ext_iff]
theorem blockBasisMatrix_map (φ : S →+* T) (n : ℕ) (a : Fin n → S)
    (bs : List (DyadicBlock S)) (hb : BlocksSpecialize φ 1 bs) (h : ℕ) :
    (blockBasisMatrix n a bs h).map φ = 1 := by
  classical
  nontriviality T
  have hmodulus : (monicPolynomial n a).map φ = monicPolynomial n (fun i => φ (a i)) := by
    simp [monicPolynomial, vectorPolynomial_map]
  ext i e
  change φ (((blockColumn 1 bs h e.val) %ₘ monicPolynomial n a).coeff i.val) = _
  rw [← Polynomial.coeff_map,
    Polynomial.map_modByMonic φ (monicPolynomial_monic n a), hmodulus,
    blockColumn_map φ 1 bs hb, one_mul]
  have hrem : ((X : T[X]) ^ e.val) %ₘ monicPolynomial n (fun i => φ (a i)) = X ^ e.val := by
    apply (Polynomial.modByMonic_eq_self_iff (monicPolynomial_monic n _)).2
    rw [Polynomial.degree_X_pow, monicPolynomial_degree]
    exact_mod_cast e.isLt
  rw [hrem, Polynomial.coeff_X_pow]
  simp [Matrix.one_apply, Fin.ext_iff]
noncomputable def basisChainMatrix (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    Matrix (Fin n) (Fin n) (Truncated R L) :=
  blockBasisMatrix n (fun i => algebraMap R (Truncated R L) (a i))
    (deformedBlocks L 1 es b) h
theorem basisChainMatrix_zero (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) : basisChainMatrix n L a es b 0 = 1 :=
  blockBasisMatrix_zero _ _ _
theorem basisChainMatrix_constantTerm (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    (basisChainMatrix n L a es b h).map (Truncated.constantTerm R L hL) = 1 :=
  blockBasisMatrix_map _ _ _ _ (deformedBlocks_specialize L hL 1 es b) h
theorem basisChainMatrix_isUnit (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    IsUnit (basisChainMatrix n L a es b h) := by
  apply Truncated.matrix_isUnit_of_constantTerm L hL
  exact basisChainMatrix_constantTerm n L hL a es b h
theorem basisChainMatrix_full (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (hn : n ≤ 2 ^ es.sum)
    (i e : Fin n) :
    basisChainMatrix n L a es b es.sum i e =
      (blockDigitProduct (deformedBlocks L 1 es b) e.val %ₘ
        monicPolynomial n (fun j => algebraMap R (Truncated R L) (a j))).coeff i.val := by
  unfold basisChainMatrix blockBasisMatrix
  rw [blockColumn_full]
  · rw [deformedBlocks_bits]
  · rw [deformedBlocks_bits]
    exact e.isLt.trans_le hn
noncomputable def basisChange (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    Matrix (Fin n) (Fin n) (Truncated R L) :=
  coordinateChange (basisChainMatrix n L a es b h) (basisChainMatrix n L a es b (h + 1))
theorem basisChange_correct (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    basisChainMatrix n L a es b h * basisChange n L a es b h =
      basisChainMatrix n L a es b (h + 1) :=
  coordinateChange_correct _ _ (basisChainMatrix_isUnit n L hL a es b h)
theorem basisChange_constantTerm (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    (basisChange n L a es b h).map (Truncated.constantTerm R L hL) = 1 := by
  have hc := congrArg (fun M : Matrix (Fin n) (Fin n) (Truncated R L) =>
    M.map (Truncated.constantTerm R L hL)) (basisChange_correct n L hL a es b h)
  simpa only [Matrix.map_mul, basisChainMatrix_constantTerm, one_mul] using hc
noncomputable def basisChanges (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    List (Matrix (Fin n) (Fin n) (Truncated R L)) :=
  (List.range h).map (basisChange n L a es b)
theorem basisChanges_product (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    (basisChanges n L a es b h).prod = basisChainMatrix n L a es b h := by
  induction h with
  | zero => simp [basisChanges, basisChainMatrix_zero]
  | succ h ih =>
      simp only [basisChanges, List.prod_range_succ] at *
      rw [ih, basisChange_correct n L hL a es b h]
theorem basisChain_evaluation (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (x : Fin n → Truncated R L) :
    applyChanges (basisChanges n L a es b h) x = basisChainMatrix n L a es b h *ᵥ x := by
  rw [applyChanges_eq_product, basisChanges_product n L hL a es b h]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R : Type*} [CommRing R]
def dyadicPosition (es : List ℕ) (i : Fin es.length) : Fin (dyadicRadices es).length :=
  Fin.cast (dyadicRadices_length es).symm i
def blockDigit (es : List ℕ) (e : ℕ) (i : Fin es.length) : ℕ :=
  finiteDigit (dyadicRadices es) e (dyadicPosition es i)
theorem deformedBlocks_digitProduct (L w : ℕ) (es : List ℕ)
    (b : Fin es.length → R[X]) (e : ℕ) :
    blockDigitProduct (deformedBlocks L w es b) e =
      ∏ i : Fin es.length,
        productTarget L (w * 2 ^ (es.take i.val).sum) (b i) ^ blockDigit es e i := by
  induction es generalizing w e with
  | nil => simp [deformedBlocks, blockDigitProduct]
  | cons r es ih =>
      rw [deformedBlocks, blockDigitProduct]
      simp only [List.length_cons]
      rw [Fin.prod_univ_succ, ih]
      simp only [Fin.val_zero, List.take_zero, List.sum_nil, pow_zero, Nat.mul_one]
      have hzero : blockDigit (r :: es) e 0 = e % 2 ^ r := by
        simp [blockDigit, finiteDigit, dyadicPosition, dyadicRadices, MixedRadix.digits]
        all_goals rfl
      rw [hzero]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hsucc : blockDigit (r :: es) e i.succ = blockDigit es (e / 2 ^ r) i := by
        simp [blockDigit, finiteDigit, dyadicPosition, dyadicRadices, MixedRadix.digits]
        all_goals rfl
      rw [hsucc]
      simp [pow_add, Nat.mul_assoc]
theorem deformedBlocks_digitProduct_finite (L : ℕ) (es : List ℕ)
    (b : Fin es.length → R[X]) (e : ℕ) :
    blockDigitProduct (deformedBlocks L 1 es b) e =
      ∏ i : Fin (dyadicRadices es).length,
        productTarget L (finiteWeight (dyadicRadices es) i)
          (b (Fin.cast (dyadicRadices_length es) i)) ^ finiteDigit (dyadicRadices es) e i := by
  rw [deformedBlocks_digitProduct]
  apply Fintype.prod_equiv (finCongr (dyadicRadices_length es).symm)
  intro i
  rw [finiteWeight_dyadicRadices]
  simp [dyadicWeightExponent, dyadicPosition, blockDigit]
theorem basisChainMatrix_eq_digitBasisMatrix (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (hn : n ≤ 2 ^ es.sum) :
    basisChainMatrix n L a es b es.sum =
      digitBasisMatrix n L (dyadicRadices es) a
        (fun i => b (Fin.cast (dyadicRadices_length es) i)) := by
  ext i e
  rw [basisChainMatrix_full n L a es b hn i e, deformedBlocks_digitProduct_finite]
  have hmodulus : (monicPolynomial n a).map (algebraMap R (Truncated R L)) =
      monicPolynomial n (fun j => algebraMap R (Truncated R L) (a j)) := by
    simp [monicPolynomial, vectorPolynomial_map]
  simp only [digitBasisMatrix, hmodulus]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
variable {S : Type*} [CommRing S]
noncomputable def activeBlockTarget : List (DyadicBlock S) → ℕ → S[X]
  | [], _ => 1
  | (r, z) :: bs, h => if h < r then z ^ (2 ^ h) else activeBlockTarget bs (h - r)
noncomputable def commonBlockColumn (w : ℕ) : List (DyadicBlock S) → ℕ → ℕ → S[X]
  | [], _, e => X ^ (w * e)
  | (r, z) :: bs, h, e =>
      if h < r then z ^ (e % 2 ^ h) * X ^ (w * 2 ^ (h + 1) * (e / 2 ^ (h + 1)))
      else z ^ (e % 2 ^ r) * commonBlockColumn (w * 2 ^ r) bs (h - r) (e / 2 ^ r)
private theorem bit_division (e h : ℕ) :
    e / 2 ^ h = e / 2 ^ h % 2 + 2 * (e / 2 ^ (h + 1)) := by
  have hdiv := Nat.mod_add_div (e / 2 ^ h) 2
  simpa only [Nat.div_div_eq_div_mul, ← pow_succ] using hdiv.symm
private theorem bit_remainder (e h : ℕ) :
    e % 2 ^ (h + 1) = e % 2 ^ h + 2 ^ h * (e / 2 ^ h % 2) := by
  rw [pow_succ, Nat.mod_mul]
theorem chainBit_lt_two (e h : ℕ) : e / 2 ^ h % 2 < 2 := Nat.mod_lt _ (by decide)
theorem blockColumn_adjacent (w : ℕ) (bs : List (DyadicBlock S)) (h e : ℕ)
    (hh : h < blockBits bs) :
    blockColumn w bs (h + 1) e =
        commonBlockColumn w bs h e * activeBlockTarget bs h ^ (e / 2 ^ h % 2) ∧
      blockColumn w bs h e =
        commonBlockColumn w bs h e * (X ^ (w * 2 ^ h)) ^ (e / 2 ^ h % 2) := by
  induction bs generalizing w h e with
  | nil => simp [blockBits] at hh
  | cons b bs ih =>
      rcases b with ⟨r, z⟩
      by_cases hhr : h < r
      · have hle : h ≤ r := by omega
        have hsucc : h + 1 ≤ r := by omega
        simp only [blockColumn, if_pos hle, if_pos hsucc, commonBlockColumn,
          activeBlockTarget, if_pos hhr]
        constructor
        · rw [bit_remainder, pow_add, pow_mul]
          ring
        · have hpow : (X : S[X]) ^ (w * 2 ^ h * (e / 2 ^ h)) =
              X ^ (w * 2 ^ (h + 1) * (e / 2 ^ (h + 1))) *
                (X ^ (w * 2 ^ h)) ^ (e / 2 ^ h % 2) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            nth_rw 1 [bit_division e h]
            rw [pow_succ]
            ring
          rw [hpow]
          ring
      · have hrh : r ≤ h := by omega
        have htail : h - r < blockBits bs := by
          simp only [blockBits, List.map_cons, List.sum_cons] at hh
          change h < r + blockBits bs at hh
          omega
        have hi := ih (w * 2 ^ r) (h - r) (e / 2 ^ r) htail
        have hpow : 2 ^ r * 2 ^ (h - r) = 2 ^ h := by
          rw [← pow_add, Nat.add_sub_of_le hrh]
        have hquot : e / 2 ^ r / 2 ^ (h - r) = e / 2 ^ h := by
          rw [Nat.div_div_eq_div_mul, hpow]
        have hw : w * 2 ^ r * 2 ^ (h - r) = w * 2 ^ h := by
          rw [Nat.mul_assoc, hpow]
        rw [blockColumn_cons_of_le w r (h + 1) e z bs (by omega),
          blockColumn_cons_of_le w r h e z bs hrh]
        simp only [commonBlockColumn, activeBlockTarget, if_neg hhr]
        rw [show h + 1 - r = (h - r) + 1 by omega, hi.1, hi.2, hquot, hw]
        constructor <;> ring
theorem activeBlockTarget_map {T : Type*} [CommRing T]
    (φ : S →+* T) (w : ℕ) (bs : List (DyadicBlock S))
    (hb : BlocksSpecialize φ w bs) (h : ℕ) (hh : h < blockBits bs) :
    (activeBlockTarget bs h).map φ = X ^ (w * 2 ^ h) := by
  induction bs generalizing w h with
  | nil => simp [blockBits] at hh
  | cons b bs ih =>
      rcases b with ⟨r, z⟩
      obtain ⟨hz, hbs⟩ := hb
      by_cases hhr : h < r
      · simp only [activeBlockTarget, if_pos hhr, Polynomial.map_pow, hz, pow_mul]
      · have hrh : r ≤ h := by omega
        have htail : h - r < blockBits bs := by
          change h < r + blockBits bs at hh
          omega
        rw [activeBlockTarget, if_neg hhr, ih _ hbs _ htail]
        congr 1
        rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hrh]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix
open DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
noncomputable def coefficientPairing (n : ℕ) (a : Fin n → S) (p q : S[X]) : S :=
  ((p * q) %ₘ monicPolynomial n a).coeff (n - 1)
theorem vectorPolynomial_coefficientPairing (n : ℕ) (a u v : Fin n → S) :
    coefficientPairing n a (vectorPolynomial n u) (vectorPolynomial n v) =
      ∑ i : Fin n, ∑ j : Fin n,
        u i * v j * hankel (monicPolynomial n a) n i j := by
  classical
  let ell : S[X] →ₗ[S] S :=
    (Polynomial.lcoeff S (n - 1)).comp (Polynomial.modByMonicHom (monicPolynomial n a))
  change ell (vectorPolynomial n u * vectorPolynomial n v) = _
  simp only [vectorPolynomial, Polynomial.ofFn_eq_sum_monomial,
    Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ell (monomial i.val (u i) * monomial j.val (v j)) =
    u i * v j * ell (X ^ (i.val + j.val))
  rw [monomial_mul_monomial, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul]
  rfl
theorem vectorPolynomial_remainder (n : ℕ) (a : Fin n → S) (p : S[X]) :
    vectorPolynomial n (fun i => (p %ₘ monicPolynomial n a).coeff i.val) =
      p %ₘ monicPolynomial n a := by
  nontriviality S
  apply vectorPolynomial_coefficients
  apply (Polynomial.degree_lt_iff_coeff_zero _ n).mp
  rw [← monicPolynomial_degree n a]
  exact Polynomial.degree_modByMonic_lt p (monicPolynomial_monic n a)
theorem coefficientPairing_in_coordinates (n : ℕ) (a : Fin n → S) (p q : S[X]) :
    coefficientPairing n a p q =
      ∑ i : Fin n, ∑ j : Fin n,
        (p %ₘ monicPolynomial n a).coeff i.val *
          (q %ₘ monicPolynomial n a).coeff j.val *
            hankel (monicPolynomial n a) n i j := by
  rw [← vectorPolynomial_coefficientPairing,
    vectorPolynomial_remainder, vectorPolynomial_remainder]
  exact congrArg (fun f : S[X] => f.coeff (n - 1)) (Polynomial.mul_modByMonic p q _)
noncomputable def polynomialMomentMatrix (n : ℕ) (a : Fin n → S)
    (p q : Fin n → S[X]) : Matrix (Fin n) (Fin n) S :=
  fun e f => coefficientPairing n a (p e) (q f)
noncomputable def polynomialColumnMatrix (n : ℕ) (a : Fin n → S)
    (p : Fin n → S[X]) : Matrix (Fin n) (Fin n) S :=
  fun i e => (p e %ₘ monicPolynomial n a).coeff i.val
theorem polynomialMomentMatrix_eq (n : ℕ) (a : Fin n → S) (p q : Fin n → S[X]) :
    polynomialMomentMatrix n a p q =
      (polynomialColumnMatrix n a p)ᵀ * hankel (monicPolynomial n a) n *
        polynomialColumnMatrix n a q := by
  classical
  ext e f
  rw [polynomialMomentMatrix, coefficientPairing_in_coordinates]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, polynomialColumnMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
noncomputable def basisMomentMatrix (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    Matrix (Fin n) (Fin n) (Truncated R L) :=
  polynomialMomentMatrix n (fun i => algebraMap R (Truncated R L) (a i))
    (fun e => blockColumn 1 (deformedBlocks L 1 es b) h e.val)
    (fun f => blockColumn 1 (deformedBlocks L 1 es b) h f.val)
noncomputable def basisMixedMomentMatrix (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    Matrix (Fin n) (Fin n) (Truncated R L) :=
  polynomialMomentMatrix n (fun i => algebraMap R (Truncated R L) (a i))
    (fun e => blockColumn 1 (deformedBlocks L 1 es b) h e.val)
    (fun f => blockColumn 1 (deformedBlocks L 1 es b) (h + 1) f.val)
theorem basisMomentMatrix_eq_gram (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    basisMomentMatrix n L a es b h =
      gramMatrix (basisChainMatrix n L a es b h)
        (hankel (monicPolynomial n (fun i => algebraMap R (Truncated R L) (a i))) n) :=
  polynomialMomentMatrix_eq _ _ _ _
theorem basisMixedMomentMatrix_eq (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    basisMixedMomentMatrix n L a es b h =
      (basisChainMatrix n L a es b h)ᵀ *
        hankel (monicPolynomial n (fun i => algebraMap R (Truncated R L) (a i))) n *
          basisChainMatrix n L a es b (h + 1) :=
  polynomialMomentMatrix_eq _ _ _ _
theorem hankel_monicPolynomial_map (φ : S →+* T) (n : ℕ) (a : Fin n → S) :
    (hankel (monicPolynomial n a) n).map φ =
      hankel (monicPolynomial n (fun i => φ (a i))) n := by
  ext i j
  change φ (((X : S[X]) ^ (i.val + j.val) %ₘ monicPolynomial n a).coeff (n - 1)) = _
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ (monicPolynomial_monic n a)]
  simp [hankel, monicPolynomial, vectorPolynomial_map]
theorem hankel_monicPolynomial_isUnit (n : ℕ) (a : Fin n → S) :
    IsUnit (hankel (monicPolynomial n a) n) := by
  nontriviality S
  apply hankel_isUnit _ (monicPolynomial_monic n a)
  exact Polynomial.natDegree_eq_of_degree_eq_some (monicPolynomial_degree n a)
theorem basisMomentMatrix_constantTerm (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    (basisMomentMatrix n L a es b h).map (Truncated.constantTerm R L hL) =
      hankel (monicPolynomial n a) n := by
  rw [basisMomentMatrix_eq_gram, gramMatrix]
  simp only [Matrix.map_mul, Matrix.transpose_map,
    basisChainMatrix_constantTerm, hankel_monicPolynomial_map]
  simp [Truncated.constantTerm]
theorem basisMomentMatrix_isUnit (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) :
    IsUnit (basisMomentMatrix n L a es b h) := by
  rw [basisMomentMatrix_eq_gram]
  exact gramMatrix_isUnit _ _ (basisChainMatrix_isUnit n L hL a es b h)
    (hankel_monicPolynomial_isUnit n _)
theorem basis_coordinate_system_iff (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ)
    (x p : Fin n → Truncated R L) :
    basisMomentMatrix n L a es b h *ᵥ x = basisMixedMomentMatrix n L a es b h *ᵥ p ↔
      basisChainMatrix n L a es b h *ᵥ x =
        basisChainMatrix n L a es b (h + 1) *ᵥ p := by
  rw [basisMomentMatrix_eq_gram, basisMixedMomentMatrix_eq, ← Matrix.mulVec_mulVec]
  exact coordinate_system_iff _ _ _ (basisChainMatrix_isUnit n L hL a es b h)
    (hankel_monicPolynomial_isUnit n _) x p
theorem basisChange_solves_moments (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ)
    (p : Fin n → Truncated R L) :
    basisMomentMatrix n L a es b h *ᵥ (basisChange n L a es b h *ᵥ p) =
      basisMixedMomentMatrix n L a es b h *ᵥ p := by
  apply (basis_coordinate_system_iff n L hL a es b h _ p).2
  rw [Matrix.mulVec_mulVec, basisChange_correct n L hL a es b h]
theorem basisChange_unique (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ)
    (x p : Fin n → Truncated R L)
    (hx : basisMomentMatrix n L a es b h *ᵥ x =
      basisMixedMomentMatrix n L a es b h *ᵥ p) :
    x = basisChange n L a es b h *ᵥ p := by
  apply mulVec_injective_of_isUnit (basisMomentMatrix_isUnit n L hL a es b h)
  exact hx.trans (basisChange_solves_moments n L hL a es b h p).symm
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial
open scoped BigOperators
variable {S : Type*} [CommRing S]
def partialRadices : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: es, h =>
      if h ≤ r then 2 ^ h :: List.replicate es.length 1
      else 2 ^ r :: partialRadices es (h - r)
theorem partialRadices_length (es : List ℕ) (h : ℕ) :
    (partialRadices es h).length = es.length := by
  induction es generalizing h with
  | nil => rfl
  | cons r es ih =>
      simp only [partialRadices]
      split_ifs <;> simp [ih]
private theorem capacity_replicate_one (k : ℕ) :
    MixedRadix.capacity (List.replicate k 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, MixedRadix.capacity, ih]
theorem partialRadices_capacity (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    MixedRadix.capacity (partialRadices es h) = 2 ^ h := by
  induction es generalizing h with
  | nil =>
      have : h = 0 := by simpa using hh
      simp [partialRadices, this, MixedRadix.capacity]
  | cons r es ih =>
      simp only [partialRadices]
      split_ifs with hhr
      · simp [MixedRadix.capacity, capacity_replicate_one]
      · have htail : h - r ≤ es.sum := by simp only [List.sum_cons] at hh; omega
        rw [MixedRadix.capacity, ih _ htail, ← pow_add, Nat.add_sub_of_le (by omega : r ≤ h)]
private theorem digits_replicate_one (k e : ℕ) :
    MixedRadix.digits (List.replicate k 1) e = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, MixedRadix.digits, ih, Nat.mod_one]
def chainIndex (es : List ℕ) (h e : ℕ) : List ℕ :=
  MixedRadix.digits (partialRadices es h) e ++ [e / 2 ^ h]
theorem chainIndex_length (es : List ℕ) (h e : ℕ) :
    (chainIndex es h e).length = es.length + 1 := by
  simp [chainIndex, mixedRadix_digits_length, partialRadices_length]
noncomputable def listPowerProduct : List S[X] → List ℕ → S[X]
  | z :: zs, a :: as => z ^ a * listPowerProduct zs as
  | _, _ => 1
theorem listPowerProduct_append (zs ws : List S[X]) (a b : List ℕ)
    (ha : a.length = zs.length) :
    listPowerProduct (zs ++ ws) (a ++ b) =
      listPowerProduct zs a * listPowerProduct ws b := by
  induction zs generalizing a with
  | nil => cases a <;> simp_all [listPowerProduct]
  | cons z zs ih =>
      cases a with
      | nil => simp at ha
      | cons a as =>
          have htail : as.length = zs.length := by simpa using ha
          simp only [List.cons_append, listPowerProduct, ih as htail, mul_assoc]
theorem listPowerProduct_zero (zs : List S[X]) :
    listPowerProduct zs (List.replicate zs.length 0) = 1 := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [List.replicate_succ, listPowerProduct, ih]
theorem listPowerProduct_digitAdd (zs : List S[X]) (a b : List ℕ)
    (h : a.length = b.length) :
    listPowerProduct zs (digitAdd a b) = listPowerProduct zs a * listPowerProduct zs b := by
  induction zs generalizing a b with
  | nil => simp [listPowerProduct]
  | cons z zs ih =>
      cases a with
      | nil => cases b <;> simp_all [listPowerProduct, digitAdd]
      | cons a as =>
          cases b with
          | nil => simp at h
          | cons b bs =>
              have htail : as.length = bs.length := by simpa using h
              rw [digitAdd, listPowerProduct, listPowerProduct, listPowerProduct,
                ih as bs htail, pow_add]
              ring
noncomputable def chainTargets (bs : List (DyadicBlock S)) (h : ℕ) : List S[X] :=
  bs.map Prod.snd ++ [X ^ (2 ^ h)]
private theorem blockColumn_eq_product (w : ℕ) (bs : List (DyadicBlock S)) (h e : ℕ)
    (hh : h ≤ blockBits bs) :
    blockColumn w bs h e =
      listPowerProduct (bs.map Prod.snd)
        (MixedRadix.digits (partialRadices (bs.map Prod.fst) h) e) *
          X ^ (w * 2 ^ h * (e / 2 ^ h)) := by
  induction bs generalizing w h e with
  | nil =>
      have heq : h = 0 := by simpa [blockBits] using hh
      simp [heq, blockColumn, partialRadices, listPowerProduct, MixedRadix.digits]
  | cons b bs ih =>
      rcases b with ⟨r, z⟩
      by_cases hhr : h ≤ r
      · simp only [blockColumn, if_pos hhr, List.map_cons,
          partialRadices, MixedRadix.digits]
        simp only [listPowerProduct, digits_replicate_one]
        rw [show (bs.map Prod.fst).length = (bs.map Prod.snd).length by simp,
          listPowerProduct_zero, mul_one]
      · have htail : h - r ≤ blockBits bs := by
          simp only [blockBits, List.map_cons, List.sum_cons] at hh ⊢
          omega
        simp only [blockColumn, if_neg hhr, List.map_cons,
          partialRadices]
        simp only [MixedRadix.digits, listPowerProduct]
        rw [ih _ _ _ htail]
        have hsum : r + (h - r) = h := Nat.add_sub_of_le (by omega)
        have hweight : (w * 2 ^ r) * 2 ^ (h - r) = w * 2 ^ h := by
          rw [Nat.mul_assoc, ← pow_add, hsum]
        have hquot : (e / 2 ^ r) / 2 ^ (h - r) = e / 2 ^ h := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, hsum]
        rw [hweight, hquot]
        simp only [mul_assoc]
theorem blockColumn_eq_listPowerProduct (bs : List (DyadicBlock S)) (h e : ℕ)
    (hh : h ≤ blockBits bs) :
    blockColumn 1 bs h e =
      listPowerProduct (chainTargets bs h) (chainIndex (bs.map Prod.fst) h e) := by
  rw [blockColumn_eq_product 1 bs h e hh]
  unfold chainTargets chainIndex
  rw [listPowerProduct_append]
  · simp [listPowerProduct, ← pow_mul]
  · simp [mixedRadix_digits_length, partialRadices_length]
theorem doubleLast_append_singleton (xs : List ℕ) (b : ℕ) :
    doubleLast (xs ++ [b]) = xs ++ [2 * b] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons c xs => simpa [doubleLast] using congrArg (List.cons a) ih
theorem blockColumn_succ_eq_listPowerProduct (bs : List (DyadicBlock S)) (h e : ℕ)
    (hh : h + 1 ≤ blockBits bs) :
    blockColumn 1 bs (h + 1) e =
      listPowerProduct (chainTargets bs h)
        (doubleLast (chainIndex (bs.map Prod.fst) (h + 1) e)) := by
  rw [blockColumn_eq_listPowerProduct bs (h + 1) e hh]
  unfold chainTargets chainIndex
  rw [doubleLast_append_singleton, listPowerProduct_append, listPowerProduct_append]
  · simp only [listPowerProduct, mul_one]
    congr 1
    rw [← pow_mul, ← pow_mul, pow_succ, Nat.mul_assoc]
  · simp [mixedRadix_digits_length, partialRadices_length]
  · simp [mixedRadix_digits_length, partialRadices_length]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix
open DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem deformedBlocks_exponents (L w : ℕ) (es : List ℕ) (b : Fin es.length → R[X]) :
    (deformedBlocks L w es b).map Prod.fst = es := by
  induction es generalizing w with
  | nil => rfl
  | cons r es ih =>
      change r :: (deformedBlocks L (w * 2 ^ r) es (fun i => b i.succ)).map Prod.fst = r :: es
      rw [ih]
noncomputable def basisMomentArray (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (γ : List ℕ) : Truncated R L :=
  (listPowerProduct (chainTargets (deformedBlocks L 1 es b) h) γ %ₘ
    monicPolynomial n (fun i => algebraMap R (Truncated R L) (a i))).coeff (n - 1)
theorem basisMomentMatrix_eq_array (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (hh : h ≤ es.sum)
    (e f : Fin n) :
    basisMomentMatrix n L a es b h e f =
      basisMomentArray n L a es b h (digitAdd (chainIndex es h e.val) (chainIndex es h f.val)) := by
  have hbits : h ≤ blockBits (deformedBlocks L 1 es b) := by
    rw [deformedBlocks_bits]
    exact hh
  unfold basisMomentMatrix polynomialMomentMatrix coefficientPairing
  dsimp only
  rw [blockColumn_eq_listPowerProduct _ h e.val hbits,
    blockColumn_eq_listPowerProduct _ h f.val hbits, deformedBlocks_exponents]
  unfold basisMomentArray
  rw [listPowerProduct_digitAdd _ _ _ (by simp [chainIndex_length])]
theorem basisMixedMomentMatrix_eq_array (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (hh : h < es.sum)
    (e f : Fin n) :
    basisMixedMomentMatrix n L a es b h e f =
      basisMomentArray n L a es b h
        (digitAdd (chainIndex es h e.val) (doubleLast (chainIndex es (h + 1) f.val))) := by
  have hbits : h + 1 ≤ blockBits (deformedBlocks L 1 es b) := by
    rw [deformedBlocks_bits]
    omega
  unfold basisMixedMomentMatrix polynomialMomentMatrix coefficientPairing
  dsimp only
  rw [blockColumn_eq_listPowerProduct _ h e.val (by omega),
    blockColumn_succ_eq_listPowerProduct _ h f.val hbits, deformedBlocks_exponents]
  unfold basisMomentArray
  rw [listPowerProduct_digitAdd _ _ _ (by simp [doubleLast_length, chainIndex_length])]
theorem basisMomentMatrix_mulVec_eq_array_sum (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (hh : h ≤ es.sum)
    (x : Fin n → Truncated R L) (e : Fin n) :
    (basisMomentMatrix n L a es b h *ᵥ x) e =
      ∑ f : Fin n, x f * basisMomentArray n L a es b h
        (digitAdd (chainIndex es h e.val) (chainIndex es h f.val)) := by
  simp only [Matrix.mulVec, dotProduct, basisMomentMatrix_eq_array n L a es b h hh, mul_comm]
theorem basisMixedMomentMatrix_mulVec_eq_array_sum (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (hh : h < es.sum)
    (p : Fin n → Truncated R L) (e : Fin n) :
    (basisMixedMomentMatrix n L a es b h *ᵥ p) e =
      ∑ f : Fin n, p f * basisMomentArray n L a es b h
        (digitAdd (chainIndex es h e.val) (doubleLast (chainIndex es (h + 1) f.val))) := by
  simp only [Matrix.mulVec, dotProduct, basisMixedMomentMatrix_eq_array n L a es b h hh,
    mul_comm]
theorem basis_array_coordinate_system_iff (n L : ℕ) (hL : 0 < L) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (hh : h < es.sum)
    (x p : Fin n → Truncated R L) :
    (∀ e : Fin n,
      (∑ f : Fin n, x f * basisMomentArray n L a es b h
        (digitAdd (chainIndex es h e.val) (chainIndex es h f.val))) =
      ∑ f : Fin n, p f * basisMomentArray n L a es b h
        (digitAdd (chainIndex es h e.val) (doubleLast (chainIndex es (h + 1) f.val)))) ↔
      basisChainMatrix n L a es b h *ᵥ x =
        basisChainMatrix n L a es b (h + 1) *ᵥ p := by
  rw [← basis_coordinate_system_iff n L hL a es b h x p, funext_iff]
  simp only [basisMomentMatrix_mulVec_eq_array_sum n L a es b h (Nat.le_of_lt hh),
    basisMixedMomentMatrix_mulVec_eq_array_sum n L a es b h hh]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R : Type*} [CommRing R]
noncomputable def basisMomentSeed (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (β : List ℕ) :
    Fin n → Truncated R L :=
  fun i => (listPowerProduct (chainTargets (deformedBlocks L 1 es b) h) β %ₘ
    monicPolynomial n (fun j => algebraMap R (Truncated R L) (a j))).coeff i.val
theorem basisMomentArray_block_eq_transpose (n L : ℕ) (a : Fin n → R)
    (es : List ℕ) (b : Fin es.length → R[X]) (h : ℕ) (hh : h ≤ es.sum)
    (β : List ℕ) (hβ : β.length = es.length + 1) (e : Fin n) :
    basisMomentArray n L a es b h (digitAdd (chainIndex es h e.val) β) =
      ((basisChainMatrix n L a es b h)ᵀ *ᵥ
        (hankel (monicPolynomial n (fun i => algebraMap R (Truncated R L) (a i))) n *ᵥ
          basisMomentSeed n L a es b h β)) e := by
  have hbits : h ≤ blockBits (deformedBlocks L 1 es b) := by
    rw [deformedBlocks_bits]
    exact hh
  have hcolumn := blockColumn_eq_listPowerProduct
    (deformedBlocks L 1 es b) h e.val hbits
  rw [deformedBlocks_exponents] at hcolumn
  unfold basisMomentArray
  rw [listPowerProduct_digitAdd _ _ _ (by rw [chainIndex_length, hβ])]
  rw [← hcolumn]
  change coefficientPairing n (fun i => algebraMap R (Truncated R L) (a i))
    (blockColumn 1 (deformedBlocks L 1 es b) h e.val)
    (listPowerProduct (chainTargets (deformedBlocks L 1 es b) h) β) = _
  rw [coefficientPairing_in_coordinates]
  simp only [Matrix.mulVec, dotProduct, transpose_apply, Finset.mul_sum,
    basisChainMatrix, blockBasisMatrix, basisMomentSeed]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree.PolynomialArithmetic
open scoped BigOperators
variable {R S : Type*} [CommRing R] [CommRing S]
theorem deformedBlocks_targets (L w : ℕ) (es : List ℕ)
    (b : Fin es.length → R[X]) :
    (deformedBlocks L w es b).map Prod.snd =
      List.ofFn (fun i : Fin es.length =>
        productTarget L (w * 2 ^ (es.take i.val).sum) (b i)) := by
  induction es generalizing w with
  | nil => simp [deformedBlocks]
  | cons r es ih =>
      simp only [deformedBlocks, List.map_cons, List.length_cons, List.ofFn_succ]
      rw [ih]
      congr 1
      · simp
      · congr 1
        funext i
        simp [pow_add, Nat.mul_assoc]
theorem listPowerProduct_ofFn (d : ℕ) (z : Fin d → S[X]) (e : Fin d → ℕ) :
    listPowerProduct (List.ofFn z) (List.ofFn e) = ∏ i : Fin d, z i ^ e i := by
  induction d with
  | zero => simp [listPowerProduct]
  | succ d ih =>
      simp only [List.ofFn_succ, listPowerProduct, Fin.prod_univ_succ]
      rw [ih]
def basisSeedWeight (es : List ℕ) (h : ℕ) : Fin (es.length + 1) → ℕ :=
  Fin.lastCases (2 ^ h) (fun i => 2 ^ (es.take i.val).sum)
theorem basisSeedWeight_le (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum)
    (i : Fin (es.length + 1)) : basisSeedWeight es h i ≤ 2 ^ es.sum := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [basisSeedWeight, Fin.lastCases_last]
    exact Nat.pow_le_pow_right (by decide) hh
  · simp only [basisSeedWeight, Fin.lastCases_castSucc]
    apply Nat.pow_le_pow_right (by decide)
    have hs : es.sum = (es.take j.val).sum + (es.drop j.val).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega
noncomputable def basisSeedTarget (L : ℕ) (es : List ℕ)
    (b : Fin es.length → R[X]) (h : ℕ) :
    Fin (es.length + 1) → (Truncated R L)[X] :=
  Fin.lastCases (X ^ (2 ^ h))
    (fun i => productTarget L (2 ^ (es.take i.val).sum) (b i))
theorem chainTargets_eq_ofFn (L : ℕ) (es : List ℕ)
    (b : Fin es.length → R[X]) (h : ℕ) :
    chainTargets (deformedBlocks L 1 es b) h =
      List.ofFn (basisSeedTarget L es b h) := by
  rw [chainTargets, deformedBlocks_targets, List.ofFn_succ']
  simp [basisSeedTarget]
end AlmostLinear
end


