-- Prove2me | solution 1 for P06_AffineRawEncoding
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:13:35.145349+00:00
-- url     : https://prove2.me/submissions/725e2aa1-ed17-4e74-83ff-ddb4f6499edd

import Definitions.hex_f5.hex_3f.Def_P06AffineRawEncoding
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-!
P06 affine-interface obstruction. The parameter in the polynomial ring is
formal: invariance under one Boolean shift is not enough. The file proves the
exact translation degree and affine-interface rank of the raw product.
-/

open scoped BigOperators
open Polynomial

namespace P06AffineTranslation

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

theorem factor_ne_zero (c : Clause R) (i : Fin c.width)
    (h : c.constant i ≠ 0) : factor c i ≠ 0 := by
  cases hbit : c.active i with
  | false => simpa [factor, hbit] using (C_ne_zero.mpr h)
  | true => simpa [factor, hbit] using (X_add_C_ne_zero (c.constant i))

theorem factor_natDegree (c : Clause R) (i : Fin c.width) :
    (factor c i).natDegree = if c.active i then 1 else 0 := by
  cases hbit : c.active i <;> simp [factor, hbit]

theorem inner_natDegree (c : Clause R) (h : ∀ i, c.constant i ≠ 0) :
    (inner c).natDegree = activeCount c := by
  unfold inner activeCount
  rw [Polynomial.natDegree_prod Finset.univ (factor c)
    (fun i _ => factor_ne_zero c i (h i))]
  apply Finset.sum_congr rfl
  intro i _
  exact factor_natDegree c i

theorem outer_natDegree (c : Clause R) (h : ∀ i, c.constant i ≠ 0) :
    (outer c).natDegree = activeCount c := by
  by_cases hzero : activeCount c = 0
  · have hle : (outer c).natDegree ≤ 0 := by
      calc
        (outer c).natDegree ≤ max (1 : R[X]).natDegree (inner c).natDegree :=
          natDegree_add_le _ _
        _ = 0 := by simp [inner_natDegree c h, hzero]
    exact (Nat.eq_zero_of_le_zero hle).trans hzero.symm
  · have hpos : 0 < activeCount c := Nat.pos_of_ne_zero hzero
    have hlt : (1 : R[X]).natDegree < (inner c).natDegree := by
      simpa [inner_natDegree c h] using hpos
    simpa [outer, inner_natDegree c h] using
      (natDegree_add_eq_right_of_natDegree_lt hlt)

/-- Exact degree in a formal shift parameter; repeated factors are counted. -/
theorem rawProduct_natDegree {m : ℕ} (cs : Fin m → Clause R)
    (hfactor : ∀ j i, (cs j).constant i ≠ 0)
    (houter : ∀ j, outer (cs j) ≠ 0) :
    (rawProduct cs).natDegree = ∑ j : Fin m, activeCount (cs j) := by
  unfold rawProduct
  rw [Polynomial.natDegree_prod Finset.univ (fun j => outer (cs j))
    (fun j _ => houter j)]
  apply Finset.sum_congr rfl
  intro j _
  exact outer_natDegree (cs j) (hfactor j)

omit [CommRing R] [IsDomain R] in
theorem activeCount_eq_zero_iff (c : Clause R) :
    activeCount c = 0 ↔ ∀ i, c.active i = false := by
  constructor
  · intro hz i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (if c.active i then 1 else 0))).mp hz i
        (Finset.mem_univ i)
    cases h : c.active i <;> simp [h] at hi ⊢
  · intro h
    simp [activeCount, h]

/-- Formal-parameter invariance holds precisely when no factor is active. -/
theorem rawProduct_constant_iff {m : ℕ} (cs : Fin m → Clause R)
    (hfactor : ∀ j i, (cs j).constant i ≠ 0)
    (houter : ∀ j, outer (cs j) ≠ 0) :
    (∃ a : R, rawProduct cs = C a) ↔
      ∀ j i, (cs j).active i = false := by
  constructor
  · rintro ⟨a, ha⟩
    have hdeg : (rawProduct cs).natDegree = 0 := by rw [ha]; simp
    have hsum : (∑ j : Fin m, activeCount (cs j)) = 0 := by
      rw [← rawProduct_natDegree cs hfactor houter]
      exact hdeg
    intro j i
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Nat.zero_le (activeCount (cs j)))).mp hsum j
        (Finset.mem_univ j)
    exact (activeCount_eq_zero_iff (cs j)).mp hj i
  · intro h
    have hsum : (∑ j : Fin m, activeCount (cs j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact (activeCount_eq_zero_iff (cs j)).mpr (h j)
    have hdeg : (rawProduct cs).natDegree = 0 := by
      rw [rawProduct_natDegree cs hfactor houter]
      exact hsum
    exact ⟨(rawProduct cs).coeff 0, eq_C_of_natDegree_eq_zero hdeg⟩

variable {V : Type*} [AddCommGroup V] [Module F2 V]

omit [IsDomain R] in
theorem direction_outer_ne_zero (c : RowClause R V)
    (h : 1 + ∏ i, c.constant i ≠ 0) (v : V) :
    outer (directionClause c v) ≠ 0 := by
  have heval : (outer (directionClause c v)).eval 0 =
      1 + ∏ i, c.constant i := by
    rw [outer, Polynomial.eval_add, Polynomial.eval_one, inner,
      Polynomial.eval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : c.row i v = 0 <;> simp [factor, directionClause, hi]
  intro hz
  apply h
  simpa [hz] using heval.symm

/-- A symbolic direction changes the nested product iff some row detects it. -/
theorem direction_constant_iff {m : ℕ} (cs : Fin m → RowClause R V) (v : V)
    (hfactor : ∀ j i, (cs j).constant i ≠ 0)
    (houter : ∀ j, 1 + ∏ i, (cs j).constant i ≠ 0) :
    (∃ a : R, rawProduct (fun j => directionClause (cs j) v) = C a) ↔
      ∀ j i, (cs j).row i v = 0 := by
  have hf : ∀ j i, (directionClause (cs j) v).constant i ≠ 0 := hfactor
  have ho : ∀ j, outer (directionClause (cs j) v) ≠ 0 :=
    fun j => direction_outer_ne_zero (cs j) (houter j) v
  simpa [directionClause] using
    (rawProduct_constant_iff (fun j => directionClause (cs j) v) hf ho)

/-- Every row lies in any interface whose kernel leaves the product invariant. -/
theorem row_mem_interface_span {m k : ℕ} (cs : Fin m → RowClause R V)
    (interface : Fin k → V →ₗ[F2] F2)
    (hfactor : ∀ j i, (cs j).constant i ≠ 0)
    (houter : ∀ j, 1 + ∏ i, (cs j).constant i ≠ 0)
    (hinvariant : ∀ v, (∀ i, interface i v = 0) →
      ∃ a : R, rawProduct (fun j => directionClause (cs j) v) = C a) :
    ∀ j i, (cs j).row i ∈ Submodule.span F2 (Set.range interface) := by
  intro j i
  apply mem_span_of_iInf_ker_le_ker
  intro v hv
  have hkernel : ∀ l, interface l v = 0 := by
    intro l
    exact LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hv) l)
  exact LinearMap.mem_ker.mpr
    (((direction_constant_iff cs v hfactor houter).mp
      (hinvariant v hkernel)) j i)

/-- The coefficient-row rank is a lower bound on invariant interface width. -/
theorem interface_width_lower_bound {m k : ℕ}
    [FiniteDimensional F2 V] (cs : Fin m → RowClause R V)
    (interface : Fin k → V →ₗ[F2] F2)
    (hfactor : ∀ j i, (cs j).constant i ≠ 0)
    (houter : ∀ j, 1 + ∏ i, (cs j).constant i ≠ 0)
    (hinvariant : ∀ v, (∀ i, interface i v = 0) →
      ∃ a : R, rawProduct (fun j => directionClause (cs j) v) = C a) :
    Module.finrank F2 (rowSpace cs) ≤ k := by
  have hle : rowSpace cs ≤ Submodule.span F2 (Set.range interface) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact row_mem_interface_span cs interface hfactor houter hinvariant j i
  calc
    Module.finrank F2 (rowSpace cs) ≤
        Module.finrank F2 (Submodule.span F2 (Set.range interface)) :=
      Submodule.finrank_mono hle
    _ ≤ k := by
      simpa [Set.finrank] using (finrank_range_le_card (R := F2) interface)

/-- The chosen row-space basis is an interface of exactly the row-space rank. -/
def canonicalInterface {m : ℕ} [FiniteDimensional F2 V]
    (cs : Fin m → RowClause R V) :
    Fin (Module.finrank F2 (rowSpace cs)) → V →ₗ[F2] F2 :=
  fun i => ((Module.finBasis F2 (rowSpace cs)) i : V →ₗ[F2] F2)

theorem canonical_interface_invariant {m : ℕ} [FiniteDimensional F2 V]
    (cs : Fin m → RowClause R V)
    (hfactor : ∀ j i, (cs j).constant i ≠ 0)
    (houter : ∀ j, 1 + ∏ i, (cs j).constant i ≠ 0) :
    ∀ v, (∀ i, canonicalInterface cs i v = 0) →
      ∃ a : R, rawProduct (fun j => directionClause (cs j) v) = C a := by
  intro v hv
  apply (direction_constant_iff cs v hfactor houter).mpr
  intro j i
  let b := Module.finBasis F2 (rowSpace cs)
  let evalOnRows : rowSpace cs →ₗ[F2] F2 :=
    (Module.Dual.eval F2 V v).comp (rowSpace cs).subtype
  have hzero : evalOnRows = 0 := by
    apply b.ext
    intro l
    simpa [evalOnRows, b, canonicalInterface] using hv l
  have hmem : (cs j).row i ∈ rowSpace cs :=
    Submodule.subset_span ⟨⟨j, i⟩, rfl⟩
  have h := LinearMap.congr_fun hzero ⟨(cs j).row i, hmem⟩
  simpa [evalOnRows] using h

/-- Exact minimum width for formal-parameter invariant linear interfaces. -/
theorem exact_invariant_interface_width {m : ℕ} [FiniteDimensional F2 V]
    (cs : Fin m → RowClause R V)
    (hfactor : ∀ j i, (cs j).constant i ≠ 0)
    (houter : ∀ j, 1 + ∏ i, (cs j).constant i ≠ 0) :
    (∀ (k : ℕ) (interface : Fin k → V →ₗ[F2] F2),
      (∀ v, (∀ i, interface i v = 0) →
        ∃ a : R, rawProduct (fun j => directionClause (cs j) v) = C a) →
      Module.finrank F2 (rowSpace cs) ≤ k) ∧
    (∃ interface : Fin (Module.finrank F2 (rowSpace cs)) → V →ₗ[F2] F2,
      ∀ v, (∀ i, interface i v = 0) →
        ∃ a : R, rawProduct (fun j => directionClause (cs j) v) = C a) := by
  constructor
  · intro k interface h
    exact interface_width_lower_bound cs interface hfactor houter h
  · exact ⟨canonicalInterface cs, canonical_interface_invariant cs hfactor houter⟩

theorem literal_shift {n u : ℕ} (l : RawLiteral n u) (v : Direction n) :
    shiftMap v (literalPoly l) =
      Polynomial.C (literalPoly l) +
        Polynomial.C (MvPolynomial.C (literalRow l v)) * Polynomial.X := by
  simp [literalPoly, literalRow, shiftMap, shiftVariables, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, map_sum, map_mul, map_add, mul_assoc]
  ring

theorem literal_shift_factor {n u : ℕ} (l : RawLiteral n u) (v : Direction n) :
    shiftMap v (literalPoly l) =
      (if literalRow l v ≠ 0 then Polynomial.X + Polynomial.C (literalPoly l)
       else Polynomial.C (literalPoly l)) := by
  rw [literal_shift]
  have bit : ∀ a : F2, a = 0 ∨ a = 1 := by decide
  rcases bit (literalRow l v) with hz | ho
  · simp [hz]
  · simp [ho, add_comm]

/-- The abstract occurrence-count model is exactly the shifted raw CNF product. -/
theorem shift_rawCNF {n u m : ℕ} (cs : Fin m → RawClause n u) (v : Direction n) :
    shiftMap v (rawCNF cs) =
      rawProduct (fun j => directionClause (asRowClause (cs j)) v) := by
  simp only [rawCNF, rawProduct, outer, inner, map_prod, map_add, map_one]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simpa [factor, directionClause, asRowClause] using
    (literal_shift_factor ((cs j).literal i) v)

theorem rawCNF_interface_lower_bound {n u m k : ℕ}
    (cs : Fin m → RawClause n u) (interface : Fin k → Direction n →ₗ[F2] F2)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0)
    (hinvariant : ∀ v, (∀ i, interface i v = 0) →
      ∃ a : RawPoly n u, shiftMap v (rawCNF cs) = Polynomial.C a) :
    Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ≤ k := by
  apply interface_width_lower_bound (fun j => asRowClause (cs j)) interface
    hfactor houter
  intro v hv
  obtain ⟨a, ha⟩ := hinvariant v hv
  exact ⟨a, (shift_rawCNF cs v).symm.trans ha⟩

/-- A polynomial built from interface coordinates is formally fixed along their kernel. -/
theorem interfaceSubst_shift {n u k : ℕ} (interface : Fin k → RawLiteral n u)
    (v : Direction n) (hv : ∀ i, literalRow (interface i) v = 0)
    (q : RawPoly k u) :
    shiftMap v (interfaceSubst interface q) =
      Polynomial.C (interfaceSubst interface q) := by
  have hh : (shiftMap v).comp (interfaceSubst interface) =
      (Polynomial.C : RawPoly n u →+* Polynomial (RawPoly n u)).comp
        (interfaceSubst interface) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [shiftMap, interfaceSubst]
    · intro a
      cases a with
      | inl i =>
          simp only [RingHom.comp_apply, interfaceSubst, MvPolynomial.eval₂Hom_X',
            interfaceVariables, Sum.elim_inl]
          simpa [hv i] using literal_shift (interface i) v
      | inr i =>
          simp [shiftMap, shiftVariables, interfaceSubst, interfaceVariables]
  exact RingHom.congr_fun hh q

/-- Actual polynomial factorization through k affine coordinates needs at least row-rank k. -/
theorem affine_factorization_lower_bound {n u m k : ℕ}
    (cs : Fin m → RawClause n u) (interface : Fin k → RawLiteral n u)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0)
    (hfactorization : ∃ q : RawPoly k u, rawCNF cs = interfaceSubst interface q) :
    Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ≤ k := by
  apply rawCNF_interface_lower_bound cs (fun i => literalRow (interface i)) hfactor houter
  intro v hv
  obtain ⟨q, hq⟩ := hfactorization
  refine ⟨rawCNF cs, ?_⟩
  rw [hq]
  exact interfaceSubst_shift interface v hv q

/-- The exact formal-parameter degree counts every active literal occurrence. -/
theorem shifted_rawCNF_exact_degree {n u m : ℕ} (cs : Fin m → RawClause n u)
    (v : Direction n)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0) :
    (shiftMap v (rawCNF cs)).natDegree =
      ∑ j, ∑ i, if literalRow ((cs j).literal i) v ≠ 0 then 1 else 0 := by
  rw [shift_rawCNF]
  rw [rawProduct_natDegree]
  · simp only [activeCount, directionClause, asRowClause]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : literalRow ((cs j).literal i) v = 0 <;> simp [hi]
  · exact hfactor
  · intro j
    exact direction_outer_ne_zero (asRowClause (cs j)) (houter j) v

/-- The rank of an actual affine interface is at least the rank of all literal rows. -/
theorem affine_factorization_rank_lower_bound {n u m k : ℕ}
    (cs : Fin m → RawClause n u) (interface : Fin k → RawLiteral n u)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0)
    (hfactorization : ∃ q : RawPoly k u, rawCNF cs = interfaceSubst interface q) :
    Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ≤
      Module.finrank F2 (Submodule.span F2 (Set.range fun i => literalRow (interface i))) := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, i⟩, rfl⟩
  apply row_mem_interface_span (fun j => asRowClause (cs j))
    (fun i => literalRow (interface i)) hfactor houter
  intro v hv
  obtain ⟨q, hq⟩ := hfactorization
  refine ⟨rawCNF cs, ?_⟩
  rw [← shift_rawCNF, hq]
  exact interfaceSubst_shift interface v hv q

/-- Every linear coordinate is represented by its values on the standard vectors. -/
def literalOfRow {n u : ℕ} (f : Direction n →ₗ[F2] F2) : RawLiteral n u where
  const := 0
  xCoeff := fun i => f (Pi.single i 1)
  uCoeff := fun _ => 0

theorem literalRow_single {n u : ℕ} (l : RawLiteral n u) (i : Fin n) :
    literalRow l (Pi.single i 1) = l.xCoeff i := by
  classical
  simp [literalRow, Pi.single_apply]

theorem literalRow_literalOfRow {n u : ℕ} (f : Direction n →ₗ[F2] F2) :
    literalRow (literalOfRow (u := u) f) = f := by
  apply LinearMap.ext
  intro v
  change (∑ i : Fin n, f (Pi.single i 1) * v i) = f v
  calc
    _ = ∑ i : Fin n, f (Pi.single i (v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hs : Pi.single i (v i) = (v i) • Pi.single i (1 : F2) := by
        ext j
        by_cases hij : i = j <;> simp [hij]
      rw [hs, map_smul]
      simp [smul_eq_mul, mul_comm]
    _ = f (∑ i : Fin n, Pi.single i (v i)) := by rw [map_sum]
    _ = f v := by rw [Finset.univ_sum_single]

/-- A literal whose row is in the interface span can be reconstructed from it. -/
theorem literal_via_rows {n u k : ℕ} (l : RawLiteral n u)
    (interface : Fin k → Direction n →ₗ[F2] F2) (w : Fin k → F2)
    (hr : literalRow l = ∑ i, w i • interface i) :
    literalPoly l =
      interfaceSubst (fun i => literalOfRow (u := u) (interface i))
        (literalPoly ⟨l.const, w, l.uCoeff⟩) := by
  have hc (p : Fin n) :
      l.xCoeff p = ∑ j : Fin k, w j * interface j (Pi.single p 1) := by
    have h := congrArg (fun f : Direction n →ₗ[F2] F2 => f (Pi.single p 1)) hr
    simpa [literalRow_single, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h
  have hsum :
      (∑ p : Fin n, MvPolynomial.C (l.xCoeff p) * MvPolynomial.X (Sum.inl p) : RawPoly n u) =
      ∑ j : Fin k, MvPolynomial.C (w j) *
        ∑ p : Fin n, MvPolynomial.C (interface j (Pi.single p 1)) *
          MvPolynomial.X (Sum.inl p) := by
    simp_rw [hc]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  simp [literalPoly, interfaceSubst, interfaceVariables, literalOfRow, hsum]

/-- Coefficients of each literal row in the chosen basis of the row space. -/
def rowWeights {n u m : ℕ} (cs : Fin m → RawClause n u)
    (j : Fin m) (i : Fin (cs j).width) :
    Fin (Module.finrank F2 (rowSpace (fun t => asRowClause (cs t)))) → F2 :=
  fun k =>
    (Module.finBasis F2 (rowSpace (fun t => asRowClause (cs t)))).repr
      ⟨literalRow ((cs j).literal i), Submodule.subset_span ⟨⟨j, i⟩, rfl⟩⟩ k

theorem row_as_basis_sum {n u m : ℕ} (cs : Fin m → RawClause n u)
    (j : Fin m) (i : Fin (cs j).width) :
    literalRow ((cs j).literal i) =
      ∑ k, rowWeights cs j i k • canonicalInterface (fun t => asRowClause (cs t)) k := by
  have h := (Module.finBasis F2 (rowSpace (fun t => asRowClause (cs t)))).sum_repr
    ⟨literalRow ((cs j).literal i), Submodule.subset_span ⟨⟨j, i⟩, rfl⟩⟩
  have h' := congrArg
    (fun r : rowSpace (fun t => asRowClause (cs t)) => (r : Direction n →ₗ[F2] F2)) h
  simpa only [rowWeights, canonicalInterface, Submodule.coe_sum, Submodule.coe_smul]
    using h'.symm

def compressedClauses {n u m : ℕ} (cs : Fin m → RawClause n u) :
    Fin m → RawClause (Module.finrank F2 (rowSpace (fun t => asRowClause (cs t)))) u :=
  fun j =>
    ⟨(cs j).width, fun i =>
      ⟨((cs j).literal i).const, rowWeights cs j i, ((cs j).literal i).uCoeff⟩⟩

/-- A basis of the row space explicitly yields a matching affine factorization. -/
theorem affine_factorization_upper_bound {n u m : ℕ} (cs : Fin m → RawClause n u) :
    ∃ (interface : Fin (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) →
        RawLiteral n u)
      (q : RawPoly (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) u),
      rawCNF cs = interfaceSubst interface q ∧
      ∀ i j, (interface i).uCoeff j = 0 := by
  let basisRows := canonicalInterface (fun j => asRowClause (cs j))
  refine ⟨fun i => literalOfRow (u := u) (basisRows i),
    rawCNF (compressedClauses cs), ?_, ?_⟩
  · simp only [rawCNF, compressedClauses, map_prod, map_add, map_one]
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact literal_via_rows ((cs j).literal i) basisRows (rowWeights cs j i)
      (row_as_basis_sum cs j i)
  · intro i j
    rfl

/-- Exact affine-interface width for the original nonzero raw-clause product. -/
theorem exact_affine_factorization_width {n u m : ℕ} (cs : Fin m → RawClause n u)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0) :
    (∀ (k : ℕ) (interface : Fin k → RawLiteral n u),
      (∃ q : RawPoly k u, rawCNF cs = interfaceSubst interface q) →
      Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ≤ k) ∧
    (∃ (interface : Fin (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) →
        RawLiteral n u)
      (q : RawPoly (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) u),
      rawCNF cs = interfaceSubst interface q ∧
      ∀ i j, (interface i).uCoeff j = 0) := by
  constructor
  · intro k interface hf
    exact affine_factorization_lower_bound cs interface hfactor houter hf
  · exact affine_factorization_upper_bound cs

/-- The lower rank bound is attained by the constructed interface. -/
theorem exact_affine_factorization_rank {n u m : ℕ} (cs : Fin m → RawClause n u)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0) :
    ∃ (interface : Fin (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) →
        RawLiteral n u)
      (q : RawPoly (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) u),
      rawCNF cs = interfaceSubst interface q ∧
      Module.finrank F2 (Submodule.span F2 (Set.range fun i => literalRow (interface i))) =
        Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ∧
      (∀ i j, (interface i).uCoeff j = 0) := by
  obtain ⟨interface, q, hq, hu⟩ := affine_factorization_upper_bound cs
  have hlo := affine_factorization_rank_lower_bound cs interface hfactor houter ⟨q, hq⟩
  have hhi :
      Module.finrank F2 (Submodule.span F2 (Set.range fun i => literalRow (interface i))) ≤
        Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) := by
    simpa [Set.finrank] using (finrank_range_le_card (R := F2) (fun i => literalRow (interface i)))
  exact ⟨interface, q, hq, Nat.le_antisymm hhi hlo, hu⟩

/-- A signed coordinate literal has the corresponding standard dual basis row. -/
theorem coordinate_literal_row {n u : ℕ} (l : RawLiteral n u) (i : Fin n)
    (hcoeff : l.xCoeff = Pi.single i 1) :
    literalRow l = (Pi.basisFun F2 (Fin n)).dualBasis i := by
  apply LinearMap.ext
  intro v
  simp [literalRow, hcoeff, Module.Basis.dualBasis_apply, Pi.single_apply]

/-- If every listed variable occurs as a signed literal, the raw-product row rank is n. -/
theorem signed_coordinate_full_rank {n u m : ℕ} (cs : Fin m → RawClause n u)
    (hoccurs : ∀ i : Fin n, ∃ (j : Fin m) (k : Fin (cs j).width),
      ((cs j).literal k).xCoeff = Pi.single i 1) :
    Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) = n := by
  let b := (Pi.basisFun F2 (Fin n)).dualBasis
  have htop :
      (⊤ : Submodule F2 (Direction n →ₗ[F2] F2)) ≤
        rowSpace (fun j => asRowClause (cs j)) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, k, hk⟩ := hoccurs i
    apply Submodule.subset_span
    exact ⟨⟨j, k⟩, coordinate_literal_row ((cs j).literal k) i hk⟩
  have heq : rowSpace (fun j => asRowClause (cs j)) = ⊤ := top_unique htop
  rw [heq]
  simp [Subspace.dual_finrank_eq]

/-- No affine interface can reduce the number of actually occurring coordinate variables. -/
theorem signed_coordinate_no_compression {n u m k : ℕ}
    (cs : Fin m → RawClause n u) (interface : Fin k → RawLiteral n u)
    (hoccurs : ∀ i : Fin n, ∃ (j : Fin m) (p : Fin (cs j).width),
      ((cs j).literal p).xCoeff = Pi.single i 1)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0)
    (hfactorization : ∃ q : RawPoly k u, rawCNF cs = interfaceSubst interface q) :
    n ≤ k := by
  have h := affine_factorization_lower_bound cs interface hfactor houter hfactorization
  rw [signed_coordinate_full_rank cs hoccurs] at h
  exact h

#print axioms rawProduct_natDegree
#print axioms rawProduct_constant_iff
#print axioms direction_constant_iff
#print axioms interface_width_lower_bound
#print axioms exact_invariant_interface_width
#print axioms literal_shift
#print axioms shift_rawCNF
#print axioms rawCNF_interface_lower_bound
#print axioms affine_factorization_lower_bound
#print axioms exact_affine_factorization_width
#print axioms shifted_rawCNF_exact_degree
#print axioms affine_factorization_rank_lower_bound
#print axioms exact_affine_factorization_rank
#print axioms signed_coordinate_full_rank
#print axioms signed_coordinate_no_compression

end
end P06AffineTranslation

open P06AffineTranslation

/-- Exact formal-shift degree and minimum affine-interface width for a raw clause product. -/
theorem solution {n u m : ℕ} (cs : Fin m → RawClause n u)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0) :
    P06AffineTranslation.P06_AffineRawEncoding cs hfactor houter := by
  refine ⟨?_, ?_, (exact_affine_factorization_width cs hfactor houter).1,
    exact_affine_factorization_rank cs hfactor houter⟩
  · intro v
    exact shifted_rawCNF_exact_degree cs v hfactor houter
  · intro k interface h
    exact affine_factorization_rank_lower_bound cs interface hfactor houter h

#print axioms solution
