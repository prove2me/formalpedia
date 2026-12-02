-- Prove2me | Definitions.hex_e7.hex_5d.Def_HodgeComputerFPT_ArithmeticSimplicity_Conn
-- name    : HodgeComputerFPT_ArithmeticSimplicity_Conn
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:07:10.008565+00:00
-- url     : https://prove2.me/theorems/e75d7f51-d67b-5828-810f-4af163a481e5
-- title:
--   HodgeComputer definitions: ArithmeticSimplicity Conn
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ArithmeticSimplicity_Conn` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptArithmeticSimplicity.lean

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
import Definitions.hex_14.hex_5e.Def_HodgeComputerFPT_StrictGrowth
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols
import Definitions.hex_3c.hex_46.Def_HodgeComputerFPT_FermatPcurv
import Definitions.hex_40.hex_3d.Def_HodgeComputerFPT_JacobianFrame
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace HoldoutConstruction
open scoped BigOperators
private theorem derivation_prod_update {R ι : Type*} [CommRing R] [DecidableEq ι]
    (D : Derivation ℤ R R) (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, ∏ j ∈ s, Function.update f i (D (f i)) j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha]
    simp only [smul_eq_mul, Finset.mul_sum]
    have hfirst : (∏ j ∈ insert a s, Function.update f a (D (f a)) j) =
        D (f a) * ∏ j ∈ s, f j := by
      rw [Finset.prod_insert ha, Function.update_self, Finset.prod_update_of_notMem ha]
    rw [hfirst, add_comm]
    congr 1
    · exact mul_comm _ _
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a ≠ i := by intro h; exact ha (h ▸ hi)
    rw [Finset.prod_insert ha, Function.update_of_ne hai]

theorem derivation_det_columns {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (D : Derivation ℤ R R) (M : Matrix ι ι R) :
    D M.det = ∑ i, (M.updateCol i (fun j => D (M j i))).det := by
  classical
  simp only [Matrix.det_apply', map_sum, D.leibniz, D.map_intCast,
    smul_eq_mul, mul_zero, add_zero, derivation_prod_update, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp
  · simp [Matrix.updateCol, h]
end HoldoutConstruction

namespace FptArithmeticSimplicity

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame
open scoped BigOperators

section DifferentialMinorStability

variable {R : Type*} [CommRing R]

section Square
variable {r : ℕ}

private def variation (A H : Matrix (Fin r) (Fin r) R) : R :=
  ∑ j, A.cramer (fun i => H i j) j

private theorem variation_sub (A H G : Matrix (Fin r) (Fin r) R) :
    variation A (H - G) = variation A H - variation A G := by
  unfold variation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (map_sub A.cramer (fun i => H i j) (fun i => G i j)) j

private theorem variation_rows (A H : Matrix (Fin r) (Fin r) R) :
    variation A H = ∑ i, (A.updateRow i (H i)).det := by
  have rows (i : Fin r) : (A.updateRow i (H i)).det =
      ∑ j, A.adjugate j i * H i j := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    rfl
  simp only [variation, rows, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
  exact Finset.sum_comm

private theorem derivation_det_variation [Algebra ℤ R] (D : Derivation ℤ R R)
    (A : Matrix (Fin r) (Fin r) R) :
    D A.det = variation A (A.map D) := by
  let D' : @Derivation ℤ R R _ _ _ (Ring.toIntAlgebra R) _ _ :=
    retagIntDeriv (i2 := Ring.toIntAlgebra R) D
  have h := HoldoutConstruction.derivation_det_columns D' A
  simpa only [D', retagIntDeriv_apply, variation, cramer_apply, map_apply] using h

end Square

section Rectangular
variable {n s : Type*} [Fintype n] [Fintype s]

def minorIdeal (P : Matrix n s R) (r : ℕ) : Ideal R :=
  Ideal.span (Set.range fun ij : (Fin r → n) × (Fin r → s) =>
    (P.submatrix ij.1 ij.2).det)

omit [Fintype n] [Fintype s] in
theorem minor_mem (P : Matrix n s R) (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    (P.submatrix I J).det ∈ minorIdeal P r :=
  Ideal.subset_span ⟨(I, J), rfl⟩

omit [Fintype n] in
private theorem variation_right (P : Matrix n s R) (C : Matrix s s R)
    (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    variation (P.submatrix I J) ((P * C).submatrix I J) =
      ∑ j : Fin r, ∑ k : s, C k (J j) *
        (P.submatrix I (Function.update J j k)).det := by
  classical
  unfold variation
  apply Finset.sum_congr rfl
  intro j _
  have hcol : (fun i : Fin r => (P * C) (I i) (J j)) =
      ∑ k : s, C k (J j) • (fun i : Fin r => P (I i) k) := by
    ext i
    rw [Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  change (P.submatrix I J).cramer (fun i => (P * C) (I i) (J j)) j = _
  rw [hcol, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [cramer_apply]
  apply congrArg Matrix.det
  ext a b
  by_cases hb : b = j
  · subst b; simp
  · simp [updateCol_ne hb, submatrix_apply, Function.update_of_ne hb]

omit [Fintype s] in
private theorem variation_left (P : Matrix n s R) (B : Matrix n n R)
    (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    variation (P.submatrix I J) ((B * P).submatrix I J) =
      ∑ i : Fin r, ∑ k : n, B (I i) k *
        (P.submatrix (Function.update I i k) J).det := by
  classical
  rw [variation_rows]
  apply Finset.sum_congr rfl
  intro i _
  have hrow : (fun j : Fin r => (B * P) (I i) (J j)) =
      ∑ k : n, B (I i) k • (fun j : Fin r => P k (J j)) := by
    ext j
    rw [Matrix.mul_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← cramer_transpose_apply]
  change (P.submatrix I J).transpose.cramer (fun j => (B * P) (I i) (J j)) i = _
  rw [hrow, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [cramer_transpose_apply]
  apply congrArg Matrix.det
  ext a b
  by_cases ha : a = i
  · subst a; simp
  · simp [updateRow_ne ha, submatrix_apply, Function.update_of_ne ha]

theorem derivation_minor [Algebra ℤ R] (D : Derivation ℤ R R) (P : Matrix n s R)
    (B : Matrix n n R) (C : Matrix s s R)
    (h : P.map D = P * C - B * P)
    (r : ℕ) (I : Fin r → n) (J : Fin r → s) :
    D (P.submatrix I J).det =
      (∑ j : Fin r, ∑ k : s, C k (J j) *
        (P.submatrix I (Function.update J j k)).det) -
      (∑ i : Fin r, ∑ k : n, B (I i) k *
        (P.submatrix (Function.update I i k) J).det) := by
  classical
  rw [derivation_det_variation]
  have hm : (P.submatrix I J).map D =
      (P * C).submatrix I J - (B * P).submatrix I J := by
    ext i j
    exact congrArg (fun M : Matrix n s R => M (I i) (J j)) h
  rw [hm, variation_sub, variation_right, variation_left]

theorem derivation_minor_mem [Algebra ℤ R] (D : Derivation ℤ R R) (P : Matrix n s R)
    (B : Matrix n n R) (C : Matrix s s R)
    (h : P.map D = P * C - B * P) (r : ℕ)
    {x : R} (hx : x ∈ minorIdeal P r) : D x ∈ minorIdeal P r := by
  classical
  change x ∈ Ideal.span _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨I, J⟩, rfl⟩ := hx
    rw [derivation_minor D P B C h]
    apply (minorIdeal P r).sub_mem
    · exact (minorIdeal P r).sum_mem fun j _ =>
        (minorIdeal P r).sum_mem fun k _ =>
          (minorIdeal P r).mul_mem_left _ (minor_mem P r I (Function.update J j k))
    · exact (minorIdeal P r).sum_mem fun i _ =>
        (minorIdeal P r).sum_mem fun k _ =>
          (minorIdeal P r).mul_mem_left _ (minor_mem P r (Function.update I i k) J)
  | zero => simpa only [map_zero] using (minorIdeal P r).zero_mem
  | add x y _ _ ihx ihy =>
    simpa only [map_add] using (minorIdeal P r).add_mem ihx ihy
  | smul a x hx ih =>
    rw [smul_eq_mul, D.leibniz]
    apply (minorIdeal P r).add_mem ((minorIdeal P r).smul_mem a ih)
    simpa only [smul_eq_mul, mul_comm] using (minorIdeal P r).smul_mem (D a) hx

theorem minorIdeal_eq_top [Algebra ℤ R] {ι : Type*} (D : ι → Derivation ℤ R R)
    (simple : ∀ J : Ideal R, J ≠ ⊥ → (∀ i x, x ∈ J → D i x ∈ J) → J = ⊤)
    (P : Matrix n s R) (B : ι → Matrix n n R) (C : ι → Matrix s s R)
    (h : ∀ i, P.map (D i) = P * C i - B i * P) (r : ℕ)
    (hne : ∃ I : Fin r → n, ∃ J : Fin r → s, (P.submatrix I J).det ≠ 0) :
    minorIdeal P r = ⊤ := by
  apply simple (minorIdeal P r)
  · intro hz
    obtain ⟨I, J, hm⟩ := hne
    exact hm (by simpa only [hz, Submodule.mem_bot] using minor_mem P r I J)
  · exact fun i _ hx => derivation_minor_mem (D i) P (B i) (C i) (h i) r hx

theorem exists_specialized_minor (P : Matrix n s R) (r : ℕ)
    (htop : minorIdeal P r = ⊤)
    {L : Type*} [CommRing L] [Nontrivial L] (ρ : R →+* L) :
    ∃ I : Fin r → n, ∃ J : Fin r → s, ((P.map ρ).submatrix I J).det ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hker : minorIdeal P r ≤ RingHom.ker ρ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨I, J⟩, rfl⟩
    change ρ (P.submatrix I J).det = 0
    rw [ρ.map_det]
    exact h I J
  have h1 : (1 : R) ∈ minorIdeal P r := by rw [htop]; trivial
  have hbad : ρ 1 = 0 := hker h1
  exact one_ne_zero (by simpa only [map_one] using hbad)

theorem rank_specialize_ge (P : Matrix n s R) (r : ℕ)
    (htop : minorIdeal P r = ⊤)
    {L : Type*} [Field L] (ρ : R →+* L) :
    r ≤ (P.map ρ).rank := by
  classical
  obtain ⟨I, J, hminor⟩ := exists_specialized_minor P r htop ρ
  have hr : ((P.map ρ).submatrix I J).rank = r := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hminor
  rw [← hr]
  exact Matrix.rank_submatrix_le _ I J

theorem exists_generator_connection [Algebra ℤ R] (D : Derivation ℤ R R)
    (P : Matrix n s R) (B : Matrix n n R) (N : Submodule R (n → R))
    (hP : LinearMap.range P.mulVecLin = N)
    (stable : ∀ v ∈ N, (fun i => D (v i) + B.mulVec v i) ∈ N) :
    ∃ C : Matrix s s R, P.map D = P * C - B * P := by
  classical
  have hcol (j : s) : (fun i => P i j) ∈ N := by
    rw [← hP, Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have lifts (j : s) :
      (fun i => D (P i j) + B.mulVec (fun k => P k j) i) ∈ LinearMap.range P.mulVecLin := by
    rw [hP]
    exact stable _ (hcol j)
  choose c hc using lifts
  let C : Matrix s s R := fun i j => c j i
  refine ⟨C, ?_⟩
  ext i j
  have he := congrFun (hc j) i
  change (∑ k, P i k * c j k) = D (P i j) + ∑ k, B i k * P k j at he
  change D (P i j) = (∑ k, P i k * c j k) - ∑ k, B i k * P k j
  exact eq_sub_iff_add_eq.mpr he.symm

theorem exists_noetherian_generator_connections [Algebra ℤ R] [IsNoetherianRing R]
    {ι : Type*} (D : ι → Derivation ℤ R R) (B : ι → Matrix n n R)
    (N : Submodule R (n → R))
    (stable : ∀ a v, v ∈ N → (fun i => D a (v i) + (B a).mulVec v i) ∈ N) :
    ∃ (s : ℕ) (P : Matrix n (Fin s) R) (C : ι → Matrix (Fin s) (Fin s) R),
      LinearMap.range P.mulVecLin = N ∧ ∀ a, P.map (D a) = P * C a - B a * P := by
  classical
  obtain ⟨s, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian N)
  let P : Matrix n (Fin s) R := fun i j => v j i
  have hP : LinearMap.range P.mulVecLin = N := (Matrix.range_mulVecLin P).trans hv
  choose C hC using fun a => exists_generator_connection (D a) P (B a) N hP (stable a)
  exact ⟨s, P, C, hP, hC⟩

end Rectangular
end DifferentialMinorStability

section PrimeConnection

open Finset Nat

section AdditiveConnection
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem iterate_smul (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (n : ℕ) (a : R) (x : M) :
    T^[n] (a • x) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] a • T^[ij.2] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := M) (fun i j => D^[i] a • T^[j] x) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, h,
      smul_add, sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

theorem prime_antidiagonal_sum (p : ℕ) (hp : p.Prime) [CharP R p] (f : ℕ → ℕ → M) :
    (∑ ij ∈ antidiagonal p, p.choose ij.1 • f ij.1 ij.2) = f 0 p + f p 0 := by
  classical
  have hsub : ({(0, p), (p, 0)} : Finset (ℕ × ℕ)) ⊆ antidiagonal p := by
    intro ij hij
    simp only [mem_insert, mem_singleton] at hij
    rcases hij with rfl | rfl <;> simp
  have hsum := Finset.sum_subset hsub (f := fun ij : ℕ × ℕ => p.choose ij.1 • f ij.1 ij.2) (by
    rintro ⟨i, j⟩ hij hnot
    have heq : i + j = p := mem_antidiagonal.1 hij
    have hi0 : i ≠ 0 := by
      intro hi; have hj : j = p := by omega
      exact hnot (by simp [hi, hj])
    have hip : i < p := by
      by_contra hi
      have hieq : i = p := by omega
      have hjeq : j = 0 := by omega
      exact hnot (by simp [hieq, hjeq])
    have hc : (p.choose i : R) = 0 :=
      (CharP.cast_eq_zero_iff R p _).2 (hp.dvd_choose_self hi0 hip)
    rw [← Nat.cast_smul_eq_nsmul R, hc, zero_smul])
  rw [← hsum]
  simp [hp.ne_zero, Ne.symm hp.ne_zero]

theorem iterate_prime_smul (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) (x : M) :
    T^[p] (a • x) = a • T^[p] x + D^[p] a • x := by
  rw [iterate_smul D T h, prime_antidiagonal_sum (R := R) p hp (fun i j => D^[i] a • T^[j] x)]
  rfl

theorem iterate_add (T : M →+ M) (n : ℕ) (x y : M) :
    T^[n] (x + y) = T^[n] x + T^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

def primeLinearMap (D : R →+ R) (T : M →+ M)
    (h : ∀ a x, T (a • x) = a • T x + D a • x)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) : M →ₗ[R] M where
  toFun := T^[p]
  map_add' := iterate_add T p
  map_smul' a x := by
    change T^[p] (a • x) = a • T^[p] x
    rw [iterate_prime_smul D T h p hp, hD, zero_smul, add_zero]

theorem iterate_mem (T : M →+ M) (N : Submodule R M)
    (hN : ∀ x, x ∈ N → T x ∈ N) (n : ℕ) (x : M) (hx : x ∈ N) :
    T^[n] x ∈ N := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hN _ ih

end AdditiveConnection

def primeIterate {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (p : ℕ) (hp : p.Prime) [CharP R p] :
    Derivation k R R :=
  Derivation.mk' (D.toLinearMap ^ p) (by
    intro a b
    simp only [Module.End.pow_apply]
    have hfun : (D.toLinearMap.toAddMonoidHom : R → R) = (D.toLinearMap : R → R) := rfl
    have h (x y : R) : D.toLinearMap.toAddMonoidHom (x • y) =
        x • D.toLinearMap.toAddMonoidHom y + D.toLinearMap.toAddMonoidHom x • y := by
      change D (x * y) = x * D y + D x * y
      simpa only [smul_eq_mul, mul_comm] using D.leibniz x y
    have him := iterate_prime_smul D.toLinearMap.toAddMonoidHom
      D.toLinearMap.toAddMonoidHom h p hp a b
    simpa only [hfun, smul_eq_mul, mul_comm] using him)

@[simp] theorem primeIterate_apply {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) :
    primeIterate D p hp a = D^[p] a := Module.End.pow_apply D.toLinearMap p a

def primeIterateInt {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (p : ℕ) (hp : p.Prime) [CharP R p] :
    Derivation ℤ R R :=
  mkIntDeriv
    { toFun := D^[p]
      map_zero' := by
        induction p with
        | zero => rfl
        | succ n _ => simp [Function.iterate_succ_apply']
      map_add' := iterate_add D.toLinearMap.toAddMonoidHom p }
    (by
      cases p with
      | zero => exact absurd rfl hp.ne_zero
      | succ n => simp)
    (fun a b => by
      change D^[p] (a * b) = a * D^[p] b + b * D^[p] a
      have hfun : (D.toLinearMap.toAddMonoidHom : R → R) = (D : R → R) := rfl
      have h (x y : R) : D.toLinearMap.toAddMonoidHom (x • y) =
          x • D.toLinearMap.toAddMonoidHom y + D.toLinearMap.toAddMonoidHom x • y := by
        change D (x * y) = x * D y + D x * y
        simpa only [smul_eq_mul, mul_comm] using D.leibniz x y
      have him := iterate_prime_smul D.toLinearMap.toAddMonoidHom
        D.toLinearMap.toAddMonoidHom h p hp a b
      simpa only [hfun, smul_eq_mul, mul_comm] using him)

@[simp] theorem primeIterateInt_apply {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) :
    primeIterateInt D p hp a = D^[p] a := rfl

theorem pderiv_prime_zero {k σ : Type*} [CommRing k] [DecidableEq σ] (i : σ)
    (p : ℕ) (hp : p.Prime) [CharP k p] (f : MvPolynomial σ k) :
    (MvPolynomial.pderiv i)^[p] f = 0 := by
  have hz : primeIterate (MvPolynomial.pderiv i :
      Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) p hp = 0 := by
    apply MvPolynomial.derivation_ext
    intro j
    change ((MvPolynomial.pderiv i).toLinearMap ^ p) (MvPolynomial.X j) = 0
    apply Module.End.pow_map_zero_of_le hp.two_le
    change MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.X j)) = 0
    by_cases hj : j = i
    · subst j; simp
    · rw [MvPolynomial.pderiv_X_of_ne hj, map_zero]
  have h := congrArg (fun D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) => D f) hz
  simpa only [primeIterate_apply, Derivation.zero_apply] using h

theorem localizedPartial_prime_zero {k σ S : Type*} [CommRing k] [DecidableEq σ]
    [CommRing S] [Algebra ℤ S] [Algebra (MvPolynomial σ k) S]
    (M : Submonoid (MvPolynomial σ k)) [IsLocalization M S] (i : σ)
    (D : Derivation ℤ S S)
    (hD : ∀ f : MvPolynomial σ k,
      D (algebraMap (MvPolynomial σ k) S f) =
        algebraMap (MvPolynomial σ k) S (MvPolynomial.pderiv i f))
    (p : ℕ) (hp : p.Prime) [CharP k p] [CharP S p] (z : S) : D^[p] z = 0 := by
  have hi (n : ℕ) (f : MvPolynomial σ k) :
      D^[n] (algebraMap (MvPolynomial σ k) S f) =
        algebraMap (MvPolynomial σ k) S ((MvPolynomial.pderiv i)^[n] f) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hD, Function.iterate_succ_apply']
  let E := primeIterateInt D p hp
  have hbase (f : MvPolynomial σ k) : E (algebraMap (MvPolynomial σ k) S f) = 0 := by
    dsimp only [E]
    rw [primeIterateInt_apply, hi, pderiv_prime_zero i p hp, map_zero]
  have he : E z = 0 := by
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M z
    have hz := congrArg E hs
    simp only [Derivation.leibniz, hbase, smul_eq_mul, mul_zero, zero_add] at hz
    exact (IsLocalization.map_units S s).mul_left_cancel (by simpa only [mul_zero] using hz)
  simpa only [E, primeIterateInt_apply] using he

section MatrixConnections
variable {R L n : Type*} [CommRing R] [Algebra ℤ R] [CommRing L] [Fintype n]

def matrixConnection (D : Derivation ℤ R R) (B : Matrix n n R) : (n → R) →+ (n → R) where
  toFun v := fun i => D (v i) + B.mulVec v i
  map_zero' := by ext i; simp
  map_add' v w := by
    ext i
    change D (v i + w i) + B.mulVec (v + w) i =
      (D (v i) + B.mulVec v i) + (D (w i) + B.mulVec w i)
    rw [map_add, Matrix.mulVec_add]
    change (D (v i) + D (w i)) + (B.mulVec v i + B.mulVec w i) = _
    abel

theorem matrixConnection_smul (D : Derivation ℤ R R) (B : Matrix n n R)
    (a : R) (v : n → R) :
    matrixConnection D B (a • v) = a • matrixConnection D B v + D a • v := by
  ext i
  have hB := congrFun (map_smul B.mulVecLin a v) i
  change B.mulVec (a • v) i = a * B.mulVec v i at hB
  change D (a * v i) + B.mulVec (a • v) i = a * (D (v i) + B.mulVec v i) + D a * v i
  rw [hB, D.leibniz]
  simp only [smul_eq_mul]
  ring

omit [Fintype n] in
theorem derivation_mulVec {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (P : Matrix n s R) (w : s → R) :
    (fun i => D (P.mulVec w i)) =
      (P.map D).mulVec w + P.mulVec (fun j => D (w j)) := by
  classical
  ext i
  change D (∑ j, P i j * w j) = (∑ j, D (P i j) * w j) + ∑ j, P i j * D (w j)
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.leibniz]
  simp only [smul_eq_mul]
  ring

theorem matrixConnection_mulVec {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (C : Matrix s s R) (hP : P.map D = P * C - B * P) (w : s → R) :
    matrixConnection D B (P.mulVec w) = P.mulVec ((fun j => D (w j)) + C.mulVec w) := by
  change (fun i => D (P.mulVec w i)) + B.mulVec (P.mulVec w) = _
  rw [derivation_mulVec D P w, hP, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

theorem matrixConnection_range_stable {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (C : Matrix s s R) (hP : P.map D = P * C - B * P)
    (v : n → R) (hv : v ∈ LinearMap.range P.mulVecLin) :
    matrixConnection D B v ∈ LinearMap.range P.mulVecLin := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨(fun j => D (w j)) + C.mulVec w, (matrixConnection_mulVec D B P C hP w).symm⟩

def primeMatrix [DecidableEq n] (D : Derivation ℤ R R) (B : Matrix n n R)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) : Matrix n n R :=
  LinearMap.toMatrix' (primeLinearMap D.toLinearMap.toAddMonoidHom (matrixConnection D B)
    (matrixConnection_smul D B) p hp hD)

theorem primeMatrix_mulVec [DecidableEq n] (D : Derivation ℤ R R) (B : Matrix n n R)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0) (v : n → R) :
    (primeMatrix D B p hp hD).mulVec v = (matrixConnection D B)^[p] v :=
  LinearMap.toMatrix'_mulVec _ v

omit [Algebra ℤ R] in
theorem linearMap_generator_matrix [DecidableEq n] {s : Type*} [Fintype s]
    (T : (n → R) →ₗ[R] (n → R)) (P : Matrix n s R)
    (stable : ∀ v, v ∈ LinearMap.range P.mulVecLin → T v ∈ LinearMap.range P.mulVecLin) :
    ∃ Q : Matrix s s R, LinearMap.toMatrix' T * P = P * Q := by
  classical
  have hcol (j : s) : (fun i => P i j) ∈ LinearMap.range P.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using fun j => stable (fun i => P i j) (hcol j)
  let Q : Matrix s s R := fun i j => c j i
  refine ⟨Q, ?_⟩
  ext i j
  exact (congrFun (LinearMap.toMatrix'_mulVec T (fun k => P k j)) i).trans (congrFun (hc j) i).symm

omit [Algebra ℤ R] in
theorem specialized_range_stable {s : Type*} [Fintype s]
    (ρ : R →+* L) (A : Matrix n n R) (P : Matrix n s R) (Q : Matrix s s R)
    (h : A * P = P * Q) (v : n → L)
    (hv : v ∈ LinearMap.range (P.map ρ).mulVecLin) :
    (A.map ρ).mulVec v ∈ LinearMap.range (P.map ρ).mulVecLin := by
  classical
  have hm : A.map ρ * P.map ρ = P.map ρ * Q.map ρ := by
    ext i j
    have he := congrArg ρ (congrFun (congrFun h i) j)
    simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] using he
  obtain ⟨w, rfl⟩ := hv
  refine ⟨(Q.map ρ).mulVec w, ?_⟩
  change (P.map ρ).mulVec ((Q.map ρ).mulVec w) = (A.map ρ).mulVec ((P.map ρ).mulVec w)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]

theorem primeMatrix_specialized_range_stable [DecidableEq n] {s : Type*} [Fintype s]
    (D : Derivation ℤ R R) (B : Matrix n n R) (P : Matrix n s R)
    (stable : ∀ v, v ∈ LinearMap.range P.mulVecLin →
      matrixConnection D B v ∈ LinearMap.range P.mulVecLin)
    (p : ℕ) (hp : p.Prime) [CharP R p] (hD : ∀ a, D^[p] a = 0)
    (ρ : R →+* L) (v : n → L) (hv : v ∈ LinearMap.range (P.map ρ).mulVecLin) :
    ((primeMatrix D B p hp hD).map ρ).mulVec v ∈ LinearMap.range (P.map ρ).mulVecLin := by
  let T := primeLinearMap D.toLinearMap.toAddMonoidHom (matrixConnection D B)
    (matrixConnection_smul D B) p hp hD
  obtain ⟨Q, hQ⟩ := linearMap_generator_matrix T P (fun x hx =>
    iterate_mem (matrixConnection D B) (LinearMap.range P.mulVecLin) stable p x hx)
  exact specialized_range_stable ρ (primeMatrix D B p hp hD) P Q hQ v hv

end MatrixConnections
end PrimeConnection

end FptArithmeticSimplicity


