-- Prove2me | Definitions.hex_04.hex_08.Def_HodgeComputerFPT_NormContactSeed
-- name    : HodgeComputerFPT_NormContactSeed
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:55:21.673348+00:00
-- url     : https://prove2.me/theorems/0408ae24-7166-581b-a3dd-51defd1d813c
-- title:
--   Explicit Norm-Contact Polynomial Map `Ψ_cyc : A^45 → A^44` and `ℤ`-Rational Seed
-- statement:
--   Defines the 45-parameter norm-contact polynomial map
--   `Ψ_cyc(Q1, Q2, g2, A, B) = Q1^3 + Q2 * g2 + A^2 - B^2` into the 44-dimensional space
--   `E44` of `σ`-even degree-6 polynomials in `(a, b, c, d)` (matching `FptMonomials.E44`),
--   along with an explicit small-integer seed `seedZ ∈ {-1, 0, 1, 2}^45` (`chartDelta = 1` over `ℤ`).
--
--   Using balanced-tree 3-variable homogeneous Kronecker encoding (`PolynomialDigits.eval_injective_bounded`),
--   the determinant lift `det(I + 7A) ≡ 1 (mod 7)`, and exact integer tangent/dual witnesses, we prove
--   over every characteristic-0 field `K` (0 `sorry`, no `native_decide`):
--   1. `seed_jac_sub_det_ne_zero`: `rank(dΨ_cyc(seedZ)) = 44 / 44` (`det ≠ 0` in `ℤ`),
--   2. `seed_C0_smooth`: `C_0 = {Q2 = A + B = 0} ⊂ P^3` is smooth,
--   3. `seed_artinian_regular`: `(Q2, A + B, 3 Q1^2, g2)` has no nontrivial zero in `K^4`,
--   4. `seed_H0_smooth`: `H_0 = Ψ_cyc(seedZ)` is smooth (`J(H_0)` has no nontrivial zero in `K^4`),
--   5. `seed_jac_mulVec_tangentZ` and `seed_test_not_mem_artinian`: exact integer kernel vector
--   `seedTangentZ ∈ ker(dΨ_cyc(seedZ))` and exact integer dual `ellOfQuad` showing
--   `-seedQ1 * a^3*c * seedDhZ ∉ (seedQ2, seedCurveH, 3*seedQ1^2, seedG2)` over every char-0 field...
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactSeed.lean

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Definitions.hex_e7.hex_d2.Def_HodgeComputerFormal_PolynomialDigitCheck
import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials

/-!
# Explicit Norm-Contact Polynomial Map `Ψ_cyc : A^45 → A^44` and `ℤ`-Rational Seed

Defines the 45-parameter norm-contact polynomial map
`Ψ_cyc(Q1, Q2, g2, A, B) = Q1^3 + Q2 * g2 + A^2 - B^2` into the 44-dimensional space
`E44` of `σ`-even degree-6 polynomials in `(a, b, c, d)` (matching `FptMonomials.E44`),
along with an explicit small-integer seed `seedZ ∈ {-1, 0, 1, 2}^45` (`chartDelta = 1` over `ℤ`).

Using balanced-tree 3-variable homogeneous Kronecker encoding (`PolynomialDigits.eval_injective_bounded`),
the determinant lift `det(I + 7A) ≡ 1 (mod 7)`, and exact integer tangent/dual witnesses, we prove
over every characteristic-0 field `K` (0 `sorry`, no `native_decide`):
1. `seed_jac_sub_det_ne_zero`: `rank(dΨ_cyc(seedZ)) = 44 / 44` (`det ≠ 0` in `ℤ`),
2. `seed_C0_smooth`: `C_0 = {Q2 = A + B = 0} ⊂ P^3` is smooth,
3. `seed_artinian_regular`: `(Q2, A + B, 3 Q1^2, g2)` has no nontrivial zero in `K^4`,
4. `seed_H0_smooth`: `H_0 = Ψ_cyc(seedZ)` is smooth (`J(H_0)` has no nontrivial zero in `K^4`),
5. `seed_jac_mulVec_tangentZ` and `seed_test_not_mem_artinian`: exact integer kernel vector
   `seedTangentZ ∈ ker(dΨ_cyc(seedZ))` and exact integer dual `ellOfQuad` showing
   `-seedQ1 * a^3*c * seedDhZ ∉ (seedQ2, seedCurveH, 3*seedQ1^2, seedG2)` over every char-0 field `K`.
-/

set_option autoImplicit false

namespace FptNormContactSeed

open MvPolynomial FptMonomials PolynomialEncoding.PolynomialDigits

/-! ## 1. Parameter Monomial Blocks (`5 + 5 + 19 + 8 + 8 = 45`) -/

def Q1Mons : Fin 5 → Tuple :=
  ![![0, 0, 0, 2], ![0, 0, 1, 1], ![0, 0, 2, 0], ![0, 2, 0, 0], ![2, 0, 0, 0]]

def Q2Mons : Fin 5 → Tuple :=
  ![![0, 0, 0, 2], ![0, 0, 1, 1], ![0, 0, 2, 0], ![0, 2, 0, 0], ![2, 0, 0, 0]]

def g2Mons : Fin 19 → Tuple :=
  ![![0, 0, 0, 4], ![0, 0, 1, 3], ![0, 0, 2, 2], ![0, 0, 3, 1], ![0, 0, 4, 0], ![0, 2, 0, 2], ![0, 2, 1, 1], ![0, 2, 2, 0], ![0, 4, 0, 0], ![1, 1, 0, 2], ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 3, 0, 0], ![2, 0, 0, 2], ![2, 0, 1, 1], ![2, 0, 2, 0], ![2, 2, 0, 0], ![3, 1, 0, 0], ![4, 0, 0, 0]]

def AMons : Fin 8 → Tuple :=
  ![![0, 1, 0, 2], ![0, 1, 1, 1], ![0, 1, 2, 0], ![0, 3, 0, 0], ![1, 0, 0, 2], ![1, 0, 1, 1], ![1, 0, 2, 0], ![3, 0, 0, 0]]

def BMons : Fin 8 → Tuple :=
  ![![0, 0, 0, 3], ![0, 0, 1, 2], ![0, 0, 2, 1], ![0, 0, 3, 0], ![0, 2, 0, 1], ![0, 2, 1, 0], ![2, 0, 0, 1], ![2, 0, 1, 0]]

def B4Mons : Fin 16 → Tuple :=
  ![![0, 1, 0, 3], ![0, 1, 1, 2], ![0, 1, 2, 1], ![0, 1, 3, 0], ![0, 3, 0, 1], ![0, 3, 1, 0], ![1, 0, 0, 3], ![1, 0, 1, 2], ![1, 0, 2, 1], ![1, 0, 3, 0], ![1, 2, 0, 1], ![1, 2, 1, 0], ![2, 1, 0, 1], ![2, 1, 1, 0], ![3, 0, 0, 1], ![3, 0, 1, 0]]

theorem Q1Mons_deg : ∀ i : Fin 5, totalDeg (Q1Mons i) = 2 := by decide
theorem Q2Mons_deg : ∀ i : Fin 5, totalDeg (Q2Mons i) = 2 := by decide
theorem g2Mons_deg : ∀ i : Fin 19, totalDeg (g2Mons i) = 4 := by decide
theorem AMons_deg : ∀ i : Fin 8, totalDeg (AMons i) = 3 := by decide
theorem BMons_deg : ∀ i : Fin 8, totalDeg (BMons i) = 3 := by decide
theorem B4Mons_deg : ∀ i : Fin 16, totalDeg (B4Mons i) = 4 := by decide

theorem Q1Mons_even : ∀ i : Fin 5, yParity (Q1Mons i) = 0 := by decide
theorem Q2Mons_even : ∀ i : Fin 5, yParity (Q2Mons i) = 0 := by decide
theorem g2Mons_even : ∀ i : Fin 19, yParity (g2Mons i) = 0 := by decide
theorem AMons_even : ∀ i : Fin 8, yParity (AMons i) = 0 := by decide
theorem BMons_odd : ∀ i : Fin 8, yParity (BMons i) = 1 := by decide

/-! ## 2. Universal Polynomial Map `Ψ_cyc : A^45 → A^44` -/

noncomputable section UniversalMap

variable {R : Type*} [CommRing R]

theorem exp_degree_eq (e : Exp) : e.degree = e 0 + e 1 + e 2 + e 3 := by
  change ∑ i ∈ e.support, e i = e 0 + e 1 + e 2 + e 3
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_four]

theorem weight_one_eq (e : Exp) : (Finsupp.weight (1 : Fin 4 → ℕ)) e = e 0 + e 1 + e 2 + e 3 := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact exp_degree_eq e

theorem coeff_finset_sum {ι S : Type*} [CommSemiring S] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) S) (m : Exp) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.coeff_add, ih]

theorem isHomogeneous_coeff_deg {S : Type*} [CommSemiring S] {p : MvPolynomial (Fin 4) S}
    {d : ℕ} (hp : p.IsHomogeneous d) {e : Exp} (he : p.coeff e ≠ 0) :
    e 0 + e 1 + e 2 + e 3 = d := by
  rw [← weight_one_eq]
  exact hp he

theorem isHomogeneous_nsmul {S : Type*} [CommSemiring S] {p : MvPolynomial (Fin 4) S}
    {d : ℕ} (hp : p.IsHomogeneous d) (n : ℕ) : (n • p).IsHomogeneous d := by
  rw [nsmul_eq_mul, ← map_natCast (MvPolynomial.C : S →+* MvPolynomial (Fin 4) S) n]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (n : S)).mul hp

theorem isHomogeneous_zsmul {S : Type*} [CommRing S] {p : MvPolynomial (Fin 4) S}
    {d : ℕ} (hp : p.IsHomogeneous d) (n : ℤ) : (n • p).IsHomogeneous d := by
  rw [zsmul_eq_mul, ← map_intCast (MvPolynomial.C : S →+* MvPolynomial (Fin 4) S) n]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (n : S)).mul hp

def polyQ1 (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 5, monomial (toExp (Q1Mons i)) (z ⟨i.val, by omega⟩)

def polyQ2 (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  monomial (toExp ![1, 1, 0, 0]) (1 : R) +
    ∑ i : Fin 5, monomial (toExp (Q2Mons i)) (z ⟨5 + i.val, by omega⟩)

def polyG2 (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 19, monomial (toExp (g2Mons i)) (z ⟨10 + i.val, by omega⟩)

def polyA (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 8, monomial (toExp (AMons i)) (z ⟨29 + i.val, by omega⟩)

def polyB (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  ∑ i : Fin 8, monomial (toExp (BMons i)) (z ⟨37 + i.val, by omega⟩)

def polyCurveH (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  polyA z + polyB z

/-- The explicit polynomial norm-contact map `Ψ_cyc(z) = Q1^3 + Q2 * g2 + A^2 - B^2`. -/
def psiPoly (z : Fin 45 → R) : MvPolynomial (Fin 4) R :=
  (polyQ1 z) ^ 3 + polyQ2 z * polyG2 z + (polyA z) ^ 2 - (polyB z) ^ 2

/-- Coordinate `e : Fin 44` of `Ψ_cyc(z)` in the `FptMonomials.E44` basis. -/
def psiCoord (e : Fin 44) (z : Fin 45 → R) : R :=
  (psiPoly z).coeff (toExp (E44 e))

/-- The universal coordinate polynomial `Ψ_cyc^*(t_e) ∈ R[z_0, …, z_44]`. -/
def psiCoordPoly (R : Type*) [CommRing R] (e : Fin 44) : MvPolynomial (Fin 45) R :=
  psiCoord e (fun j => MvPolynomial.X j)

/-- Pullback algebra homomorphism `Ψ_cyc^* : R[t_0, …, t_43] →ₐ[R] R[z_0, …, z_44]`. -/
def psiPullback (R : Type*) [CommRing R] : MvPolynomial (Fin 44) R →ₐ[R] MvPolynomial (Fin 45) R :=
  MvPolynomial.aeval (psiCoordPoly R)

theorem map_polyQ1 {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyQ1 z) = polyQ1 (fun j => φ (z j)) := by
  simp only [polyQ1, map_sum, map_monomial]

theorem map_polyQ2 {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyQ2 z) = polyQ2 (fun j => φ (z j)) := by
  simp only [polyQ2, map_add, map_sum, map_monomial, map_one]

theorem map_polyG2 {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyG2 z) = polyG2 (fun j => φ (z j)) := by
  simp only [polyG2, map_sum, map_monomial]

theorem map_polyA {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyA z) = polyA (fun j => φ (z j)) := by
  simp only [polyA, map_sum, map_monomial]

theorem map_polyB {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyB z) = polyB (fun j => φ (z j)) := by
  simp only [polyB, map_sum, map_monomial]

theorem map_polyCurveH {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (polyCurveH z) = polyCurveH (fun j => φ (z j)) := by
  simp only [polyCurveH, map_add, map_polyA, map_polyB]

theorem map_psiPoly {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    MvPolynomial.map φ (psiPoly z) = psiPoly (fun j => φ (z j)) := by
  simp only [psiPoly, map_sub, map_add, map_mul, map_pow,
    map_polyQ1, map_polyQ2, map_polyG2, map_polyA, map_polyB]

theorem map_psiCoord {S : Type*} [CommRing S] (φ : R →+* S) (e : Fin 44) (z : Fin 45 → R) :
    φ (psiCoord e z) = psiCoord e (fun j => φ (z j)) := by
  unfold psiCoord
  rw [← MvPolynomial.coeff_map, map_psiPoly]

theorem eval_psiCoordPoly (e : Fin 44) (z : Fin 45 → R) :
    MvPolynomial.eval z (psiCoordPoly R e) = psiCoord e z := by
  unfold psiCoordPoly
  simpa only [MvPolynomial.eval_X] using map_psiCoord (MvPolynomial.eval z) e (fun j => MvPolynomial.X j)

theorem isHomogeneous_monomial_toExp (t : Tuple) (c : R) (d : ℕ) (hd : totalDeg t = d) :
    (monomial (toExp t) c).IsHomogeneous d := by
  apply MvPolynomial.isHomogeneous_monomial
  rw [exp_degree_eq]
  exact hd

theorem polyQ1_isHomogeneous (z : Fin 45 → R) : (polyQ1 z).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 2 (Q1Mons_deg i))

theorem polyQ2_isHomogeneous (z : Fin 45 → R) : (polyQ2 z).IsHomogeneous 2 :=
  (isHomogeneous_monomial_toExp ![1, 1, 0, 0] 1 2 (by decide)).add
    (MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 2 (Q2Mons_deg i)))

theorem polyG2_isHomogeneous (z : Fin 45 → R) : (polyG2 z).IsHomogeneous 4 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 4 (g2Mons_deg i))

theorem polyA_isHomogeneous (z : Fin 45 → R) : (polyA z).IsHomogeneous 3 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 3 (AMons_deg i))

theorem polyB_isHomogeneous (z : Fin 45 → R) : (polyB z).IsHomogeneous 3 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial_toExp _ _ 3 (BMons_deg i))

theorem polyCurveH_isHomogeneous (z : Fin 45 → R) : (polyCurveH z).IsHomogeneous 3 :=
  (polyA_isHomogeneous z).add (polyB_isHomogeneous z)

theorem psiPoly_isHomogeneous (z : Fin 45 → R) : (psiPoly z).IsHomogeneous 6 := by
  unfold psiPoly
  have h1 : ((polyQ1 z) ^ 3).IsHomogeneous 6 := by simpa using (polyQ1_isHomogeneous z).pow 3
  have h2 : (polyQ2 z * polyG2 z).IsHomogeneous 6 := by simpa using (polyQ2_isHomogeneous z).mul (polyG2_isHomogeneous z)
  have h3 : ((polyA z) ^ 2).IsHomogeneous 6 := by simpa using (polyA_isHomogeneous z).pow 2
  have h4 : ((polyB z) ^ 2).IsHomogeneous 6 := by simpa using (polyB_isHomogeneous z).pow 2
  exact ((h1.add h2).add h3).sub h4

theorem pderiv_isHomogeneous {p : MvPolynomial (Fin 4) R} {d : ℕ} (hp : p.IsHomogeneous (d + 1))
    (i : Fin 4) : (MvPolynomial.pderiv i p).IsHomogeneous d := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hm rfl
  have hdeg := isHomogeneous_coeff_deg hp hne
  rw [weight_one_eq]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hdeg
  fin_cases i <;> simp at hdeg <;> omega

/-- Explicit 44 × 45 Jacobian matrix `dΨ_cyc(z)` computed via polynomial column products. -/
def psiJacCol (z : Fin 45 → R) (j : Fin 45) : MvPolynomial (Fin 4) R :=
  if h0 : j.val < 5 then
    (3 : R) • (polyQ1 z) ^ 2 * monomial (toExp (Q1Mons ⟨j.val, h0⟩)) 1
  else if h1 : j.val < 10 then
    polyG2 z * monomial (toExp (Q2Mons ⟨j.val - 5, by omega⟩)) 1
  else if h2 : j.val < 29 then
    polyQ2 z * monomial (toExp (g2Mons ⟨j.val - 10, by omega⟩)) 1
  else if h3 : j.val < 37 then
    (2 : R) • polyA z * monomial (toExp (AMons ⟨j.val - 29, by omega⟩)) 1
  else
    (-2 : R) • polyB z * monomial (toExp (BMons ⟨j.val - 37, by omega⟩)) 1

def psiJac (z : Fin 45 → R) : Matrix (Fin 44) (Fin 45) R :=
  fun e j => (psiJacCol z j).coeff (toExp (E44 e))

theorem map_psiJac {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin 45 → R) :
    (psiJac z).map φ = psiJac (fun j => φ (z j)) := by
  ext e j
  simp only [Matrix.map_apply, psiJac, ← MvPolynomial.coeff_map]
  congr 1
  unfold psiJacCol
  split_ifs <;>
    simp only [map_mul, map_pow, map_monomial, map_one, smul_eq_C_mul, map_ofNat, map_neg,
      map_polyQ1, map_polyQ2, map_polyG2, map_polyA, map_polyB]

/-- Intrinsic chart denominator `Δ = (1 - z)(1 - 3z)(1 - 2z)^3`, where `z = λ μ`. -/
def chartDelta (z : Fin 45 → R) : R :=
  let prod := z ⟨9, by omega⟩ * z ⟨7, by omega⟩
  (1 - prod) * (1 - 3 * prod) * (1 - 2 * prod) ^ 3

end UniversalMap

/-! ## 5. Concrete Small-Integer Seed `seedZ` and Mod-7 / Exact-ℤ Representations -/

def seedZ (i : Fin 45) : ℤ :=
  match i.val with | 0 => (1 : ℤ) | 1 => (-1 : ℤ) | 2 => (2 : ℤ) | 3 => (2 : ℤ) | 4 => (1 : ℤ) | 5 => (0 : ℤ) | 6 => (1 : ℤ) | 7 => (0 : ℤ) | 8 => (0 : ℤ) | 9 => (-1 : ℤ) | 10 => (0 : ℤ) | 11 => (1 : ℤ) | 12 => (-1 : ℤ) | 13 => (-1 : ℤ) | 14 => (1 : ℤ) | 15 => (0 : ℤ) | 16 => (1 : ℤ) | 17 => (-1 : ℤ) | 18 => (1 : ℤ) | 19 => (-1 : ℤ) | 20 => (0 : ℤ) | 21 => (1 : ℤ) | 22 => (-1 : ℤ) | 23 => (0 : ℤ) | 24 => (1 : ℤ) | 25 => (0 : ℤ) | 26 => (-1 : ℤ) | 27 => (0 : ℤ) | 28 => (0 : ℤ) | 29 => (1 : ℤ) | 30 => (1 : ℤ) | 31 => (0 : ℤ) | 32 => (-1 : ℤ) | 33 => (0 : ℤ) | 34 => (-1 : ℤ) | 35 => (1 : ℤ) | 36 => (1 : ℤ) | 37 => (0 : ℤ) | 38 => (1 : ℤ) | 39 => (0 : ℤ) | 40 => (0 : ℤ) | 41 => (1 : ℤ) | 42 => (1 : ℤ) | 43 => (1 : ℤ) | 44 => (1 : ℤ) | _ => 0

theorem seed_chartDelta : chartDelta seedZ = 1 := by decide

noncomputable section SeedPolys

def seedQ1 : MvPolynomial (Fin 4) ℤ := polyQ1 seedZ
def seedQ2 : MvPolynomial (Fin 4) ℤ := polyQ2 seedZ
def seedG2 : MvPolynomial (Fin 4) ℤ := polyG2 seedZ
def seedA  : MvPolynomial (Fin 4) ℤ := polyA seedZ
def seedB  : MvPolynomial (Fin 4) ℤ := polyB seedZ
def seedCurveH : MvPolynomial (Fin 4) ℤ := polyCurveH seedZ
def seedH  : MvPolynomial (Fin 4) ℤ := psiPoly seedZ

def seedMinor (i j : Fin 4) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.pderiv i seedQ2 * MvPolynomial.pderiv j seedCurveH -
    MvPolynomial.pderiv j seedQ2 * MvPolynomial.pderiv i seedCurveH

theorem seedQ1_homog : seedQ1.IsHomogeneous 2 := polyQ1_isHomogeneous seedZ
theorem seedQ2_homog : seedQ2.IsHomogeneous 2 := polyQ2_isHomogeneous seedZ
theorem seedG2_homog : seedG2.IsHomogeneous 4 := polyG2_isHomogeneous seedZ
theorem seedA_homog : seedA.IsHomogeneous 3 := polyA_isHomogeneous seedZ
theorem seedB_homog : seedB.IsHomogeneous 3 := polyB_isHomogeneous seedZ
theorem seedCurveH_homog : seedCurveH.IsHomogeneous 3 := polyCurveH_isHomogeneous seedZ
theorem seedH_homog : seedH.IsHomogeneous 6 := psiPoly_isHomogeneous seedZ
theorem seed3Q1sq_homog : ((3 : ℤ) • seedQ1 ^ 2).IsHomogeneous 4 :=
  isHomogeneous_zsmul (by simpa using seedQ1_homog.pow 2) 3
theorem seedDH_homog (i : Fin 4) : (MvPolynomial.pderiv i seedH).IsHomogeneous 5 :=
  pderiv_isHomogeneous seedH_homog i
theorem seedMinor_homog (i j : Fin 4) : (seedMinor i j).IsHomogeneous 3 := by
  unfold seedMinor
  have h1 := (pderiv_isHomogeneous seedQ2_homog i).mul (pderiv_isHomogeneous seedCurveH_homog j)
  have h2 := (pderiv_isHomogeneous seedQ2_homog j).mul (pderiv_isHomogeneous seedCurveH_homog i)
  exact h1.sub h2

end SeedPolys

def pivCols (i : Fin 44) : Fin 45 :=
  match i.val / 16 with
    | 0 => match i.val % 16 with | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | 3 => ⟨3, by omega⟩ | 4 => ⟨4, by omega⟩ | 5 => ⟨5, by omega⟩ | 6 => ⟨6, by omega⟩ | 7 => ⟨7, by omega⟩ | 8 => ⟨8, by omega⟩ | 9 => ⟨9, by omega⟩ | 10 => ⟨10, by omega⟩ | 11 => ⟨11, by omega⟩ | 12 => ⟨12, by omega⟩ | 13 => ⟨13, by omega⟩ | 14 => ⟨14, by omega⟩ | 15 => ⟨15, by omega⟩ | _ => ⟨0, by omega⟩
    | 1 => match i.val % 16 with | 0 => ⟨16, by omega⟩ | 1 => ⟨17, by omega⟩ | 2 => ⟨18, by omega⟩ | 3 => ⟨19, by omega⟩ | 4 => ⟨20, by omega⟩ | 5 => ⟨21, by omega⟩ | 6 => ⟨22, by omega⟩ | 7 => ⟨23, by omega⟩ | 8 => ⟨24, by omega⟩ | 9 => ⟨25, by omega⟩ | 10 => ⟨26, by omega⟩ | 11 => ⟨27, by omega⟩ | 12 => ⟨28, by omega⟩ | 13 => ⟨29, by omega⟩ | 14 => ⟨30, by omega⟩ | 15 => ⟨31, by omega⟩ | _ => ⟨0, by omega⟩
    | 2 => match i.val % 16 with | 0 => ⟨32, by omega⟩ | 1 => ⟨33, by omega⟩ | 2 => ⟨34, by omega⟩ | 3 => ⟨35, by omega⟩ | 4 => ⟨36, by omega⟩ | 5 => ⟨37, by omega⟩ | 6 => ⟨38, by omega⟩ | 7 => ⟨39, by omega⟩ | 8 => ⟨40, by omega⟩ | 9 => ⟨41, by omega⟩ | 10 => ⟨42, by omega⟩ | 11 => ⟨44, by omega⟩ | _ => ⟨0, by omega⟩
    | _ => ⟨0, by omega⟩

def seedTangentZ (i : Fin 45) : ℤ :=
  match i.val with | 0 => (0 : ℤ) | 1 => (30156380 : ℤ) | 2 => (-7819654 : ℤ) | 3 => (-2314394 : ℤ) | 4 => (4845878 : ℤ) | 5 => (-436977630 : ℤ) | 6 => (-379492134 : ℤ) | 7 => (93835848 : ℤ) | 8 => (175278996 : ℤ) | 9 => (-106928928 : ℤ) | 10 => (180523062 : ℤ) | 11 => (332718024 : ℤ) | 12 => (-446329578 : ℤ) | 13 => (496491438 : ℤ) | 14 => (17615574 : ℤ) | 15 => (-879199326 : ℤ) | 16 => (963549858 : ℤ) | 17 => (-202720878 : ℤ) | 18 => (175278996 : ℤ) | 19 => (-1876396548 : ℤ) | 20 => (273108216 : ℤ) | 21 => (-1040475552 : ℤ) | 22 => (427109112 : ℤ) | 23 => (-230671848 : ℤ) | 24 => (2659997058 : ℤ) | 25 => (-822095202 : ℤ) | 26 => (-1420937466 : ℤ) | 27 => (-1579073748 : ℤ) | 28 => (-1579073748 : ℤ) | 29 => (-79521123 : ℤ) | 30 => (392898144 : ℤ) | 31 => (-55725711 : ℤ) | 32 => (73753134 : ℤ) | 33 => (-308750346 : ℤ) | 34 => (811322418 : ℤ) | 35 => (13114269 : ℤ) | 36 => (-796805691 : ℤ) | 37 => (-82992714 : ℤ) | 38 => (92903139 : ℤ) | 39 => (481619829 : ℤ) | 40 => (-67000638 : ℤ) | 41 => (-79100922 : ℤ) | 42 => (-59686515 : ℤ) | 43 => (-178876788 : ℤ) | 44 => (-355298034 : ℤ) | _ => 0

theorem seedTangentZ_free_ne_zero : seedTangentZ ⟨43, by omega⟩ ≠ 0 := by decide

noncomputable section SeedArtinianDual

def seedDhZ : MvPolynomial (Fin 4) ℤ := polyCurveH seedTangentZ

def seedTestZ : MvPolynomial (Fin 4) ℤ :=
  -seedQ1 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * seedDhZ

def artinianGensZ : Fin 4 → MvPolynomial (Fin 4) ℤ :=
  ![seedQ2, seedCurveH, (3 : ℤ) • seedQ1 ^ 2, seedG2]

end SeedArtinianDual

def degs_C0 : Fin 8 → ℕ := ![2, 3, 3, 3, 3, 3, 3, 3]
def degs_Art : Fin 4 → ℕ := ![2, 3, 4, 4]
def degs_H0 : Fin 4 → ℕ := ![5, 5, 5, 5]

noncomputable section SeedGens

def gensZ_C0 (j : Fin 8) : MvPolynomial (Fin 4) ℤ :=
  match j.val with | 0 => seedQ2 | 1 => seedCurveH | 2 => seedMinor 0 1 | 3 => seedMinor 0 2 | 4 => seedMinor 0 3 | 5 => seedMinor 1 2 | 6 => seedMinor 1 3 | 7 => seedMinor 2 3 | _ => 0

def gensZ_Art (j : Fin 4) : MvPolynomial (Fin 4) ℤ :=
  match j.val with | 0 => seedQ2 | 1 => seedCurveH | 2 => (3 : ℤ) • seedQ1 ^ 2 | 3 => seedG2 | _ => 0

def gensZ_H0 (j : Fin 4) : MvPolynomial (Fin 4) ℤ :=
  match j.val with | 0 => MvPolynomial.pderiv 0 seedH | 1 => MvPolynomial.pderiv 1 seedH | 2 => MvPolynomial.pderiv 2 seedH | 3 => MvPolynomial.pderiv 3 seedH | _ => 0

end SeedGens

/-- Prop bundle for the Jacobian rank, tangent vector, and Artinian dual certificate of `seedZ`. -/
structure SeedJacDualBundle.{u} : Prop where
  jac_sub_det_ne_zero_field : ∀ (K : Type u) [Field K] [CharZero K],
    ((psiJac (fun j => (seedZ j : K))).submatrix id pivCols).det ≠ 0
  jac_mulVec_tangentZ : (psiJac seedZ).mulVec seedTangentZ = 0
  test_not_mem_artinian : ∀ (K : Type u) [Field K] [CharZero K],
    MvPolynomial.map (Int.castRingHom K) seedTestZ ∉
      Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom K) (artinianGensZ j)))

end FptNormContactSeed


