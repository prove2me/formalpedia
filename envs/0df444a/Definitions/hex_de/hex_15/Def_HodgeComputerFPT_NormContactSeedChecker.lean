-- Prove2me | Definitions.hex_de.hex_15.Def_HodgeComputerFPT_NormContactSeedChecker
-- name    : HodgeComputerFPT_NormContactSeedChecker
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:56:04.858008+00:00
-- url     : https://prove2.me/theorems/de15d4d0-acf3-5158-bc3d-1f4a03a3c1c6
-- title:
--   # 3. Balanced-Tree Homogeneous 3-Variable Kronecker Checker + Sparse Evaluators -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactSeedChecker` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactSeed.lean

import Definitions.hex_04.hex_08.Def_HodgeComputerFPT_NormContactSeed

set_option autoImplicit false

namespace FptNormContactSeed

open MvPolynomial FptMonomials PolynomialEncoding.PolynomialDigits

/-! ## 3. Balanced-Tree Homogeneous 3-Variable Kronecker Checker + Sparse Evaluators -/

/-- Sparse 4-variable polynomial over `ℕ` as `(e0, e1, e2, e3, coeff)` list (small leaf). -/
abbrev SparsePoly := List (ℕ × ℕ × ℕ × ℕ × ℕ)

/-- Balanced binary tree of sparse polynomials (keeps kernel reduction depth ≤ 22!). -/
inductive SpTree where
  | leaf : SparsePoly → SpTree
  | node : SpTree → SpTree → SpTree

/-- Sparse 4-variable polynomial over `ℤ` as `(e0, e1, e2, e3, coeff)` list. -/
abbrev SparsePolyZ := List (ℕ × ℕ × ℕ × ℕ × ℤ)

def kDeg (base : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  t.1 + base * (t.2.1 + base * t.2.2.1)

def kDegVar (base : ℕ) (i : Fin 4) (k : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => k
  | ⟨1, _⟩ => base * k
  | ⟨2, _⟩ => base * base * k
  | ⟨3, _⟩ => 0

def isDeg (d : ℕ) : SparsePoly → Bool
  | [] => true
  | t :: rest => (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 == d) && isDeg d rest

def isDescAux (base : ℕ) : ℕ → SparsePoly → Bool
  | _, [] => true
  | prev, t :: rest => (kDeg base t <= prev) && isDescAux base (kDeg base t) rest

def isDesc (base : ℕ) : SparsePoly → Bool
  | [] => true
  | t :: rest => isDescAux base (kDeg base t) rest

def evalOne : SparsePoly → ℕ
  | [] => 0
  | t :: rest => t.2.2.2.2 + evalOne rest

/-- 2-stage GMP-friendly power (every `Nat.pow` exponent is ≤ 128 for `e < 16384`, runs in C GMP!). -/
def fastPow (B e : ℕ) : ℕ :=
  if e < 128 then B ^ e
  else B ^ (e % 128) * (B ^ 128) ^ (e / 128)

theorem fastPow_eq (B e : ℕ) : fastPow B e = B ^ e := by
  unfold fastPow
  split_ifs
  · rfl
  · rw [← pow_mul, ← pow_add, Nat.mod_add_div]

def hornerLeafAux (B base : ℕ) : SparsePoly → ℕ → ℕ → ℕ × ℕ
  | [], prev, acc => (acc, prev)
  | t :: rest, prev, acc =>
      let d := kDeg base t
      hornerLeafAux B base rest d (acc * fastPow B (prev - d) + t.2.2.2.2)

def hornerLeaf (B base : ℕ) : SparsePoly → ℕ × ℕ
  | [] => (0, 0)
  | t :: rest => hornerLeafAux B base rest (kDeg base t) t.2.2.2.2

def minDegLeafAux (base : ℕ) : ℕ → SparsePoly → ℕ
  | prev, [] => prev
  | _, t :: rest => minDegLeafAux base (kDeg base t) rest

def minDegLeaf (base : ℕ) : SparsePoly → ℕ
  | [] => 0
  | t :: rest => minDegLeafAux base (kDeg base t) rest

def minDegTree (base : ℕ) : SpTree → ℕ
  | .leaf p => minDegLeaf base p
  | .node _ r => minDegTree base r

def isDegTree (d : ℕ) : SpTree → Bool
  | .leaf p => isDeg d p
  | .node l r => isDegTree d l && isDegTree d r

def isDescTree (base : ℕ) : SpTree → Bool
  | .leaf p => isDesc base p
  | .node l r => isDescTree base l && isDescTree base r && decide (minDegTree base r ≤ minDegTree base l)

def evalOneTree : SpTree → ℕ
  | .leaf p => evalOne p
  | .node l r => evalOneTree l + evalOneTree r

def hornerTreePair (B base : ℕ) : SpTree → ℕ × ℕ
  | .leaf p => hornerLeaf B base p
  | .node l r =>
      match hornerTreePair B base l, hornerTreePair B base r with
      | (vl, dl), (vr, dr) => (vl * fastPow B (dl - dr) + vr, dr)

def hornerTree (B base : ℕ) (t : SpTree) : ℕ :=
  match hornerTreePair B base t with
  | (v, d) => v * fastPow B d

def listKronEval (B base : ℕ) : SparsePoly → ℕ
  | [] => 0
  | t :: rest => t.2.2.2.2 * fastPow B (kDeg base t) + listKronEval B base rest

def listKronTree (B base : ℕ) : SpTree → ℕ
  | .leaf p => listKronEval B base p
  | .node l r => listKronTree B base l + listKronTree B base r

def pderivSp (i : Fin 4) : SparsePoly → SparsePoly
  | [] => []
  | (e0, e1, e2, e3, c) :: rest =>
      match i with
      | ⟨0, _⟩ => if e0 = 0 then pderivSp i rest else (e0 - 1, e1, e2, e3, e0 * c) :: pderivSp i rest
      | ⟨1, _⟩ => if e1 = 0 then pderivSp i rest else (e0, e1 - 1, e2, e3, e1 * c) :: pderivSp i rest
      | ⟨2, _⟩ => if e2 = 0 then pderivSp i rest else (e0, e1, e2 - 1, e3, e2 * c) :: pderivSp i rest
      | ⟨3, _⟩ => if e3 = 0 then pderivSp i rest else (e0, e1, e2, e3 - 1, e3 * c) :: pderivSp i rest

def spCoeff (e : Tuple) : SparsePoly → ℕ
  | [] => 0
  | (e0, e1, e2, e3, c) :: rest =>
      (if e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3 then c else 0) + spCoeff e rest

def spTreeCoeff (e : Tuple) : SpTree → ℕ
  | .leaf p => spCoeff e p
  | .node l r => spTreeCoeff e l + spTreeCoeff e r

def spZCoeff (e : Tuple) : SparsePolyZ → ℤ
  | [] => 0
  | (e0, e1, e2, e3, c) :: rest =>
      (if e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3 then c else 0) + spZCoeff e rest

def scaleSpZ (s : ℤ) : SparsePolyZ → SparsePolyZ
  | [] => []
  | (e0, e1, e2, e3, c) :: rest => (e0, e1, e2, e3, s * c) :: scaleSpZ s rest

def mulTermSpZ (t : ℕ × ℕ × ℕ × ℕ × ℤ) : SparsePolyZ → SparsePolyZ
  | [] => []
  | u :: rest =>
      (t.1 + u.1, t.2.1 + u.2.1, t.2.2.1 + u.2.2.1, t.2.2.2.1 + u.2.2.2.1, t.2.2.2.2 * u.2.2.2.2) ::
        mulTermSpZ t rest

def mulSpZ : SparsePolyZ → SparsePolyZ → SparsePolyZ
  | [], _ => []
  | t :: rest, q => mulTermSpZ t q ++ mulSpZ rest q

noncomputable section KroneckerSoundness

def evalMv (R : Type*) [CommSemiring R] : SparsePoly → MvPolynomial (Fin 4) R
  | [] => 0
  | t :: rest =>
      monomial (toExp ![t.1, t.2.1, t.2.2.1, t.2.2.2.1]) (t.2.2.2.2 : R) + evalMv R rest

def evalMvTree (R : Type*) [CommSemiring R] : SpTree → MvPolynomial (Fin 4) R
  | .leaf p => evalMv R p
  | .node l r => evalMvTree R l + evalMvTree R r

def evalMvZ (R : Type*) [CommRing R] : SparsePolyZ → MvPolynomial (Fin 4) R
  | [] => 0
  | t :: rest =>
      monomial (toExp ![t.1, t.2.1, t.2.2.1, t.2.2.2.1]) (t.2.2.2.2 : R) + evalMvZ R rest

theorem evalMvZ_append (R : Type*) [CommRing R] (p q : SparsePolyZ) :
    evalMvZ R (p ++ q) = evalMvZ R p + evalMvZ R q := by
  induction p with
  | nil => simp [evalMvZ]
  | cons t rest ih => simp [evalMvZ, ih, add_assoc]

theorem evalMvZ_scaleSpZ (R : Type*) [CommRing R] (s : ℤ) (p : SparsePolyZ) :
    evalMvZ R (scaleSpZ s p) = s • evalMvZ R p := by
  induction p with
  | nil => simp [scaleSpZ, evalMvZ]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [scaleSpZ, evalMvZ, ih, smul_add, MvPolynomial.smul_monomial, zsmul_eq_mul, Int.cast_mul]

theorem evalMvZ_mulTermSpZ (R : Type*) [CommRing R] (t : ℕ × ℕ × ℕ × ℕ × ℤ) (q : SparsePolyZ) :
    evalMvZ R (mulTermSpZ t q) =
      monomial (toExp ![t.1, t.2.1, t.2.2.1, t.2.2.2.1]) (t.2.2.2.2 : R) * evalMvZ R q := by
  induction q with
  | nil => simp [mulTermSpZ, evalMvZ]
  | cons u rest ih =>
      rcases t with ⟨a0, a1, a2, a3, ca⟩
      rcases u with ⟨b0, b1, b2, b3, cb⟩
      simp only [mulTermSpZ, evalMvZ, ih, mul_add, MvPolynomial.monomial_mul, Int.cast_mul]
      have hadd : toExp ![a0 + b0, a1 + b1, a2 + b2, a3 + b3] =
          toExp ![a0, a1, a2, a3] + toExp ![b0, b1, b2, b3] := by
        ext i; fin_cases i <;> rfl
      rw [hadd]

theorem evalMvZ_mulSpZ (R : Type*) [CommRing R] (p q : SparsePolyZ) :
    evalMvZ R (mulSpZ p q) = evalMvZ R p * evalMvZ R q := by
  induction p with
  | nil => simp [mulSpZ, evalMvZ]
  | cons t rest ih =>
      simp only [mulSpZ, evalMvZ_append, evalMvZ_mulTermSpZ, ih, evalMvZ, add_mul]

theorem map_evalMv {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (p : SparsePoly) :
    MvPolynomial.map φ (evalMv R p) = evalMv S p := by
  induction p with
  | nil => simp [evalMv]
  | cons t rest ih => simp [evalMv, map_add, map_monomial, map_natCast, ih]

theorem map_evalMvTree {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (t : SpTree) :
    MvPolynomial.map φ (evalMvTree R t) = evalMvTree S t := by
  induction t with
  | leaf p => exact map_evalMv φ p
  | node l r ihl ihr => simp [evalMvTree, map_add, ihl, ihr]

theorem map_evalMvZ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : SparsePolyZ) :
    MvPolynomial.map φ (evalMvZ R p) = evalMvZ S p := by
  induction p with
  | nil => simp [evalMvZ]
  | cons t rest ih => simp [evalMvZ, map_add, map_monomial, map_intCast, ih]

theorem coeff_evalMv (R : Type*) [CommSemiring R] (e : Tuple) (p : SparsePoly) :
    (evalMv R p).coeff (toExp e) = (spCoeff e p : R) := by
  induction p with
  | nil => simp [evalMv, spCoeff]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMv, spCoeff, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial, Nat.cast_add, ih]
      congr 1
      have hiff : toExp ![e0, e1, e2, e3] = toExp e ↔
          (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) = true := by
        rw [toExp_injective.eq_iff]
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩, congrFun h 3⟩
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          funext i; fin_cases i <;> assumption
      by_cases h : toExp ![e0, e1, e2, e3] = toExp e
      · simp [h, hiff.mp h]
      · simp [h, show (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) ≠ true from fun ht => h (hiff.mpr ht)]

theorem coeff_evalMvTree (R : Type*) [CommSemiring R] (e : Tuple) (t : SpTree) :
    (evalMvTree R t).coeff (toExp e) = (spTreeCoeff e t : R) := by
  induction t with
  | leaf p => exact coeff_evalMv R e p
  | node l r ihl ihr => simp [evalMvTree, spTreeCoeff, ihl, ihr]

theorem coeff_evalMvZ (R : Type*) [CommRing R] (e : Tuple) (p : SparsePolyZ) :
    (evalMvZ R p).coeff (toExp e) = (spZCoeff e p : R) := by
  induction p with
  | nil => simp [evalMvZ, spZCoeff]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMvZ, spZCoeff, MvPolynomial.coeff_add,
        MvPolynomial.coeff_monomial, Int.cast_add, ih]
      congr 1
      have hiff : toExp ![e0, e1, e2, e3] = toExp e ↔
          (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) = true := by
        rw [toExp_injective.eq_iff]
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩, congrFun h 3⟩
        · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          funext i; fin_cases i <;> assumption
      by_cases h : toExp ![e0, e1, e2, e3] = toExp e
      · simp [h, hiff.mp h]
      · simp [h, show (e0 == e 0 && e1 == e 1 && e2 == e 2 && e3 == e 3) ≠ true from fun ht => h (hiff.mpr ht)]

theorem coeff_mul_monomial_toExp {R : Type*} [CommRing R] (p : MvPolynomial (Fin 4) R)
    (e m : Tuple) :
    (p * monomial (toExp m) 1).coeff (toExp e) =
      if m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 then
        p.coeff (toExp (fun i => e i - m i))
      else 0 := by
  rw [MvPolynomial.coeff_mul_monomial']
  have hle : toExp m ≤ toExp e ↔ m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3 := by
    rw [Finsupp.le_def]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption
  by_cases h : toExp m ≤ toExp e
  · simp [h, hle.mp h]
    congr 1; ext i; rfl
  · simp [h, show ¬ (m 0 ≤ e 0 ∧ m 1 ≤ e 1 ∧ m 2 ≤ e 2 ∧ m 3 ≤ e 3) from fun hm => h (hle.mpr hm)]

theorem pderiv_evalMv (R : Type*) [CommRing R] (i : Fin 4) (p : SparsePoly) :
    MvPolynomial.pderiv i (evalMv R p) = evalMv R (pderivSp i p) := by
  induction p with
  | nil => simp [evalMv, pderivSp]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMv, map_add, ih, pderivSp]
      have hterm : ∀ (k : Fin 4) (ek : ℕ) (e' : Tuple),
          (toExp ![e0, e1, e2, e3]) k = ek →
          (ek ≠ 0 → toExp e' = toExp ![e0, e1, e2, e3] - Finsupp.single k 1) →
          MvPolynomial.pderiv k (monomial (toExp ![e0, e1, e2, e3]) (c : R)) =
            if ek = 0 then 0 else monomial (toExp e') ((ek * c : ℕ) : R) := by
        intro k ek e' hek hsub
        rw [MvPolynomial.pderiv_monomial, hek]
        split_ifs with hz
        · simp [hz]
        · rw [hsub hz, Nat.cast_mul, mul_comm]
      fin_cases i
      · have h0 := hterm 0 e0 ![e0 - 1, e1, e2, e3] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h0 ⊢
        rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, h0]
        split_ifs <;> simp [evalMv]
      · have h1 := hterm 1 e1 ![e0, e1 - 1, e2, e3] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h1 ⊢
        rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, h1]
        split_ifs <;> simp [evalMv]
      · have h2 := hterm 2 e2 ![e0, e1, e2 - 1, e3] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h2 ⊢
        rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, h2]
        split_ifs <;> simp [evalMv]
      · have h3 := hterm 3 e3 ![e0, e1, e2, e3 - 1] rfl (fun _ => by
          ext j; fin_cases j <;> simp)
        dsimp only at h3 ⊢
        rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, h3]
        split_ifs <;> simp [evalMv]

def pderivSpTree (i : Fin 4) : SpTree → SpTree
  | .leaf p => .leaf (pderivSp i p)
  | .node l r => .node (pderivSpTree i l) (pderivSpTree i r)

theorem pderiv_evalMvTree (R : Type*) [CommRing R] (i : Fin 4) (t : SpTree) :
    MvPolynomial.pderiv i (evalMvTree R t) = evalMvTree R (pderivSpTree i t) := by
  induction t with
  | leaf p => exact pderiv_evalMv R i p
  | node l r ihl ihr => simp [evalMvTree, pderivSpTree, map_add, ihl, ihr]

theorem evalMv_isHomogeneous (R : Type*) [CommSemiring R] (d : ℕ) (p : SparsePoly)
    (hp : isDeg d p = true) : (evalMv R p).IsHomogeneous d := by
  induction p with
  | nil => simpa [evalMv] using MvPolynomial.isHomogeneous_zero (Fin 4) R d
  | cons t rest ih =>
      simp only [isDeg, Bool.and_eq_true, beq_iff_eq] at hp
      apply MvPolynomial.IsHomogeneous.add
      · apply MvPolynomial.isHomogeneous_monomial
        rw [exp_degree_eq]
        exact hp.1
      · exact ih hp.2

theorem evalMvTree_isHomogeneous (R : Type*) [CommSemiring R] (d : ℕ) (t : SpTree)
    (ht : isDegTree d t = true) : (evalMvTree R t).IsHomogeneous d := by
  induction t with
  | leaf p => exact evalMv_isHomogeneous R d p ht
  | node l r ihl ihr =>
      simp only [isDegTree, Bool.and_eq_true] at ht
      exact (ihl ht.1).add (ihr ht.2)

def kronHom (base : ℕ) : MvPolynomial (Fin 4) ℕ →+* Polynomial ℕ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => Polynomial.X
    | ⟨1, _⟩ => Polynomial.X ^ base
    | ⟨2, _⟩ => Polynomial.X ^ (base ^ 2)
    | ⟨3, _⟩ => 1)

theorem kronHom_monomial (base : ℕ) (e : Exp) (c : ℕ) :
    kronHom base (monomial e c) =
      Polynomial.C c * Polynomial.X ^ (e 0 + base * (e 1 + base * e 2)) := by
  unfold kronHom
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
  simp only [one_pow, mul_one]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 2; ring

theorem kronHom_X_pow (base : ℕ) (i : Fin 4) (k : ℕ) :
    kronHom base ((MvPolynomial.X i : MvPolynomial (Fin 4) ℕ) ^ k) =
      Polynomial.X ^ kDegVar base i k := by
  rw [MvPolynomial.X_pow_eq_monomial, kronHom_monomial, map_one, one_mul]
  congr 1
  fin_cases i
  · simp [kDegVar]
  · simp [kDegVar]
  · simp [kDegVar]; ring
  · simp [kDegVar]

theorem kronHom_evalMv_eval_one (base : ℕ) (p : SparsePoly) :
    (kronHom base (evalMv ℕ p)).eval 1 = evalOne p := by
  induction p with
  | nil => simp [evalMv, evalOne]
  | cons t rest ih =>
      simp only [evalMv, evalOne, map_add, Polynomial.eval_add, ih, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one, Nat.cast_id]

theorem kronHom_evalMvTree_eval_one (base : ℕ) (t : SpTree) :
    (kronHom base (evalMvTree ℕ t)).eval 1 = evalOneTree t := by
  induction t with
  | leaf p => exact kronHom_evalMv_eval_one base p
  | node l r ihl ihr => simp [evalMvTree, evalOneTree, map_add, Polynomial.eval_add, ihl, ihr]

theorem hornerLeafAux_eq (B base : ℕ) (p : SparsePoly) (prev acc : ℕ)
    (h : isDescAux base prev p = true) :
    let res := hornerLeafAux B base p prev acc
    res.1 * B ^ res.2 = acc * B ^ prev + (kronHom base (evalMv ℕ p)).eval B := by
  induction p generalizing prev acc with
  | nil => simp [hornerLeafAux, evalMv]
  | cons t rest ih =>
      simp only [isDescAux, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [hornerLeafAux, evalMv, map_add, Polynomial.eval_add, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, fastPow_eq]
      have hrec := ih (kDeg base t) (acc * B ^ (prev - kDeg base t) + t.2.2.2.2) h.2
      dsimp only at hrec ⊢
      rw [hrec]
      have hpow : B ^ (prev - kDeg base t) * B ^ kDeg base t = B ^ prev := by
        rw [← pow_add, Nat.sub_add_cancel h.1]
      change (acc * B ^ (prev - kDeg base t) + t.2.2.2.2) * B ^ kDeg base t + _ =
        acc * B ^ prev + (t.2.2.2.2 * B ^ kDeg base t + _)
      rw [add_mul, mul_assoc, hpow]; ring

theorem hornerLeaf_eq (B base : ℕ) (p : SparsePoly) (h : isDesc base p = true) :
    let res := hornerLeaf B base p
    res.1 * B ^ res.2 = (kronHom base (evalMv ℕ p)).eval B := by
  cases p with
  | nil => simp [hornerLeaf, evalMv]
  | cons t rest =>
      simp only [isDesc] at h
      simp only [hornerLeaf, evalMv, map_add, Polynomial.eval_add, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact hornerLeafAux_eq B base rest (kDeg base t) t.2.2.2.2 h

theorem hornerLeafAux_snd (B base : ℕ) (p : SparsePoly) (prev acc : ℕ) :
    (hornerLeafAux B base p prev acc).2 = minDegLeafAux base prev p := by
  induction p generalizing prev acc with
  | nil => rfl
  | cons t rest ih => exact ih (kDeg base t) _

theorem hornerLeaf_snd (B base : ℕ) (p : SparsePoly) :
    (hornerLeaf B base p).2 = minDegLeaf base p := by
  cases p with
  | nil => rfl
  | cons t rest => exact hornerLeafAux_snd B base rest (kDeg base t) t.2.2.2.2

theorem hornerTreePair_snd (B base : ℕ) (t : SpTree) :
    (hornerTreePair B base t).2 = minDegTree base t := by
  induction t with
  | leaf p => exact hornerLeaf_snd B base p
  | node l r _ ihr =>
      simp only [hornerTreePair, minDegTree]
      exact ihr

theorem hornerTreePair_eq (B base : ℕ) (t : SpTree) (h : isDescTree base t = true) :
    (hornerTreePair B base t).1 * B ^ (hornerTreePair B base t).2 =
      (kronHom base (evalMvTree ℕ t)).eval B := by
  induction t with
  | leaf p => exact hornerLeaf_eq B base p h
  | node l r ihl ihr =>
      simp only [isDescTree, Bool.and_eq_true, decide_eq_true_eq] at h
      have hl := ihl h.1.1
      have hr := ihr h.1.2
      have hle : (hornerTreePair B base r).2 ≤ (hornerTreePair B base l).2 := by
        rw [hornerTreePair_snd, hornerTreePair_snd]; exact h.2
      simp only [hornerTreePair, evalMvTree, map_add, Polynomial.eval_add]
      rw [← hl, ← hr, fastPow_eq, add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

theorem hornerTree_eq (B base : ℕ) (t : SpTree) (h : isDescTree base t = true) :
    hornerTree B base t = (kronHom base (evalMvTree ℕ t)).eval B := by
  unfold hornerTree
  dsimp only
  rw [fastPow_eq]
  exact hornerTreePair_eq B base t h

theorem listKronEval_eq (B base : ℕ) (p : SparsePoly) :
    listKronEval B base p = (kronHom base (evalMv ℕ p)).eval B := by
  induction p with
  | nil => simp [listKronEval, evalMv]
  | cons t rest ih =>
      simp only [listKronEval, evalMv, map_add, Polynomial.eval_add, kronHom_monomial,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ih, kDeg, fastPow_eq]
      rfl

theorem listKronTree_eq (B base : ℕ) (t : SpTree) :
    listKronTree B base t = (kronHom base (evalMvTree ℕ t)).eval B := by
  induction t with
  | leaf p => exact listKronEval_eq B base p
  | node l r ihl ihr => simp [listKronTree, evalMvTree, map_add, Polynomial.eval_add, ihl, ihr]

theorem base_digits_unique {base a0 a1 a2 b0 b1 b2 : ℕ}
    (ha0 : a0 < base) (ha1 : a1 < base) (hb0 : b0 < base) (hb1 : b1 < base)
    (heq : a0 + base * (a1 + base * a2) = b0 + base * (b1 + base * b2)) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have hbpos : 0 < base := Nat.pos_of_ne_zero (by omega)
  have h0 : a0 = b0 := by
    have hm := congrArg (· % base) heq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] using hm
  have hq1 : a1 + base * a2 = b1 + base * b2 := by
    have hd := congrArg (· / base) heq
    simpa [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt ha0, Nat.div_eq_of_lt hb0] using hd
  have h1 : a1 = b1 := by
    have hm := congrArg (· % base) hq1
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] using hm
  have h2 : a2 = b2 := by
    have hd := congrArg (· / base) hq1
    simpa [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt hb1] using hd
  exact ⟨h0, h1, h2⟩

theorem kronHom_coeff_of_homogeneous {base d : ℕ} (hdb : d < base)
    (p : MvPolynomial (Fin 4) ℕ) (hp : p.IsHomogeneous d)
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = d) :
    (kronHom base p).coeff (e 0 + base * (e 1 + base * e 2)) = p.coeff e := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single e]
  · rw [kronHom_monomial, Polynomial.coeff_C_mul_X_pow]; simp
  · intro b hb hne
    rw [kronHom_monomial, Polynomial.coeff_C_mul_X_pow]
    have hneq : e 0 + base * (e 1 + base * e 2) ≠ b 0 + base * (b 1 + base * b 2) := by
      intro hkey
      have hbd := isHomogeneous_coeff_deg hp (MvPolynomial.mem_support_iff.mp hb)
      have ⟨h0, h1, h2⟩ := base_digits_unique (by omega : b 0 < base) (by omega : b 1 < base)
        (by omega : e 0 < base) (by omega : e 1 < base) hkey.symm
      apply hne; ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · change b 3 = e 3; omega
    simp [hneq]
  · intro henot
    rw [kronHom_monomial, Polynomial.coeff_C_mul_X_pow]
    simpa using MvPolynomial.notMem_support_iff.mp henot

theorem eq_of_kronHom_eq {base d : ℕ} (hdb : d < base)
    {p q : MvPolynomial (Fin 4) ℕ} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (hk : kronHom base p = kronHom base q) : p = q := by
  ext e
  by_cases he : e 0 + e 1 + e 2 + e 3 = d
  · rw [← kronHom_coeff_of_homogeneous hdb p hp e he,
        ← kronHom_coeff_of_homogeneous hdb q hq e he, hk]
  · have hp0 : p.coeff e = 0 := by by_contra hne; exact he (isHomogeneous_coeff_deg hp hne)
    have hq0 : q.coeff e = 0 := by by_contra hne; exact he (isHomogeneous_coeff_deg hq hne)
    rw [hp0, hq0]

theorem eq_of_kron_eval {base d B : ℕ} (hdb : d < base) (hB : 0 < B)
    {p q : MvPolynomial (Fin 4) ℕ} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (hp1 : (kronHom base p).eval 1 < B) (hq1 : (kronHom base q).eval 1 < B)
    (he : (kronHom base p).eval B = (kronHom base q).eval B) : p = q :=
  eq_of_kronHom_eq hdb hp hq (eval_injective_bounded B hB _ _ hp1 hq1 he)

theorem eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (B : ℕ) :
    (∑ j ∈ s, f j).eval B = ∑ j ∈ s, (f j).eval B :=
  map_sum (Polynomial.evalRingHom B) f s

/-- Master ideal membership checker mod 7 via balanced-tree Kronecker evaluation over `ℕ`. -/
theorem kron_ideal_cert_mod7 {r : ℕ} (base k B : ℕ) (i : Fin 4)
    (hkb : k < base) (hB : 0 < B)
    (deg : Fin r → ℕ) (hdeg : ∀ j, deg j ≤ k)
    (gens lifts : Fin r → SpTree) (q : SpTree)
    (hg_deg : ∀ j, isDegTree (deg j) (gens j) = true)
    (hl_deg : ∀ j, isDegTree (k - deg j) (lifts j) = true)
    (hq_deg : isDegTree k q = true)
    (hg_desc : ∀ j, isDescTree base (gens j) = true)
    (hl_desc : ∀ j, isDescTree base (lifts j) = true)
    (hq_desc : isDescTree base q = true)
    (h1_lhs : (∑ j : Fin r, evalOneTree (lifts j) * evalOneTree (gens j)) < B)
    (h1_rhs : 1 + 7 * evalOneTree q < B)
    (heval : (∑ j : Fin r, hornerTree B base (lifts j) * hornerTree B base (gens j)) =
      fastPow B (kDegVar base i k) + 7 * hornerTree B base q) :
    (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ k ∈
      Ideal.span (Set.range (fun j => evalMvTree (ZMod 7) (gens j))) := by
  let lhsN : MvPolynomial (Fin 4) ℕ := ∑ j : Fin r, evalMvTree ℕ (lifts j) * evalMvTree ℕ (gens j)
  let rhsN : MvPolynomial (Fin 4) ℕ := (MvPolynomial.X i) ^ k + 7 • evalMvTree ℕ q
  have hlhs_hom : lhsN.IsHomogeneous k := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    have hmul := (evalMvTree_isHomogeneous ℕ (k - deg j) (lifts j) (hl_deg j)).mul
      (evalMvTree_isHomogeneous ℕ (deg j) (gens j) (hg_deg j))
    rwa [Nat.sub_add_cancel (hdeg j)] at hmul
  have hrhs_hom : rhsN.IsHomogeneous k := by
    have hxk : ((MvPolynomial.X i : MvPolynomial (Fin 4) ℕ) ^ k).IsHomogeneous k := by
      rw [MvPolynomial.X_pow_eq_monomial]
      apply MvPolynomial.isHomogeneous_monomial
      rw [exp_degree_eq]; fin_cases i <;> simp
    exact hxk.add (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ k q hq_deg) 7)
  have hlhs1 : (kronHom base lhsN).eval 1 < B := by
    simpa [lhsN, map_sum, map_mul, eval_sum_poly, Polynomial.eval_mul,
      kronHom_evalMvTree_eval_one] using h1_lhs
  have hrhs1 : (kronHom base rhsN).eval 1 < B := by
    have h7 : (kronHom base (7 • evalMvTree ℕ q)).eval 1 = 7 * evalOneTree q := by
      rw [nsmul_eq_mul, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast,
        Nat.cast_id, kronHom_evalMvTree_eval_one]
    change (kronHom base ((MvPolynomial.X i) ^ k + 7 • evalMvTree ℕ q)).eval 1 < B
    rw [map_add, Polynomial.eval_add, kronHom_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, h7]
    exact h1_rhs
  have hev : (kronHom base lhsN).eval B = (kronHom base rhsN).eval B := by
    have hL : (kronHom base lhsN).eval B =
        ∑ j : Fin r, hornerTree B base (lifts j) * hornerTree B base (gens j) := by
      simp only [lhsN, map_sum, map_mul, eval_sum_poly, Polynomial.eval_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hornerTree_eq B base (lifts j) (hl_desc j), hornerTree_eq B base (gens j) (hg_desc j)]
    have hR : (kronHom base rhsN).eval B = fastPow B (kDegVar base i k) + 7 * hornerTree B base q := by
      have h7 : (kronHom base (7 • evalMvTree ℕ q)).eval B = 7 * hornerTree B base q := by
        rw [nsmul_eq_mul, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast,
          Nat.cast_id, hornerTree_eq B base q hq_desc]
      change (kronHom base ((MvPolynomial.X i) ^ k + 7 • evalMvTree ℕ q)).eval B = _
      rw [map_add, Polynomial.eval_add, kronHom_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
        fastPow_eq, h7]
    rw [hL, hR, heval]
  have hN : lhsN = rhsN := eq_of_kron_eval hkb hB hlhs_hom hrhs_hom hlhs1 hrhs1 hev
  have hZ7 := congrArg (MvPolynomial.map (Nat.castRingHom (ZMod 7))) hN
  have h7zero : (7 : ZMod 7) = 0 := by decide
  simp only [lhsN, rhsN, map_sum, map_mul, map_add, map_pow, MvPolynomial.map_X,
    map_nsmul, map_evalMvTree] at hZ7
  have hsmul0 : (7 : ℕ) • evalMvTree (ZMod 7) q = 0 := by
    rw [nsmul_eq_mul, ← map_natCast (MvPolynomial.C : ZMod 7 →+* MvPolynomial (Fin 4) (ZMod 7)) 7,
      show ((7 : ℕ) : ZMod 7) = 0 from h7zero, map_zero, zero_mul]
  rw [hsmul0, add_zero] at hZ7
  rw [← hZ7]
  exact Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

end KroneckerSoundness

/-! ## 4. Determinant Lift Lemma (`det(I + 7A) ≡ 1 (mod 7)`) for Nullstellensatz -/

noncomputable section DeterminantLift

def truncMul (p : MvPolynomial (Fin 4) ℤ) (d D : ℕ) : MvPolynomial (Fin 4) ℤ :=
  if d ≤ D then MvPolynomial.homogeneousComponent (D - d) p else 0

theorem homogeneousComponent_mul_of_isHomogeneous {p q : MvPolynomial (Fin 4) ℤ} {d D : ℕ}
    (hq : q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent D (p * q) = truncMul p d D * q := by
  have htr_hom : (truncMul p d D * q).IsHomogeneous D := by
    unfold truncMul
    split_ifs with hle
    · have hmul := (MvPolynomial.homogeneousComponent_isHomogeneous (D - d) p).mul hq
      rwa [Nat.sub_add_cancel hle] at hmul
    · rw [zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hm
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hqx : q.coeff x.2 = 0
    · simp [hqx]
    · have hdx2 := isHomogeneous_coeff_deg hq hqx
      have hdm : m 0 + m 1 + m 2 + m 3 = D := by rw [← exp_degree_eq]; exact hm
      have hsum : (x.1 0 + x.1 1 + x.1 2 + x.1 3) + (x.2 0 + x.2 1 + x.2 2 + x.2 3) = D := by
        have h0 := congrFun (congrArg DFunLike.coe hx) 0
        have h1 := congrFun (congrArg DFunLike.coe hx) 1
        have h2 := congrFun (congrArg DFunLike.coe hx) 2
        have h3 := congrFun (congrArg DFunLike.coe hx) 3
        simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1 h2 h3
        omega
      have hle : d ≤ D := by omega
      have hdx1 : x.1.degree = D - d := by rw [exp_degree_eq]; omega
      simp only [truncMul, hle, ↓reduceIte, MvPolynomial.coeff_homogeneousComponent, hdx1]
  · symm
    by_contra hne
    exact hm (by rw [exp_degree_eq]; exact isHomogeneous_coeff_deg htr_hom hne)

/-- If `f_1, …, f_r ∈ ℤ[a,b,c,d]` are homogeneous and mod `7` their ideal contains `x_i^k`
for all `i : Fin 4`, then over every characteristic-0 field `K`, EVERY degree-`D` monomial
(`D = 4*(k-1)+1`) is an explicit homogeneous `K`-polynomial combination `∑ j, q j * f j`. -/
theorem degD_homog_mem_ideal_of_mod7_powers {r : ℕ} {f : Fin r → MvPolynomial (Fin 4) ℤ}
    {deg : Fin r → ℕ} (hf : ∀ j, (f j).IsHomogeneous (deg j))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ j, deg j ≤ 4 * (k - 1) + 1)
    (hmem : ∀ i : Fin 4,
      (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ k ∈
        Ideal.span (Set.range (fun j => MvPolynomial.map (Int.castRingHom (ZMod 7)) (f j))))
    {K : Type*} [Field K] [CharZero K]
    (e0 : Exp) (he0 : e0 0 + e0 1 + e0 2 + e0 3 = 4 * (k - 1) + 1) :
    ∃ q : Fin r → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (4 * (k - 1) + 1 - deg j)) ∧
      monomial e0 (1 : K) = ∑ j : Fin r, q j * MvPolynomial.map (Int.castRingHom K) (f j) := by
  let D : ℕ := 4 * (k - 1) + 1
  let MonD := { e : Exp // e 0 + e 1 + e 2 + e 3 = D }
  let _ : DecidableEq MonD := Classical.decEq MonD
  let _ : Fintype MonD := by
    let emb : MonD ↪ (Fin 4 → Fin (D + 1)) :=
      ⟨fun e i => ⟨e.1 i, by have h := e.2; fin_cases i <;> dsimp at * <;> omega⟩,
       fun a b hab => by
        apply Subtype.ext; ext i
        simpa using congrArg Fin.val (congrFun hab i)⟩
    exact Fintype.ofInjective emb emb.injective
  have hmod7 : ∀ e : MonD,
      (monomial e.1 (1 : ZMod 7)) ∈
        Ideal.span (Set.range (fun j => MvPolynomial.map (Int.castRingHom (ZMod 7)) (f j))) := by
    intro e
    have hpig : ∃ i : Fin 4, k ≤ e.1 i := by
      by_contra hall
      push Not at hall
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
      have hsum := e.2; omega
    obtain ⟨i, hi⟩ := hpig
    have hpow : (monomial e.1 (1 : ZMod 7)) =
        monomial (e.1 - Finsupp.single i k) (1 : ZMod 7) * (MvPolynomial.X i) ^ k := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      refine congrArg (fun m => monomial m (1 : ZMod 7)) ?_
      ext j
      change e.1 j = e.1 j - Finsupp.single i k j + Finsupp.single i k j
      by_cases hji : i = j
      · subst hji; simp [Nat.sub_add_cancel hi]
      · simp [hji]
    rw [hpow]
    exact Ideal.mul_mem_left _ _ (hmem i)
  have hlift : ∀ e : MonD, ∃ (c : Fin r → MvPolynomial (Fin 4) ℤ) (rem : MvPolynomial (Fin 4) ℤ),
      monomial e.1 (1 : ℤ) - ∑ j : Fin r, c j * f j = (7 : ℤ) • rem := by
    intro e
    have he := hmod7 e
    rw [Ideal.mem_span_range_iff_exists_fun] at he
    obtain ⟨c7, hc7⟩ := he
    let liftZ : MvPolynomial (Fin 4) (ZMod 7) → MvPolynomial (Fin 4) ℤ :=
      fun p => ∑ m ∈ p.support, monomial m ((p.coeff m).val : ℤ)
    have hliftZ_map : ∀ p, MvPolynomial.map (Int.castRingHom (ZMod 7)) (liftZ p) = p := by
      intro p
      simp only [liftZ, map_sum, map_monomial, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact p.as_sum.symm
    let cZ : Fin r → MvPolynomial (Fin 4) ℤ := fun j => liftZ (c7 j)
    let diff : MvPolynomial (Fin 4) ℤ := monomial e.1 (1 : ℤ) - ∑ j : Fin r, cZ j * f j
    have hdiff0 : MvPolynomial.map (Int.castRingHom (ZMod 7)) diff = 0 := by
      simp only [diff, map_sub, map_monomial, map_one, map_sum, map_mul, cZ, hliftZ_map, hc7, sub_self]
    have hdiv7 : ∀ m : Exp, (7 : ℤ) ∣ diff.coeff m := by
      intro m
      have hm := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 7) => p.coeff m) hdiff0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hm
    refine ⟨cZ, ∑ m ∈ diff.support, monomial m (diff.coeff m / 7), ?_⟩
    ext m
    change diff.coeff m = _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_finset_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hms
    · exact (Int.mul_ediv_cancel' (hdiv7 m)).symm
    · push Not at hms; rw [hms, mul_zero]
  choose cOf remOf hrel using hlift
  let M : Matrix MonD MonD ℤ := fun e e' => (if e = e' then (1 : ℤ) else 0) - 7 * (remOf e).coeff e'.1
  let MK : Matrix MonD MonD K := M.map (Int.castRingHom K)
  have hM_poly : ∀ e : MonD,
      ∑ e' : MonD, MK e e' • monomial e'.1 (1 : K) =
        ∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
          MvPolynomial.map (Int.castRingHom K) (f j) := by
    intro e
    have hD_rel := congrArg (MvPolynomial.homogeneousComponent D) (hrel e)
    have hmonD : MvPolynomial.homogeneousComponent D (monomial e.1 (1 : ℤ)) = monomial e.1 (1 : ℤ) := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
      by_cases hmeq : e.1 = m
      · subst hmeq
        have hdm : e.1.degree = D := by rw [exp_degree_eq]; exact e.2
        simp [hdm]
      · simp [hmeq]
    have hremD : MvPolynomial.homogeneousComponent D (remOf e) =
        ∑ e' : MonD, monomial e'.1 ((remOf e).coeff e'.1) := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, coeff_finset_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases hm : m 0 + m 1 + m 2 + m 3 = D
      · have hwm : m.degree = D := by rw [exp_degree_eq]; exact hm
        simp only [hwm, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hb; simp [show b.1 ≠ m from fun hEq => hb (Subtype.ext hEq)]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hwm : m.degree ≠ D := by rw [exp_degree_eq]; exact hm
        simp only [hwm, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro b _
        simp [show b.1 ≠ m from fun hEq => hm (hEq ▸ b.2)]
    simp only [map_sub, map_sum, map_zsmul, hmonD, homogeneousComponent_mul_of_isHomogeneous (hf _)] at hD_rel
    rw [hremD] at hD_rel
    have hmap := congrArg (MvPolynomial.map (Int.castRingHom K)) hD_rel
    simp only [map_sub, map_sum, map_mul, map_zsmul, map_monomial, map_one] at hmap
    have hsub : monomial e.1 (1 : K) -
        (7 : ℤ) • ∑ e' : MonD, monomial e'.1 ((Int.castRingHom K) ((remOf e).coeff e'.1)) =
        ∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
          MvPolynomial.map (Int.castRingHom K) (f j) := by
      rw [← hmap]; abel
    rw [← hsub, Finset.smul_sum]
    have hLHS : ∑ e' : MonD, MK e e' • monomial e'.1 (1 : K) =
        (∑ e' : MonD, (if e = e' then (1 : K) else 0) • monomial e'.1 (1 : K)) -
        ∑ e' : MonD, (7 : ℤ) • monomial e'.1 ((Int.castRingHom K) ((remOf e).coeff e'.1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e' _ => ?_
      change ((Int.castRingHom K) ((if e = e' then (1 : ℤ) else 0) - 7 * (remOf e).coeff e'.1)) •
          monomial e'.1 (1 : K) = _
      rw [MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, zsmul_eq_mul, Int.cast_ofNat, ← map_sub]
      congr 1
      rw [map_sub, map_mul]
      split_ifs <;> simp
    rw [hLHS]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hbe; simp [Ne.symm hbe]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hdet7 : (M.det : ZMod 7) = 1 := by
    change (Int.castRingHom (ZMod 7)) M.det = 1
    rw [RingHom.map_det]
    have hM7 : (Int.castRingHom (ZMod 7)).mapMatrix M = 1 := by
      ext e e'
      change (Int.castRingHom (ZMod 7)) ((if e = e' then (1 : ℤ) else 0) - 7 * (remOf e).coeff e'.1) =
        (1 : Matrix MonD MonD (ZMod 7)) e e'
      rw [map_sub, map_mul, Matrix.one_apply]
      have h7 : (Int.castRingHom (ZMod 7)) (7 : ℤ) = 0 := by decide
      rw [h7, zero_mul, sub_zero]
      split_ifs <;> simp
    rw [hM7, Matrix.det_one]
  have hdetZ : M.det ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hdet7
    exact (by decide : (0 : ZMod 7) ≠ 1) hdet7
  have hdetK : MK.det ≠ 0 := by
    change ((Int.castRingHom K).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdetZ
  let e0' : MonD := ⟨e0, he0⟩
  refine ⟨fun j => ∑ e : MonD, MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D),
    ?_, ?_⟩
  · intro j
    apply MvPolynomial.IsHomogeneous.sum
    intro e _
    have htr : (truncMul (cOf e j) (deg j) D).IsHomogeneous (D - deg j) := by
      unfold truncMul
      have hle : deg j ≤ D := hdeg j
      simp only [hle, ↓reduceIte]
      exact MvPolynomial.homogeneousComponent_isHomogeneous (D - deg j) (cOf e j)
    have hmap : (MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)).IsHomogeneous (D - deg j) :=
      htr.map (Int.castRingHom K)
    rw [smul_eq_C_mul]
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) (MK⁻¹ e0' e)).mul hmap
  · have hlin : ∑ e : MonD, MK⁻¹ e0' e • (∑ e' : MonD, MK e e' • monomial e'.1 (1 : K)) =
        ∑ e : MonD, MK⁻¹ e0' e •
          (∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
            MvPolynomial.map (Int.castRingHom K) (f j)) :=
      Finset.sum_congr rfl fun e _ => congrArg (MK⁻¹ e0' e • ·) (hM_poly e)
    have hL : ∑ e : MonD, MK⁻¹ e0' e • (∑ e' : MonD, MK e e' • monomial e'.1 (1 : K)) =
        monomial e0 (1 : K) := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hcoll : ∀ e' : MonD,
          ∑ e : MonD, (MK⁻¹ e0' e * MK e e') • monomial e'.1 (1 : K) =
            (MK⁻¹ * MK) e0' e' • monomial e'.1 (1 : K) := fun e' => by
        rw [← Finset.sum_smul]; rfl
      simp_rw [hcoll, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetK), Matrix.one_apply]
      rw [Finset.sum_eq_single e0']
      · simp [e0']
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hR : ∑ e : MonD, MK⁻¹ e0' e •
          (∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
            MvPolynomial.map (Int.castRingHom K) (f j)) =
        ∑ j : Fin r,
          (∑ e : MonD, MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)) *
            MvPolynomial.map (Int.castRingHom K) (f j) := by
      calc
        ∑ e : MonD, MK⁻¹ e0' e •
            (∑ j : Fin r, MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D) *
              MvPolynomial.map (Int.castRingHom K) (f j))
          = ∑ e : MonD, ∑ j : Fin r,
              (MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)) *
                MvPolynomial.map (Int.castRingHom K) (f j) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ => (smul_mul_assoc _ _ _).symm
        _ = ∑ j : Fin r, ∑ e : MonD,
              (MK⁻¹ e0' e • MvPolynomial.map (Int.castRingHom K) (truncMul (cOf e j) (deg j) D)) *
                MvPolynomial.map (Int.castRingHom K) (f j) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    rw [← hL, hlin, hR]

/-- If `f_1, …, f_r ∈ ℤ[a,b,c,d]` are homogeneous and mod `7` their ideal contains `x_i^k`
for all `i : Fin 4`, then over every characteristic-0 field `K`, `(f_1, …, f_r)` has no
nontrivial common zero in `K^4`. -/
theorem no_proj_zero_of_mod7_powers {r : ℕ} {f : Fin r → MvPolynomial (Fin 4) ℤ}
    {deg : Fin r → ℕ} (hf : ∀ j, (f j).IsHomogeneous (deg j))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ j, deg j ≤ 4 * (k - 1) + 1)
    (hmem : ∀ i : Fin 4,
      (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 7)) ^ k ∈
        Ideal.span (Set.range (fun j => MvPolynomial.map (Int.castRingHom (ZMod 7)) (f j)))) :
    ∀ {K : Type*} [Field K] [CharZero K] (x : Fin 4 → K),
      (∀ j : Fin r, MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom K) (f j)) = 0) →
      x = 0 := by
  intro K _ _ x hzero
  let D : ℕ := 4 * (k - 1) + 1
  ext i
  have hi_deg : (Finsupp.single i D) 0 + (Finsupp.single i D) 1 +
      (Finsupp.single i D) 2 + (Finsupp.single i D) 3 = D := by
    fin_cases i <;> simp
  obtain ⟨q, _, hq⟩ := degD_homog_mem_ideal_of_mod7_powers hf hk hdeg hmem (K := K) (Finsupp.single i D) hi_deg
  have hev := congrArg (MvPolynomial.eval x) hq
  simp only [← MvPolynomial.X_pow_eq_monomial, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_sum, MvPolynomial.eval_mul, hzero, mul_zero, Finset.sum_const_zero] at hev
  exact eq_zero_of_pow_eq_zero hev

end DeterminantLift

def spZ_Q1 : SparsePolyZ := [(0,0,0,2,(1 : ℤ)), (0,0,1,1,(-1 : ℤ)), (0,0,2,0,(2 : ℤ)), (0,2,0,0,(2 : ℤ)), (2,0,0,0,(1 : ℤ))]
def spZ_Q2_tail : SparsePolyZ := [(0,0,1,1,(1 : ℤ)), (2,0,0,0,(-1 : ℤ))]
def spZ_Q2 : SparsePolyZ := (1, 1, 0, 0, (1 : ℤ)) :: spZ_Q2_tail
def spZ_g2 : SparsePolyZ := [(0,0,1,3,(1 : ℤ)), (0,0,2,2,(-1 : ℤ)), (0,0,3,1,(-1 : ℤ)), (0,0,4,0,(1 : ℤ)), (0,2,1,1,(1 : ℤ)), (0,2,2,0,(-1 : ℤ)),
    (0,4,0,0,(1 : ℤ)), (1,1,0,2,(-1 : ℤ)), (1,1,2,0,(1 : ℤ)), (1,3,0,0,(-1 : ℤ)), (2,0,1,1,(1 : ℤ)), (2,2,0,0,(-1 : ℤ))]
def spZ_A  : SparsePolyZ := [(0,1,0,2,(1 : ℤ)), (0,1,1,1,(1 : ℤ)), (0,3,0,0,(-1 : ℤ)), (1,0,1,1,(-1 : ℤ)), (1,0,2,0,(1 : ℤ)), (3,0,0,0,(1 : ℤ))]
def spZ_B  : SparsePolyZ := [(0,0,1,2,(1 : ℤ)), (0,2,0,1,(1 : ℤ)), (0,2,1,0,(1 : ℤ)), (2,0,0,1,(1 : ℤ)), (2,0,1,0,(1 : ℤ))]
def spZ_h  : SparsePolyZ := spZ_A ++ spZ_B
def spZ_3Q1sq : SparsePolyZ := scaleSpZ 3 (mulSpZ spZ_Q1 spZ_Q1)
def spZ_2A    : SparsePolyZ := scaleSpZ 2 spZ_A
def spZ_m2B   : SparsePolyZ := scaleSpZ (-2) spZ_B

def spZToMod7 : SparsePolyZ → SparsePoly
  | [] => []
  | (e0, e1, e2, e3, c) :: rest => (e0, e1, e2, e3, (c % 7).toNat) :: spZToMod7 rest

def sp_Q1 : SpTree := SpTree.leaf [(0,0,2,0,2), (0,0,1,1,6), (0,2,0,0,2), (2,0,0,0,1), (0,0,0,2,1)]
def sp_Q2 : SpTree := SpTree.leaf [(0,0,1,1,1), (1,1,0,0,1), (2,0,0,0,6)]
def sp_g2 : SpTree := SpTree.leaf [(0,0,4,0,1), (0,0,3,1,6), (0,2,2,0,6), (1,1,2,0,1), (0,0,2,2,6), (0,2,1,1,1), (2,0,1,1,1), (0,0,1,3,1), (0,4,0,0,1), (1,3,0,0,6), (2,2,0,0,6), (1,1,0,2,6)]
def sp_A  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,1,1,1,1), (1,0,1,1,6), (0,3,0,0,6), (0,1,0,2,1), (3,0,0,0,1)]
def sp_B  : SpTree := SpTree.leaf [(0,2,1,0,1), (2,0,1,0,1), (0,0,1,2,1), (0,2,0,1,1), (2,0,0,1,1)]
def sp_h  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,2,1,0,1), (0,1,1,1,1), (2,0,1,0,1), (1,0,1,1,6), (0,0,1,2,1), (0,3,0,0,6), (0,2,0,1,1), (0,1,0,2,1), (3,0,0,0,1), (2,0,0,1,1)]
def sp_H  : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,1), (0,0,5,1,3), (0,2,4,0,3), (1,1,4,0,1), (2,0,4,0,5), (0,0,4,2,3), (0,2,3,1,3), (1,1,3,1,2), (2,0,3,1,1), (0,4,2,0,2), (1,3,2,0,4), (2,2,2,0,3), (0,2,2,2,2), (3,1,2,0,6), (1,1,2,2,6), (2,0,2,2,2)]) (SpTree.node (SpTree.leaf [(0,0,2,4,2), (0,4,1,1,6), (1,3,1,1,2), (2,2,1,1,3), (0,2,1,3,2), (3,1,1,1,3), (1,1,1,3,5), (4,0,1,1,6), (2,0,1,3,5), (0,0,1,5,4), (0,6,0,0,2), (1,5,0,0,1), (2,4,0,0,3), (0,4,0,2,2), (3,3,0,0,5), (2,2,0,2,2)]) (SpTree.leaf [(3,1,0,2,3), (6,0,0,0,2), (4,0,0,2,2), (2,0,0,4,3), (0,0,0,6,1)]))
def sp_3Q1sq : SpTree := SpTree.leaf [(0,0,4,0,5), (0,0,3,1,2), (0,2,2,0,3), (2,0,2,0,5), (0,0,2,2,1), (0,2,1,1,2), (2,0,1,1,1), (0,0,1,3,1), (0,4,0,0,5), (2,2,0,0,5), (0,2,0,2,5), (4,0,0,0,3), (2,0,0,2,6), (0,0,0,4,3)]
def sp_2A    : SpTree := SpTree.leaf [(1,0,2,0,2), (0,1,1,1,2), (1,0,1,1,5), (0,3,0,0,5), (0,1,0,2,2), (3,0,0,0,2)]
def sp_m2B   : SpTree := SpTree.leaf [(0,2,1,0,5), (2,0,1,0,5), (0,0,1,2,5), (0,2,0,1,5), (2,0,0,1,5)]
def q_3Q1sq  : SpTree := SpTree.leaf [(0,0,4,0,1), (0,0,3,1,10), (0,2,2,0,3), (2,0,2,0,1), (0,0,2,2,17), (0,2,1,1,10), (2,0,1,1,5), (0,0,1,3,5), (0,4,0,0,1), (2,2,0,0,1), (0,2,0,2,1)]
def q_H      : SpTree := SpTree.node (SpTree.leaf [(0,0,6,0,1), (0,0,5,1,10), (0,2,4,0,3), (2,0,4,0,2), (0,0,4,2,33), (0,2,3,1,21), (1,1,3,1,1), (2,0,3,1,17), (0,0,3,3,42), (0,4,2,0,4), (1,3,2,0,2), (2,2,2,0,10), (0,2,2,2,36), (1,1,2,2,2), (4,0,2,0,2), (2,0,2,2,29)]) (SpTree.node (SpTree.leaf [(0,0,2,4,17), (0,4,1,1,13), (1,3,1,1,11), (2,2,1,1,15), (0,2,1,3,12), (1,1,1,3,2), (4,0,1,1,6), (2,0,1,3,7), (0,0,1,5,2), (0,6,0,0,6), (2,4,0,0,3), (0,4,0,2,4), (3,3,0,0,7), (4,2,0,0,6), (2,2,0,2,4), (0,2,0,4,1)]) (SpTree.leaf [(3,1,0,2,5), (4,0,0,2,1)]))
def q_h      : SpTree := SpTree.leaf []
def q_2A     : SpTree := SpTree.leaf [(1,0,1,1,1), (0,3,0,0,1)]
def q_m2B    : SpTree := SpTree.leaf []

def sp_minor_0 : SpTree := SpTree.leaf [(1,0,2,0,6), (0,2,1,0,2), (1,1,1,0,3), (0,1,1,1,1), (2,0,1,0,5), (1,0,1,1,6), (0,3,0,0,4), (1,2,0,0,6), (0,2,0,1,2), (1,1,0,1,3), (0,1,0,2,1), (3,0,0,0,4), (2,0,0,1,5), (1,0,0,2,5)]
def q_minor_0  : SpTree := SpTree.leaf [(1,1,1,0,3), (2,0,1,0,1), (1,0,1,1,6), (0,3,0,0,2), (1,2,0,0,30), (1,1,0,1,3), (3,0,0,0,2), (2,0,0,1,1), (1,0,0,2,1)]
def sp_minor_1 : SpTree := SpTree.leaf [(0,0,2,1,6), (1,1,1,0,2), (2,0,1,0,3), (1,0,1,1,5), (0,0,1,2,1), (0,3,0,0,1), (1,2,0,0,5), (0,2,0,1,1), (2,1,0,0,1), (1,1,0,1,4), (0,1,0,2,1), (3,0,0,0,5), (2,0,0,1,6), (1,0,0,2,3)]
def q_minor_1  : SpTree := SpTree.leaf [(2,0,1,0,3), (1,0,1,1,1), (0,0,1,2,5), (1,2,0,0,1), (1,1,0,1,2), (3,0,0,0,1), (2,0,0,1,12), (1,0,0,2,3)]
def sp_minor_2 : SpTree := SpTree.leaf [(0,0,3,0,6), (1,0,2,0,5), (0,0,2,1,1), (0,2,1,0,1), (1,1,1,0,4), (0,1,1,1,2), (2,0,1,0,6), (1,0,1,1,1), (0,3,0,0,1), (1,2,0,0,5), (0,2,0,1,2), (2,1,0,0,1), (1,1,0,1,3), (3,0,0,0,5)]
def q_minor_2  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,0,2,1,5), (1,1,1,0,2), (2,0,1,0,12), (1,0,1,1,5), (1,2,0,0,1), (1,1,0,1,3), (3,0,0,0,1)]
def sp_minor_3 : SpTree := SpTree.leaf [(0,1,1,1,5), (2,0,1,0,2), (0,0,1,2,6), (1,2,0,0,1), (0,2,0,1,3), (1,1,0,1,1), (0,1,0,2,5), (3,0,0,0,1), (2,0,0,1,6), (1,0,0,2,1), (0,0,0,3,6)]
def q_minor_3  : SpTree := SpTree.leaf [(0,1,1,1,1), (0,2,0,1,15), (0,1,0,2,1)]
def sp_minor_4 : SpTree := SpTree.leaf [(0,1,2,0,5), (0,0,2,1,6), (0,2,1,0,3), (1,1,1,0,1), (0,1,1,1,5), (2,0,1,0,6), (1,0,1,1,2), (0,0,1,2,6), (1,2,0,0,1), (1,1,0,1,2), (3,0,0,0,1)]
def q_minor_4  : SpTree := SpTree.leaf [(0,1,2,0,1), (0,2,1,0,15), (0,1,1,1,1)]
def sp_minor_5 : SpTree := SpTree.leaf [(1,0,2,0,5), (0,2,1,0,6), (2,0,1,0,6), (0,0,1,2,1), (0,2,0,1,1), (0,1,0,2,2), (2,0,0,1,1)]
def q_minor_5  : SpTree := SpTree.leaf [(1,0,2,0,1), (0,1,1,1,1), (1,0,1,1,6), (0,0,1,2,1)]
def sp_dH_0 : SpTree := SpTree.node (SpTree.leaf [(0,1,4,0,1), (1,0,4,0,3), (0,1,3,1,2), (1,0,3,1,2), (0,3,2,0,4), (1,2,2,0,6), (2,1,2,0,4), (0,1,2,2,6), (1,0,2,2,4), (0,3,1,1,2), (1,2,1,1,6), (2,1,1,1,2), (0,1,1,3,5), (3,0,1,1,3), (1,0,1,3,3), (0,5,0,0,1)]) (SpTree.leaf [(1,4,0,0,6), (2,3,0,0,1), (1,2,0,2,4), (2,1,0,2,2), (5,0,0,0,5), (3,0,0,2,1), (1,0,0,4,6)])
def q_dH_0  : SpTree := SpTree.leaf [(1,0,4,0,1), (2,1,2,0,2), (2,1,1,1,1), (3,0,1,1,3), (1,0,1,3,1), (2,3,0,0,2), (2,1,0,2,1), (5,0,0,0,1), (3,0,0,2,1)]
def sp_dH_1 : SpTree := SpTree.node (SpTree.leaf [(0,1,4,0,6), (1,0,4,0,1), (0,1,3,1,6), (1,0,3,1,2), (0,3,2,0,1), (1,2,2,0,5), (2,1,2,0,6), (0,1,2,2,4), (3,0,2,0,6), (1,0,2,2,6), (0,3,1,1,3), (1,2,1,1,6), (2,1,1,1,6), (0,1,1,3,4), (3,0,1,1,3), (1,0,1,3,5)]) (SpTree.leaf [(0,5,0,0,5), (1,4,0,0,5), (2,3,0,0,5), (0,3,0,2,1), (3,2,0,0,1), (2,1,0,2,4), (3,0,0,2,3)])
def q_dH_1  : SpTree := SpTree.leaf [(0,3,2,0,1), (1,2,2,0,1), (0,3,1,1,3), (0,5,0,0,1), (2,3,0,0,1), (0,3,0,2,1), (3,2,0,0,2)]
def sp_dH_2 : SpTree := SpTree.node (SpTree.leaf [(0,0,5,0,6), (0,0,4,1,1), (0,2,3,0,5), (1,1,3,0,4), (2,0,3,0,6), (0,0,3,2,5), (0,2,2,1,2), (1,1,2,1,6), (2,0,2,1,3), (0,4,1,0,4), (1,3,1,0,1), (2,2,1,0,6), (0,2,1,2,4), (3,1,1,0,5), (1,1,1,2,5), (2,0,1,2,4)]) (SpTree.leaf [(0,0,1,4,4), (0,4,0,1,6), (1,3,0,1,2), (2,2,0,1,3), (0,2,0,3,2), (3,1,0,1,3), (1,1,0,3,5), (4,0,0,1,6), (2,0,0,3,5), (0,0,0,5,4)])
def q_dH_2  : SpTree := SpTree.leaf [(0,0,4,1,2), (0,2,3,0,1), (2,0,3,0,2), (0,0,3,2,1), (0,2,2,1,1), (1,3,1,0,1), (3,1,1,0,1), (1,1,1,2,1)]
def sp_dH_3 : SpTree := SpTree.node (SpTree.leaf [(0,0,5,0,3), (0,0,4,1,6), (0,2,3,0,3), (1,1,3,0,2), (2,0,3,0,1), (0,2,2,1,4), (1,1,2,1,5), (2,0,2,1,4), (0,0,2,3,1), (0,4,1,0,6), (1,3,1,0,2), (2,2,1,0,3), (0,2,1,2,6), (3,1,1,0,3), (1,1,1,2,1), (4,0,1,0,6)]) (SpTree.leaf [(2,0,1,2,1), (0,0,1,4,6), (0,4,0,1,4), (2,2,0,1,4), (3,1,0,1,6), (4,0,0,1,4), (2,0,0,3,5), (0,0,0,5,6)])
def q_dH_3  : SpTree := SpTree.leaf [(1,1,2,1,1), (0,0,2,3,1), (1,1,1,2,2), (2,0,1,2,2), (0,0,1,4,2), (2,0,0,3,1)]

noncomputable section SeedIdentities

theorem evalMvZ_filter_ne_zero (l : SparsePolyZ) :
    evalMvZ ℤ (l.filter (fun t => t.2.2.2.2 != 0)) = evalMvZ ℤ l := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [List.filter_cons, evalMvZ]
      by_cases hc : c = 0
      · subst hc; simp [ih]
      · have hne : (c != 0) = true := bne_iff_ne.mpr hc
        simp only [hne, ↓reduceIte, evalMvZ, ih]

theorem sum_monomial_eq_evalMvZ {n : ℕ} (mons : Fin n → Tuple) (coeff : Fin n → ℤ)
    (p : SparsePolyZ)
    (h : (List.ofFn (fun i : Fin n => (mons i 0, mons i 1, mons i 2, mons i 3, coeff i))).filter
      (fun t => t.2.2.2.2 != 0) = p) :
    (∑ i : Fin n, monomial (toExp (mons i)) (coeff i)) = evalMvZ ℤ p := by
  rw [← h, evalMvZ_filter_ne_zero]
  have hsum : (∑ i : Fin n, monomial (toExp (mons i)) (coeff i)) =
      (List.ofFn (fun i : Fin n => monomial (toExp (mons i)) (coeff i))).sum := by
    rw [Fin.sum_univ_def, List.ofFn_eq_map]
  rw [hsum]
  suffices ∀ (l : List (Fin n)),
      (l.map (fun i => monomial (toExp (mons i)) (coeff i))).sum =
      evalMvZ ℤ (l.map (fun i => (mons i 0, mons i 1, mons i 2, mons i 3, coeff i))) by
    simpa [List.ofFn_eq_map] using this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, evalMvZ, ih, Int.cast_id]
      have ht : ![mons i 0, mons i 1, mons i 2, mons i 3] = mons i := by
        funext k; fin_cases k <;> rfl
      rw [ht]

theorem eq_evalMvZ_Q1 : seedQ1 = evalMvZ ℤ spZ_Q1 :=
  sum_monomial_eq_evalMvZ Q1Mons (fun i => seedZ ⟨i.val, by omega⟩) spZ_Q1 (by decide)

theorem eq_evalMvZ_Q2 : seedQ2 = evalMvZ ℤ spZ_Q2 := by
  change monomial (toExp ![1, 1, 0, 0]) (1 : ℤ) +
    (∑ i : Fin 5, monomial (toExp (Q2Mons i)) (seedZ ⟨5 + i.val, by omega⟩)) =
    evalMvZ ℤ ((1, 1, 0, 0, (1 : ℤ)) :: spZ_Q2_tail)
  rw [sum_monomial_eq_evalMvZ Q2Mons (fun i => seedZ ⟨5 + i.val, by omega⟩) spZ_Q2_tail (by decide)]
  rfl

theorem eq_evalMvZ_g2 : seedG2 = evalMvZ ℤ spZ_g2 :=
  sum_monomial_eq_evalMvZ g2Mons (fun i => seedZ ⟨10 + i.val, by omega⟩) spZ_g2 (by decide)

theorem eq_evalMvZ_A : seedA = evalMvZ ℤ spZ_A :=
  sum_monomial_eq_evalMvZ AMons (fun i => seedZ ⟨29 + i.val, by omega⟩) spZ_A (by decide)

theorem eq_evalMvZ_B : seedB = evalMvZ ℤ spZ_B :=
  sum_monomial_eq_evalMvZ BMons (fun i => seedZ ⟨37 + i.val, by omega⟩) spZ_B (by decide)

theorem eq_evalMvZ_h : seedCurveH = evalMvZ ℤ spZ_h := by
  change seedA + seedB = evalMvZ ℤ spZ_h
  rw [eq_evalMvZ_A, eq_evalMvZ_B, spZ_h, evalMvZ_append]

theorem eq_evalMvZ_2A : (2 : ℤ) • seedA = evalMvZ ℤ spZ_2A := by
  rw [eq_evalMvZ_A, spZ_2A, evalMvZ_scaleSpZ]

theorem eq_evalMvZ_m2B : (-2 : ℤ) • seedB = evalMvZ ℤ spZ_m2B := by
  rw [eq_evalMvZ_B, spZ_m2B, evalMvZ_scaleSpZ]

theorem eq_evalMvZ_3Q1sq : (3 : ℤ) • seedQ1 ^ 2 = evalMvZ ℤ spZ_3Q1sq := by
  rw [eq_evalMvZ_Q1, sq, spZ_3Q1sq, evalMvZ_scaleSpZ, evalMvZ_mulSpZ]

theorem seedH_eval_e0 : MvPolynomial.eval ![1, 0, 0, 0] seedH = 2 := by
  change MvPolynomial.eval ![1, 0, 0, 0] (seedQ1 ^ 3 + seedQ2 * seedG2 + seedA ^ 2 - seedB ^ 2) = 2
  rw [eq_evalMvZ_Q1, eq_evalMvZ_Q2, eq_evalMvZ_g2, eq_evalMvZ_A, eq_evalMvZ_B]
  simp [spZ_Q1, spZ_Q2, spZ_Q2_tail, spZ_g2, spZ_A, spZ_B, evalMvZ, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype, Fin.prod_univ_four]

theorem seedQ2_eval_e0 : MvPolynomial.eval ![1, 0, 0, 0] seedQ2 = -1 := by
  rw [eq_evalMvZ_Q2]
  simp [spZ_Q2, spZ_Q2_tail, evalMvZ, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_four]

theorem int_cast_zmod7_eq_emod (c : ℤ) : (c : ZMod 7) = (((c % 7).toNat : ℕ) : ZMod 7) := by
  have hnn : 0 ≤ c % 7 := Int.emod_nonneg c (by norm_num)
  have h1 : (((c % 7).toNat : ℕ) : ℤ) = c % 7 := Int.toNat_of_nonneg hnn
  have h2 : c = 7 * (c / 7) + c % 7 := (Int.mul_ediv_add_emod c 7).symm
  have h7 : ((7 : ℤ) : ZMod 7) = 0 := by decide
  calc
    (c : ZMod 7) = ((7 * (c / 7) + c % 7 : ℤ) : ZMod 7) := by rw [← h2]
    _ = ((7 : ℤ) : ZMod 7) * ((c / 7 : ℤ) : ZMod 7) + ((c % 7 : ℤ) : ZMod 7) := by push_cast; rfl
    _ = ((c % 7 : ℤ) : ZMod 7) := by rw [h7, zero_mul, zero_add]
    _ = (((c % 7).toNat : ℕ) : ZMod 7) := by conv_lhs => rw [← h1]; rw [Int.cast_natCast]

theorem map7_evalMvZ_eq (p : SparsePolyZ) :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (evalMvZ ℤ p) = evalMvTree (ZMod 7) (SpTree.leaf (spZToMod7 p)) := by
  change MvPolynomial.map (Int.castRingHom (ZMod 7)) (evalMvZ ℤ p) = evalMv (ZMod 7) (spZToMod7 p)
  induction p with
  | nil => simp [evalMvZ, spZToMod7, evalMv]
  | cons t rest ih =>
      rcases t with ⟨e0, e1, e2, e3, c⟩
      simp only [evalMvZ, spZToMod7, evalMv, map_add, map_monomial, Int.cast_id, eq_intCast, ih,
        int_cast_zmod7_eq_emod]

theorem evalMvTree_eq_of_listKron {d B : ℕ} (hd : d < 7) (hB : 0 < B)
    (p q : SpTree) (hp : isDegTree d p = true) (hq : isDegTree d q = true)
    (hp1 : evalOneTree p < B) (hq1 : evalOneTree q < B)
    (heq : listKronTree B 7 p = listKronTree B 7 q) :
    evalMvTree (ZMod 7) p = evalMvTree (ZMod 7) q := by
  have hN : evalMvTree ℕ p = evalMvTree ℕ q :=
    eq_of_kron_eval hd hB (evalMvTree_isHomogeneous ℕ d p hp) (evalMvTree_isHomogeneous ℕ d q hq)
      (by rwa [kronHom_evalMvTree_eval_one]) (by rwa [kronHom_evalMvTree_eval_one])
      (by rwa [← listKronTree_eq, ← listKronTree_eq])
  simpa only [map_evalMvTree] using congrArg (MvPolynomial.map (Nat.castRingHom (ZMod 7))) hN

theorem map7_Q1 : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedQ1 = evalMvTree (ZMod 7) sp_Q1 := by
  rw [eq_evalMvZ_Q1, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 2) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_Q1)) sp_Q1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem map7_Q2 : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedQ2 = evalMvTree (ZMod 7) sp_Q2 := by
  rw [eq_evalMvZ_Q2, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 2) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_Q2)) sp_Q2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem map7_g2 : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedG2 = evalMvTree (ZMod 7) sp_g2 := by
  rw [eq_evalMvZ_g2, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 4) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_g2)) sp_g2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem map7_A : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedA = evalMvTree (ZMod 7) sp_A := by
  rw [eq_evalMvZ_A, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 3) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_A)) sp_A (by decide) (by decide) (by decide) (by decide) (by decide)

theorem map7_B : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedB = evalMvTree (ZMod 7) sp_B := by
  rw [eq_evalMvZ_B, map7_evalMvZ_eq]
  exact evalMvTree_eq_of_listKron (d := 3) (B := 1000) (by omega) (by omega)
    (SpTree.leaf (spZToMod7 spZ_B)) sp_B (by decide) (by decide) (by decide) (by decide) (by decide)

theorem eval_kronHom_nsmul (base B n : ℕ) (p : MvPolynomial (Fin 4) ℕ) :
    (kronHom base (n • p)).eval B = n * (kronHom base p).eval B := by
  rw [nsmul_eq_mul, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast, Nat.cast_id]

theorem map7_kron_mod7 {d B : ℕ} (hdb : d < 7) (hB : 0 < B)
    {lhsN : MvPolynomial (Fin 4) ℕ} (hlhs_hom : lhsN.IsHomogeneous d)
    (rhsSp qSp : SpTree) (hrhs_deg : isDegTree d rhsSp = true) (hq_deg : isDegTree d qSp = true)
    (hrhs_desc : isDescTree 7 rhsSp = true) (hq_desc : isDescTree 7 qSp = true)
    (hlhs1 : (kronHom 7 lhsN).eval 1 < B)
    (hrhs1 : evalOneTree rhsSp + 7 * evalOneTree qSp < B)
    (heval : (kronHom 7 lhsN).eval B = hornerTree B 7 rhsSp + 7 * hornerTree B 7 qSp) :
    MvPolynomial.map (Nat.castRingHom (ZMod 7)) lhsN = evalMvTree (ZMod 7) rhsSp := by
  have hrhs_hom : (evalMvTree ℕ rhsSp + 7 • evalMvTree ℕ qSp).IsHomogeneous d :=
    (evalMvTree_isHomogeneous ℕ d rhsSp hrhs_deg).add (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ d qSp hq_deg) 7)
  have h1R : (kronHom 7 (evalMvTree ℕ rhsSp + 7 • evalMvTree ℕ qSp)).eval 1 < B := by
    rw [map_add, Polynomial.eval_add, eval_kronHom_nsmul,
      kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]
    exact hrhs1
  have hBR : (kronHom 7 lhsN).eval B = (kronHom 7 (evalMvTree ℕ rhsSp + 7 • evalMvTree ℕ qSp)).eval B := by
    rw [heval, map_add, Polynomial.eval_add, eval_kronHom_nsmul,
      hornerTree_eq B 7 rhsSp hrhs_desc, hornerTree_eq B 7 qSp hq_desc]
  have hN := eq_of_kron_eval hdb hB hlhs_hom hrhs_hom hlhs1 h1R hBR
  have h7 := congrArg (MvPolynomial.map (Nat.castRingHom (ZMod 7))) hN
  have h7z : (7 : ZMod 7) = 0 := by decide
  simp only [map_add, map_nsmul, map_evalMvTree] at h7
  have h0 : (7 : ℕ) • evalMvTree (ZMod 7) qSp = 0 := by
    rw [nsmul_eq_mul, ← map_natCast (MvPolynomial.C : ZMod 7 →+* MvPolynomial (Fin 4) (ZMod 7)) 7,
      show ((7 : ℕ) : ZMod 7) = 0 from h7z, map_zero, zero_mul]
  rwa [h0, add_zero] at h7

theorem map7_h : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedCurveH = evalMvTree (ZMod 7) sp_h := by
  change MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedA + seedB) = evalMvTree (ZMod 7) sp_h
  rw [map_add, map7_A, map7_B]
  have h := map7_kron_mod7 (d := 3) (B := 10000) (by omega) (by omega)
    ((evalMvTree_isHomogeneous ℕ 3 sp_A (by decide)).add (evalMvTree_isHomogeneous ℕ 3 sp_B (by decide)))
    sp_h q_h (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, ← hornerTree_eq 10000 7 sp_A (by decide),
          ← hornerTree_eq 10000 7 sp_B (by decide)]; decide)
  simpa [map_add, map_evalMvTree] using h

theorem map7_3Q1sq :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) ((3 : ℤ) • seedQ1 ^ 2) = evalMvTree (ZMod 7) sp_3Q1sq := by
  rw [map_zsmul, map_pow, map7_Q1]
  have h := map7_kron_mod7 (d := 4) (B := 10000) (by omega) (by omega)
    (isHomogeneous_nsmul (by simpa using (evalMvTree_isHomogeneous ℕ 2 sp_Q1 (by decide)).pow 2) 3)
    sp_3Q1sq q_3Q1sq (by decide) (by decide) (by decide) (by decide)
    (by rw [eval_kronHom_nsmul, map_pow, Polynomial.eval_pow, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [eval_kronHom_nsmul, map_pow, Polynomial.eval_pow,
          ← hornerTree_eq 10000 7 sp_Q1 (by decide)]; decide)
  simpa [map_nsmul, map_pow, map_evalMvTree, zsmul_eq_mul, nsmul_eq_mul] using h

theorem map7_2A :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) ((2 : ℤ) • seedA) = evalMvTree (ZMod 7) sp_2A := by
  rw [map_zsmul, map7_A]
  have h := map7_kron_mod7 (d := 3) (B := 10000) (by omega) (by omega)
    (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ 3 sp_A (by decide)) 2)
    sp_2A q_2A (by decide) (by decide) (by decide) (by decide)
    (by rw [eval_kronHom_nsmul, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [eval_kronHom_nsmul, ← hornerTree_eq 10000 7 sp_A (by decide)]; decide)
  simpa [map_nsmul, map_evalMvTree, zsmul_eq_mul, nsmul_eq_mul] using h

theorem map7_m2B :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) ((-2 : ℤ) • seedB) = evalMvTree (ZMod 7) sp_m2B := by
  rw [map_zsmul, map7_B]
  have h := map7_kron_mod7 (d := 3) (B := 10000) (by omega) (by omega)
    (isHomogeneous_nsmul (evalMvTree_isHomogeneous ℕ 3 sp_B (by decide)) 5)
    sp_m2B q_m2B (by decide) (by decide) (by decide) (by decide)
    (by rw [eval_kronHom_nsmul, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [eval_kronHom_nsmul, ← hornerTree_eq 10000 7 sp_B (by decide)]; decide)
  have hm2 : ((-2 : ℤ) : ZMod 7) = (5 : ZMod 7) := by decide
  have hm2p : ((-2 : ℤ) : MvPolynomial (Fin 4) (ZMod 7)) = (5 : MvPolynomial (Fin 4) (ZMod 7)) := by
    rw [← map_intCast (MvPolynomial.C : ZMod 7 →+* MvPolynomial (Fin 4) (ZMod 7)) (-2), hm2,
      map_ofNat]
  rw [zsmul_eq_mul, hm2p]
  simpa [map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_H : MvPolynomial.map (Int.castRingHom (ZMod 7)) seedH = evalMvTree (ZMod 7) sp_H := by
  change MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedQ1 ^ 3 + seedQ2 * seedG2 + seedA ^ 2 - seedB ^ 2) = _
  rw [map_sub, map_add, map_add, map_pow, map_mul, map_pow, map_pow,
    map7_Q1, map7_Q2, map7_g2, map7_A, map7_B]
  have h := map7_kron_mod7 (d := 6) (B := 100000) (by omega) (by omega)
    (by
      have h1 : ((evalMvTree ℕ sp_Q1) ^ 3).IsHomogeneous 6 := by simpa using (evalMvTree_isHomogeneous ℕ 2 sp_Q1 (by decide)).pow 3
      have h2 : (evalMvTree ℕ sp_Q2 * evalMvTree ℕ sp_g2).IsHomogeneous 6 := by simpa using (evalMvTree_isHomogeneous ℕ 2 sp_Q2 (by decide)).mul (evalMvTree_isHomogeneous ℕ 4 sp_g2 (by decide))
      have h3 : ((evalMvTree ℕ sp_A) ^ 2).IsHomogeneous 6 := by simpa using (evalMvTree_isHomogeneous ℕ 3 sp_A (by decide)).pow 2
      have h4 : (6 • (evalMvTree ℕ sp_B) ^ 2).IsHomogeneous 6 :=
        isHomogeneous_nsmul (by simpa using (evalMvTree_isHomogeneous ℕ 3 sp_B (by decide)).pow 2) 6
      exact ((h1.add h2).add h3).add h4)
    sp_H q_H (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, map_add, map_add, map_mul, map_pow, map_pow,
          Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
          eval_kronHom_nsmul, map_pow, Polynomial.eval_pow,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, map_add, map_add, map_mul, map_pow, map_pow,
          Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
          eval_kronHom_nsmul, map_pow, Polynomial.eval_pow,
          ← hornerTree_eq 100000 7 sp_Q1 (by decide),
          ← hornerTree_eq 100000 7 sp_Q2 (by decide),
          ← hornerTree_eq 100000 7 sp_g2 (by decide),
          ← hornerTree_eq 100000 7 sp_A (by decide),
          ← hornerTree_eq 100000 7 sp_B (by decide)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_pow, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_minor_0 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 0 1) = evalMvTree (ZMod 7) sp_minor_0 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 0 sp_Q2) * evalMvTree ℕ (pderivSpTree 1 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 0 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 1 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 1 sp_Q2) * evalMvTree ℕ (pderivSpTree 0 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 1 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 0 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_0 q_minor_0 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_minor_1 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 0 2) = evalMvTree (ZMod 7) sp_minor_1 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 0 sp_Q2) * evalMvTree ℕ (pderivSpTree 2 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 0 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 2 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 2 sp_Q2) * evalMvTree ℕ (pderivSpTree 0 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 2 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 0 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_1 q_minor_1 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_minor_2 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 0 3) = evalMvTree (ZMod 7) sp_minor_2 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 0 sp_Q2) * evalMvTree ℕ (pderivSpTree 3 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 0 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 3 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 3 sp_Q2) * evalMvTree ℕ (pderivSpTree 0 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 3 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 0 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_2 q_minor_2 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 0 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_minor_3 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 1 2) = evalMvTree (ZMod 7) sp_minor_3 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 1 sp_Q2) * evalMvTree ℕ (pderivSpTree 2 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 1 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 2 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 2 sp_Q2) * evalMvTree ℕ (pderivSpTree 1 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 2 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 1 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_3 q_minor_3 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_minor_4 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 1 3) = evalMvTree (ZMod 7) sp_minor_4 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 1 sp_Q2) * evalMvTree ℕ (pderivSpTree 3 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 1 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 3 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 3 sp_Q2) * evalMvTree ℕ (pderivSpTree 1 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 3 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 1 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_4 q_minor_4 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 1 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_minor_5 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (seedMinor 2 3) = evalMvTree (ZMod 7) sp_minor_5 := by
  rw [seedMinor, map_sub, map_mul, map_mul,
    ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_map,
    map7_Q2, map7_h, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 3) (B := 100000) (by omega) (by omega)
    (by
      have h1 : (evalMvTree ℕ (pderivSpTree 2 sp_Q2) * evalMvTree ℕ (pderivSpTree 3 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 2 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 3 sp_h) (by decide))
      have h2m : (evalMvTree ℕ (pderivSpTree 3 sp_Q2) * evalMvTree ℕ (pderivSpTree 2 sp_h)).IsHomogeneous 3 := by
        simpa using (evalMvTree_isHomogeneous ℕ 1 (pderivSpTree 3 sp_Q2) (by decide)).mul
          (evalMvTree_isHomogeneous ℕ 2 (pderivSpTree 2 sp_h) (by decide))
      exact h1.add (isHomogeneous_nsmul h2m 6))
    sp_minor_5 q_minor_5 (by decide) (by decide) (by decide) (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one,
          kronHom_evalMvTree_eval_one, kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [map_add, Polynomial.eval_add, map_mul, Polynomial.eval_mul, eval_kronHom_nsmul,
          map_mul, Polynomial.eval_mul,
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_h),
          ← listKronTree_eq 100000 7 (pderivSpTree 3 sp_Q2),
          ← listKronTree_eq 100000 7 (pderivSpTree 2 sp_h)]; decide)
  have hm1 : (-1 : ZMod 7) = 6 := by decide
  have hm1p : (-1 : MvPolynomial (Fin 4) (ZMod 7)) = 6 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, hm1, map_ofNat]
  rw [sub_eq_add_neg, ← neg_one_mul, hm1p]
  simpa [map_add, map_mul, map_nsmul, map_evalMvTree, nsmul_eq_mul] using h

theorem map7_dH_0 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 0 seedH) = evalMvTree (ZMod 7) sp_dH_0 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 0 sp_H) (by decide))
    sp_dH_0 q_dH_0 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 0 sp_H)]; decide)
  simpa [map_evalMvTree] using h

theorem map7_dH_1 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 1 seedH) = evalMvTree (ZMod 7) sp_dH_1 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 1 sp_H) (by decide))
    sp_dH_1 q_dH_1 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 1 sp_H)]; decide)
  simpa [map_evalMvTree] using h

theorem map7_dH_2 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 2 seedH) = evalMvTree (ZMod 7) sp_dH_2 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 2 sp_H) (by decide))
    sp_dH_2 q_dH_2 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 2 sp_H)]; decide)
  simpa [map_evalMvTree] using h

theorem map7_dH_3 :
    MvPolynomial.map (Int.castRingHom (ZMod 7)) (MvPolynomial.pderiv 3 seedH) = evalMvTree (ZMod 7) sp_dH_3 := by
  rw [← MvPolynomial.pderiv_map, map7_H, pderiv_evalMvTree]
  have h := map7_kron_mod7 (d := 5) (B := 100000) (by omega) (by omega)
    (evalMvTree_isHomogeneous ℕ 5 (pderivSpTree 3 sp_H) (by decide))
    sp_dH_3 q_dH_3 (by decide) (by decide) (by decide) (by decide)
    (by rw [kronHom_evalMvTree_eval_one]; decide)
    (by decide)
    (by rw [← listKronTree_eq 100000 7 (pderivSpTree 3 sp_H)]; decide)
  simpa [map_evalMvTree] using h

end SeedIdentities

end FptNormContactSeed


