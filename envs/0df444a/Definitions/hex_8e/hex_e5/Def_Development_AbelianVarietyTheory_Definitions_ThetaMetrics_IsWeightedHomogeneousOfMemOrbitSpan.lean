-- Prove2me | Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:11:24.009223+00:00
-- url     : https://prove2.me/theorems/8ee591ee-a6c7-5c6b-aee6-b9e9b3d106e6
-- title:
--   Is Weighted Homogeneous Of Mem Orbit Span
-- statement:
--   Definitions and structural lemmas for Is Weighted Homogeneous Of Mem Orbit Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
namespace GlobalTheory.Harm
abbrev Var (T : Type*) (p q : ℕ) (κ : Type*) := T × (Fin p ⊕ Fin q) × κ
abbrev Poly (R : Type*) [CommRing R] (T : Type*) (p q : ℕ) (κ : Type*) :=
  MvPolynomial (Var T p q κ) R
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
abbrev xVar (t : T) (a : Fin p) (k : κ) : Var T p q κ := (t, Sum.inl a, k)
abbrev yVar (t : T) (b : Fin q) (k : κ) : Var T p q κ := (t, Sum.inr b, k)
section Laplacian
variable [Fintype κ]
noncomputable def laplacian (t : T) (a : Fin p) (b : Fin q) : Module.End R (Poly R T p q κ) :=
  ∑ k : κ, (pderiv (xVar t a k)).toLinearMap ∘ₗ (pderiv (yVar t b k)).toLinearMap
theorem laplacian_apply (t : T) (a : Fin p) (b : Fin q) (P : Poly R T p q κ) :
    laplacian t a b P = ∑ k : κ, pderiv (xVar t a k) (pderiv (yVar t b k) P) := by
  simp [laplacian, LinearMap.sum_apply]
def IsHarmonic (P : Poly R T p q κ) : Prop := ∀ t a b, laplacian t a b P = 0
variable (R T p q κ) in

def harmonicSubmodule : Submodule R (Poly R T p q κ) where
  carrier := {P | IsHarmonic P}
  add_mem' hP hQ t a b := by rw [map_add, hP, hQ, add_zero]
  zero_mem' t a b := map_zero _
  smul_mem' r P hP t a b := by rw [map_smul, hP, smul_zero]
@[simp] theorem mem_harmonicSubmodule {P : Poly R T p q κ} :
    P ∈ harmonicSubmodule R T p q κ ↔ IsHarmonic P := Iff.rfl
theorem map_laplacian (f : R →+* S) (t : T) (a : Fin p) (b : Fin q) (P : Poly R T p q κ) :
    MvPolynomial.map f (laplacian t a b P) = laplacian t a b (MvPolynomial.map f P) := by
  simp [laplacian_apply, pderiv_map]
theorem IsHarmonic.map (f : R →+* S) {P : Poly R T p q κ} (hP : IsHarmonic P) :
    IsHarmonic (MvPolynomial.map f P) := fun t a b => by
  rw [← map_laplacian, hP, map_zero]
end Laplacian
section Forms
variable [Fintype κ]
noncomputable def rowForm (t : T) (r : Fin p ⊕ Fin q) : (κ → R) →ₗ[R] Poly R T p q κ where
  toFun v := ∑ k : κ, C (v k) * X (t, r, k)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]
noncomputable def xForm (t : T) (a : Fin p) : (κ → R) →ₗ[R] Poly R T p q κ :=
  rowForm t (Sum.inl a)
noncomputable def yForm (t : T) (b : Fin q) : (κ → R) →ₗ[R] Poly R T p q κ :=
  rowForm t (Sum.inr b)
theorem rowForm_apply (t : T) (r : Fin p ⊕ Fin q) (v : κ → R) :
    rowForm t r v = ∑ k : κ, C (v k) * X (t, r, k) := rfl
theorem xForm_apply (t : T) (a : Fin p) (ε : κ → R) :
    (xForm t a ε : Poly R T p q κ) = ∑ k : κ, C (ε k) * X (xVar t a k) := rfl
theorem yForm_apply (t : T) (b : Fin q) (φ : κ → R) :
    (yForm t b φ : Poly R T p q κ) = ∑ k : κ, C (φ k) * X (yVar t b k) := rfl
theorem rowForm_single [DecidableEq κ] (t : T) (r : Fin p ⊕ Fin q) (k : κ) :
    (rowForm t r (Pi.single k 1) : Poly R T p q κ) = X (t, r, k) := by
  rw [rowForm_apply, Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply]
@[simp] theorem xForm_single [DecidableEq κ] (t : T) (a : Fin p) (k : κ) :
    (xForm t a (Pi.single k 1) : Poly R T p q κ) = X (xVar t a k) := rowForm_single _ _ _
@[simp] theorem yForm_single [DecidableEq κ] (t : T) (b : Fin q) (k : κ) :
    (yForm t b (Pi.single k 1) : Poly R T p q κ) = X (yVar t b k) := rowForm_single _ _ _
abbrev lead {m : ℕ} (i : Fin m) : Fin (i.val + 1) → Fin m := Fin.castLE i.isLt
noncomputable def xMinor (t : T) (i : Fin p) (ε : Fin p → κ → R) : Poly R T p q κ :=
  (Matrix.of fun a b : Fin (i.val + 1) => xForm t (lead i a) (ε (lead i b))).det
noncomputable def yMinor (t : T) (i : Fin q) (φ : Fin q → κ → R) : Poly R T p q κ :=
  (Matrix.of fun a b : Fin (i.val + 1) => yForm t (lead i a) (φ (lead i b))).det
noncomputable def minorProd [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) : Poly R T p q κ :=
  ∏ t : T, ((∏ i : Fin p, xMinor t i (ε t) ^ c t i) * ∏ i : Fin q, yMinor t i (φ t) ^ c' t i)
def IsPerp (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) : Prop :=
  ∀ t a b, ε t a ⬝ᵥ φ t b = 0
theorem laplacian_xForm_mul_yForm (t : T) (a : Fin p) (b : Fin q) (ε φ : κ → R) :
    laplacian t a b (xForm t a ε * yForm t b φ : Poly R T p q κ) = C (ε ⬝ᵥ φ) := by
  classical
  have h1 (k : κ) : pderiv (yVar t b k) (xForm t a ε : Poly R T p q κ) = 0 := by
    simp [xForm_apply, pderiv_X, Pi.single_apply]
  have h2 (k : κ) : pderiv (yVar t b k) (yForm t b φ : Poly R T p q κ) = C (φ k) := by
    simp [yForm_apply, pderiv_X, Pi.single_apply]
  have h3 (k : κ) : pderiv (xVar t a k) (xForm t a ε : Poly R T p q κ) = C (ε k) := by
    simp [xForm_apply, pderiv_X, Pi.single_apply]
  simp [laplacian_apply, h1, h2, h3, dotProduct, mul_comm]
theorem IsPerp.map (f : R →+* S) {ε : T → Fin p → κ → R} {φ : T → Fin q → κ → R}
    (h : IsPerp ε φ) : IsPerp (fun t a => f ∘ ε t a) (fun t b => f ∘ φ t b) := fun t a b => by
  have := congrArg f (h t a b)
  simpa [dotProduct] using this
end Forms
section Degree
def partOf {m : ℕ} (c : Fin m → ℕ) (a : Fin m) : ℕ := ∑ i ∈ Finset.Ici a, c i
def partSize {m : ℕ} (c : Fin m → ℕ) : ℕ := ∑ i : Fin m, (i.val + 1) * c i
def typeDegree [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) : ℕ :=
  ∑ t : T, (partSize (c t) + partSize (c' t))
def diffOf {m : ℕ} (l : Fin m → ℕ) (i : Fin m) : ℕ :=
  l i - if h : i.val + 1 < m then l ⟨i.val + 1, h⟩ else 0
variable [Fintype κ] {M : Type*} [AddCommMonoid M]
def rowWeight (w : T → Fin p ⊕ Fin q → M) : Var T p q κ → M := fun v => w v.1 v.2.1
end Degree
section Subst
variable [Fintype κ] [Fintype κ'] [Fintype κ'']
noncomputable def colSubst (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) :
    Poly R T p q κ →ₐ[R] Poly R T p q κ' :=
  aeval fun v => match v with
    | (t, Sum.inl a, k) => xForm t a (A t k)
    | (t, Sum.inr b, k) => yForm t b fun l => B t l k
omit [Fintype κ] in

@[simp] theorem colSubst_X_xVar (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (t : T) (a : Fin p)
    (k : κ) : colSubst A B (X (xVar t a k) : Poly R T p q κ) = xForm t a (A t k) := by
  simp [colSubst]
omit [Fintype κ] in

@[simp] theorem colSubst_X_yVar (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (t : T) (b : Fin q)
    (k : κ) : colSubst A B (X (yVar t b k) : Poly R T p q κ) = yForm t b fun l => B t l k := by
  simp [colSubst]
theorem colSubst_xForm (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (t : T) (a : Fin p)
    (ε : κ → R) : colSubst A B (xForm t a ε : Poly R T p q κ) = xForm t a (ε ᵥ* A t) := by
  have : ε ᵥ* A t = ∑ k, ε k • A t k := by ext l; simp [vecMul, dotProduct]
  rw [this, map_sum, xForm_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_C_mul, map_smul, map_smul, colSubst_X_xVar]
theorem colSubst_yForm (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (t : T) (b : Fin q)
    (φ : κ → R) : colSubst A B (yForm t b φ : Poly R T p q κ) = yForm t b (B t *ᵥ φ) := by
  have : B t *ᵥ φ = ∑ k, φ k • fun l => B t l k := by ext l; simp [mulVec, dotProduct, mul_comm]
  rw [this, map_sum, yForm_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_C_mul, map_smul, map_smul, colSubst_X_yVar]
theorem colSubst_comp (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (A' : T → Matrix κ' κ'' R)
    (B' : T → Matrix κ'' κ' R) :
    (colSubst A' B').comp (colSubst (p := p) (q := q) A B) =
      colSubst (fun t => A t * A' t) (fun t => B' t * B t) := by
  refine MvPolynomial.algHom_ext fun ⟨t, r, k⟩ => ?_
  rcases r with a | b
  · rw [AlgHom.comp_apply, colSubst_X_xVar, colSubst_X_xVar, colSubst_xForm]; rfl
  · rw [AlgHom.comp_apply, colSubst_X_yVar, colSubst_X_yVar, colSubst_yForm]; rfl
theorem colSubst_one [DecidableEq κ] :
    colSubst (p := p) (q := q) (fun _ : T => (1 : Matrix κ κ R)) (fun _ => 1) = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun ⟨t, r, k⟩ => ?_
  rcases r with a | b
  · rw [colSubst_X_xVar, AlgHom.id_apply, ← xForm_single]
    congr 1; ext l; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [colSubst_X_yVar, AlgHom.id_apply, ← yForm_single]
    congr 1; ext l; simp [Matrix.one_apply, Pi.single_apply]
end Subst
section Action
variable [Fintype κ] [DecidableEq κ]
def vecAct (g : GL κ R) (φ : κ → R) : κ → R := (g : Matrix κ κ R) *ᵥ φ
def covecAct (g : GL κ R) (ε : κ → R) : κ → R := ε ᵥ* ((g⁻¹ : GL κ R) : Matrix κ κ R)
noncomputable def colActHom (g : T → GL κ R) : Poly R T p q κ →ₐ[R] Poly R T p q κ :=
  colSubst (fun t => ((g t)⁻¹ : GL κ R)) (fun t => g t)
theorem colActHom_one : colActHom (p := p) (q := q) (1 : T → GL κ R) = AlgHom.id R _ := by
  rw [← colSubst_one, colActHom]; simp
theorem colActHom_mul (g h : T → GL κ R) :
    colActHom (p := p) (q := q) (g * h) = (colActHom g).comp (colActHom h) := by
  rw [colActHom, colActHom, colActHom, colSubst_comp]
  simp only [Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul]
variable (R T p q κ) in

noncomputable def colAct : (T → GL κ R) →* (Poly R T p q κ ≃ₐ[R] Poly R T p q κ) where
  toFun g := AlgEquiv.ofAlgHom (colActHom g) (colActHom g⁻¹)
    (by rw [← colActHom_mul, mul_inv_cancel, colActHom_one])
    (by rw [← colActHom_mul, inv_mul_cancel, colActHom_one])
  map_one' := AlgEquiv.ext fun P => DFunLike.congr_fun colActHom_one P
  map_mul' g h := AlgEquiv.ext fun P => DFunLike.congr_fun (colActHom_mul g h) P
variable (R T p q κ) in

noncomputable def colRep : Representation R (T → GL κ R) (Poly R T p q κ) where
  toFun g := (colAct R T p q κ g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl
@[simp] theorem colRep_apply (g : T → GL κ R) (P : Poly R T p q κ) :
    colRep R T p q κ g P = colAct R T p q κ g P := rfl
theorem colAct_xForm (g : T → GL κ R) (t : T) (a : Fin p) (ε : κ → R) :
    colAct R T p q κ g (xForm t a ε) = xForm t a (covecAct (g t) ε) := colSubst_xForm _ _ _ _ _
theorem colAct_yForm (g : T → GL κ R) (t : T) (b : Fin q) (φ : κ → R) :
    colAct R T p q κ g (yForm t b φ) = yForm t b (vecAct (g t) φ) := colSubst_yForm _ _ _ _ _
end Action
section Base
variable (R) in

def baseCovec (h : p + q ≤ n) (a : Fin p) : Fin n → R :=
  Pi.single (Fin.castLE (by omega) a) 1
variable (R) in

def baseVec (h : p + q ≤ n) (b : Fin q) : Fin n → R :=
  Pi.single (Fin.rev (Fin.castLE (by omega) b)) 1
variable [Fintype T]
variable (R) in

noncomputable def basePoly (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) :
    Poly R T p q (Fin n) :=
  minorProd c c' (fun _ => baseCovec R h) (fun _ => baseVec R h)
variable (R) in

noncomputable def orbitSpan (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) :
    Submodule R (Poly R T p q (Fin n)) :=
  Submodule.span R (Set.range fun g : T → GL (Fin n) R =>
    colAct R T p q (Fin n) g (basePoly R h c c'))
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
theorem colAct_basePoly_mem (g : T → GL (Fin n) R) :
    colAct R T p q (Fin n) g (basePoly R h c c') ∈ orbitSpan R h c c' :=
  Submodule.subset_span ⟨g, rfl⟩
theorem colAct_mem_orbitSpan (g : T → GL (Fin n) R) {P : Poly R T p q (Fin n)}
    (hP : P ∈ orbitSpan R h c c') : colAct R T p q (Fin n) g P ∈ orbitSpan R h c c' := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨g', rfl⟩ := hP
    have := colAct_basePoly_mem h c c' (g * g')
    rwa [map_mul] at this
  | zero => simp
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul r P _ hP => rw [map_smul]; exact Submodule.smul_mem _ _ hP
variable (R) in

noncomputable def orbitSubrep : Subrepresentation (colRep R T p q (Fin n)) where
  toSubmodule := orbitSpan R h c c'
  apply_mem_toSubmodule g _ hP := colAct_mem_orbitSpan h c c' g hP
end Base
example : IsHarmonic (X (xVar () 0 0) * X (yVar () 0 0) - X (xVar () 0 1) * X (yVar () 0 1) :
    Poly ℤ Unit 1 1 (Fin 2)) := by
  rintro ⟨⟩ a b
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  simp only [← xForm_single, ← yForm_single, map_sub, laplacian_xForm_mul_yForm]
  simp
example : laplacian () 0 0 (X (xVar () 0 0) * X (yVar () 0 0) : Poly ℤ Unit 1 1 (Fin 2)) = 1 := by
  simp only [← xForm_single, ← yForm_single, laplacian_xForm_mul_yForm]
  simp
example : basePoly ℤ (show 1 + 1 ≤ 2 from le_rfl) (fun (_ : Unit) _ => 2) (fun _ _ => 1) =
    X (xVar () 0 0) ^ 2 * X (yVar () 0 1) := by
  simp [basePoly, minorProd, xMinor, yMinor, baseCovec, baseVec]
example : basePoly ℤ (show 2 + 0 ≤ 2 from le_rfl) (fun (_ : Unit) => ![0, 1]) (fun _ _ => 0) =
    X (xVar () 0 0) * X (xVar () 1 1) - X (xVar () 0 1) * X (xVar () 1 0) := by
  have : (xMinor () 1 (baseCovec ℤ (show 2 + 0 ≤ 2 from le_rfl)) : Poly ℤ Unit 2 0 (Fin 2)) =
      X (xVar () 0 0) * X (xVar () 1 1) - X (xVar () 0 1) * X (xVar () 1 0) := by
    refine (det_fin_two _).trans ?_
    simp only [baseCovec, of_apply, xForm_single]; rfl
  simp [basePoly, minorProd, this]
example : typeDegree (fun _ : Unit => ![2, 1]) (fun _ => ![2]) = 6 ∧ partOf ![2, 1] = ![3, 1] := by
  decide
example (u : Rˣ) (k : Fin n) :
    colAct R Unit 1 1 (Fin n) (fun _ => Matrix.GeneralLinearGroup.scalar (Fin n) u)
        (X (xVar () 0 k)) = (↑u⁻¹ : R) • X (xVar () 0 k) ∧
    colAct R Unit 1 1 (Fin n) (fun _ => Matrix.GeneralLinearGroup.scalar (Fin n) u)
        (X (yVar () 0 k)) = (u : R) • X (yVar () 0 k) := by
  simp only [← xForm_single, ← yForm_single, colAct_xForm, colAct_yForm, ← map_smul]
  constructor
  · congr 1
    rw [covecAct, ← map_inv]
    ext l; simp [Matrix.GeneralLinearGroup.scalar, Pi.single_apply, diagonal_apply, eq_comm]
  · congr 1
    ext l; simp [vecAct, Matrix.GeneralLinearGroup.scalar, Pi.single_apply, diagonal_apply, eq_comm]
end GlobalTheory.Harm


