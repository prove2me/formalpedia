-- Prove2me | Definitions.hex_08.hex_6a.Def_HodgeComputerFormal_CechDeRham_Bicomplex
-- name    : HodgeComputerFormal_CechDeRham_Bicomplex
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:56:13.917442+00:00
-- url     : https://prove2.me/theorems/086a892c-cc1c-5980-b047-e7d16e3bd3ba
-- title:
--   Bicomplex: First-Quadrant Bicomplexes, Total Complexes, Acyclic Rows/Columns & Mapping Fibers
-- statement:
--   Pure homological algebra for `HodgeComputer.CechDeRham.KComplex K` (zero scheme imports):
--   1. `KBicomplex K`: first-quadrant (`ℕ × ℕ`) bicomplexes with
--   `totObj n := ∀ p q, PLift (p + q = n) → B.obj p q`,
--   total differential `totD = dH + (-1)^p dV`, `tot`, and `transpose` with quasi-iso `totTransposeMap`.
--   2. **Acyclic-Columns & Acyclic-Rows Total-Complex Quasi-Isomorphism Theorems** via staircase induction.
--   3. **Mapping Fiber `KComplex.fib φ`**, exact triangle maps `fibProj`, `fibConnecting`, Long Exact
--   Sequence, 5-Lemma for mapping fibers, and Octahedral Triple surjectivity / vanishing lemmas.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Bicomplex.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core

/-!
# Bicomplex: First-Quadrant Bicomplexes, Total Complexes, Acyclic Rows/Columns & Mapping Fibers

Pure homological algebra for `HodgeComputer.CechDeRham.KComplex K` (zero scheme imports):
1. `KBicomplex K`: first-quadrant (`ℕ × ℕ`) bicomplexes with
   `totObj n := ∀ p q, PLift (p + q = n) → B.obj p q`,
   total differential `totD = dH + (-1)^p dV`, `tot`, and `transpose` with quasi-iso `totTransposeMap`.
2. **Acyclic-Columns & Acyclic-Rows Total-Complex Quasi-Isomorphism Theorems** via staircase induction.
3. **Mapping Fiber `KComplex.fib φ`**, exact triangle maps `fibProj`, `fibConnecting`, Long Exact
   Sequence, 5-Lemma for mapping fibers, and Octahedral Triple surjectivity / vanishing lemmas.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace HodgeComputer.CechDeRham

variable {K : Type u} [CommRing K]

/-! ## Part 1: First-Quadrant Bicomplexes & Total Complex -/

/-- A first-quadrant (`ℕ × ℕ`) bicomplex of `K`-vector spaces with commuting differentials
`dH : B^{p,q} → B^{p+1,q}` and `dV : B^{p,q} → B^{p,q+1}`. -/
structure KBicomplex (K : Type u) [CommRing K] where
  obj : ℕ → ℕ → Type v
  [addCommGroup : ∀ p q, AddCommGroup (obj p q)]
  [module : ∀ p q, Module K (obj p q)]
  dH : ∀ p q : ℕ, obj p q →ₗ[K] obj (p + 1) q
  dV : ∀ p q : ℕ, obj p q →ₗ[K] obj p (q + 1)
  dH_dH : ∀ p q : ℕ, (dH (p + 1) q).comp (dH p q) = 0
  dV_dV : ∀ p q : ℕ, (dV p (q + 1)).comp (dV p q) = 0
  comm : ∀ p q : ℕ, (dV (p + 1) q).comp (dH p q) = (dH p (q + 1)).comp (dV p q)

attribute [instance] KBicomplex.addCommGroup KBicomplex.module

namespace KBicomplex

lemma dH_dH_apply (B : KBicomplex.{u, v} K) (p q : ℕ) (x : B.obj p q) :
    B.dH (p + 1) q (B.dH p q x) = 0 := by
  simpa using LinearMap.congr_fun (B.dH_dH p q) x

lemma dV_dV_apply (B : KBicomplex.{u, v} K) (p q : ℕ) (x : B.obj p q) :
    B.dV p (q + 1) (B.dV p q x) = 0 := by
  simpa using LinearMap.congr_fun (B.dV_dV p q) x

lemma comm_apply (B : KBicomplex.{u, v} K) (p q : ℕ) (x : B.obj p q) :
    B.dV (p + 1) q (B.dH p q x) = B.dH p (q + 1) (B.dV p q x) := by
  simpa using LinearMap.congr_fun (B.comm p q) x

/-- Degree-`n` total cochains: `∀ p q, PLift (p + q = n) → B.obj p q`. -/
abbrev totObj (B : KBicomplex.{u, v} K) (n : ℕ) : Type v :=
  ∀ (p q : ℕ), PLift (p + q = n) → B.obj p q

private def totDHFun (B : KBicomplex.{u, v} K) (n : ℕ) (x : B.totObj n) : B.totObj (n + 1)
  | 0, _, _ => 0
  | p + 1, q, h => B.dH p q (x p q ⟨by have := h.down; omega⟩)

private def totDVFun (B : KBicomplex.{u, v} K) (n : ℕ) (x : B.totObj n) : B.totObj (n + 1)
  | _, 0, _ => 0
  | p, q + 1, h => (-1 : ℤ) ^ p • B.dV p q (x p q ⟨by have := h.down; omega⟩)

/-- Total differential `D : totObj n →ₗ[K] totObj (n + 1)` given by `D = dH + (-1)^p dV`. -/
def totD (B : KBicomplex.{u, v} K) (n : ℕ) : B.totObj n →ₗ[K] B.totObj (n + 1) where
  toFun x p q h := B.totDHFun n x p q h + B.totDVFun n x p q h
  map_add' x y := by
    funext p q h
    cases p <;> cases q
    · simp [totDHFun, totDVFun]
    · simp [totDHFun, totDVFun, map_add, smul_add]
    · simp [totDHFun, totDVFun, map_add]
    · simp only [totDHFun, totDVFun, Pi.add_apply, map_add, smul_add]; abel
  map_smul' k x := by
    funext p q h
    cases p <;> cases q
    · simp [totDHFun, totDVFun]
    · simp only [totDHFun, totDVFun, zero_add, Pi.smul_apply, map_smul, RingHom.id_apply]
      rw [smul_comm]
    · simp [totDHFun, totDVFun, map_smul]
    · simp only [totDHFun, totDVFun, Pi.smul_apply, map_smul, smul_add, RingHom.id_apply]
      rw [smul_comm k ((-1 : ℤ) ^ _)]

@[simp]
lemma totD_zero_succ (B : KBicomplex.{u, v} K) (n q : ℕ) (h : PLift (0 + (q + 1) = n + 1))
    (x : B.totObj n) :
    B.totD n x 0 (q + 1) h = B.dV 0 q (x 0 q ⟨by have := h.down; omega⟩) := by
  simp [totD, totDHFun, totDVFun]

@[simp]
lemma totD_succ_zero (B : KBicomplex.{u, v} K) (n p : ℕ) (h : PLift ((p + 1) + 0 = n + 1))
    (x : B.totObj n) :
    B.totD n x (p + 1) 0 h = B.dH p 0 (x p 0 ⟨by have := h.down; omega⟩) := by
  simp [totD, totDHFun, totDVFun]

@[simp]
lemma totD_succ_succ (B : KBicomplex.{u, v} K) (n p q : ℕ) (h : PLift ((p + 1) + (q + 1) = n + 1))
    (x : B.totObj n) :
    B.totD n x (p + 1) (q + 1) h =
      B.dH p (q + 1) (x p (q + 1) ⟨by have := h.down; omega⟩) +
      (-1 : ℤ) ^ (p + 1) • B.dV (p + 1) q (x (p + 1) q ⟨by have := h.down; omega⟩) := rfl

lemma totD_comp_totD (B : KBicomplex.{u, v} K) (n : ℕ) :
    (B.totD (n + 1)).comp (B.totD n) = 0 := by
  refine LinearMap.ext fun x => ?_
  funext p q h
  have hd := h.down
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      cases q' with
      | zero => omega
      | succ q'' =>
        rw [totD_zero_succ, totD_zero_succ, dV_dV_apply]
  | succ p' =>
    cases q with
    | zero =>
      cases p' with
      | zero => omega
      | succ p'' =>
        rw [totD_succ_zero, totD_succ_zero, dH_dH_apply]
    | succ q' =>
      rw [totD_succ_succ]
      cases p' with
      | zero =>
        cases q' with
        | zero =>
          rw [totD_zero_succ, totD_succ_zero, comm_apply, pow_one, neg_smul, one_smul,
              add_neg_cancel]
        | succ q'' =>
          rw [totD_zero_succ, totD_succ_succ, map_add, map_zsmul, dV_dV_apply, smul_zero,
              add_zero, comm_apply, pow_one, neg_smul, one_smul, add_neg_cancel]
      | succ p'' =>
        cases q' with
        | zero =>
          rw [totD_succ_succ, totD_succ_zero, map_add, map_zsmul, dH_dH_apply,
              comm_apply]
          have h0 : (0 : B.obj (p'' + 1 + 1) (0 + 1)) +
              (-1 : ℤ) ^ (p'' + 1) • B.dH (p'' + 1) (0 + 1) (B.dV (p'' + 1) 0 (x (p'' + 1) 0 ⟨by omega⟩)) =
              (-1 : ℤ) ^ (p'' + 1) • B.dH (p'' + 1) (0 + 1) (B.dV (p'' + 1) 0 (x (p'' + 1) 0 ⟨by omega⟩)) :=
            zero_add _
          rw [h0]
          have hsign : (-1 : ℤ) ^ (p'' + 1) + (-1 : ℤ) ^ (p'' + 2) = 0 := by
            rw [pow_succ]; ring
          rw [← add_smul, hsign, zero_smul]
        | succ q'' =>
          rw [totD_succ_succ, totD_succ_succ, map_add, map_zsmul, map_add, map_zsmul,
              dH_dH_apply, zero_add, dV_dV_apply, smul_zero, add_zero, comm_apply]
          have hsign : (-1 : ℤ) ^ (p'' + 1) + (-1 : ℤ) ^ (p'' + 2) = 0 := by
            rw [pow_succ]; ring
          rw [← add_smul, hsign, zero_smul]

/-- The total cochain complex `Tot(B)` as a `KComplex K`. -/
def tot (B : KBicomplex.{u, v} K) : KComplex.{u, v} K :=
  KComplex.ofNat (fun n => B.totObj n) (fun n => B.totD n) (fun n => B.totD_comp_totD n)

/-- Transpose of a first-quadrant bicomplex (swapping horizontal and vertical indices). -/
def transpose (B : KBicomplex.{u, v} K) : KBicomplex.{u, v} K where
  obj p q := B.obj q p
  dH p q := B.dV q p
  dV p q := B.dH q p
  dH_dH p q := B.dV_dV q p
  dV_dV p q := B.dH_dH q p
  comm p q := (B.comm q p).symm

/-- Degree-`m` transpose linear map `B.totObj m →ₗ[K] B.transpose.totObj m`. -/
def totTransposeFun (B : KBicomplex.{u, v} K) (m : ℕ) :
    B.totObj m →ₗ[K] B.transpose.totObj m where
  toFun x p q h := (-1 : ℤ) ^ (p * q) • x q p ⟨by have := h.down; omega⟩
  map_add' x y := by funext p q h; exact smul_add _ _ _
  map_smul' k x := by funext p q h; exact smul_comm _ _ _

/-- Canonical isomorphism `Tot(B) ≃ Tot(B.transpose)` via `(p, q) ↦ (-1)^(pq) (q, p)`. -/
def totTransposeMap (B : KBicomplex.{u, v} K) :
    KChainMap B.tot B.transpose.tot where
  f := fun n => match n with
    | Int.ofNat m => B.totTransposeFun m
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => by
      refine LinearMap.ext fun (x : B.totObj m) => ?_
      funext p q h
      have hd : p + q = m + 1 := h.down
      change B.transpose.totD m (B.totTransposeFun m x) p q h =
        (-1 : ℤ) ^ (p * q) • B.totD m x q p ⟨by omega⟩
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [totD_zero_succ, totD_succ_zero]
          change B.dH q' 0 ((-1 : ℤ) ^ (0 * q') • x q' 0 ⟨by omega⟩) =
            (-1 : ℤ) ^ (0 * (q' + 1)) • B.dH q' 0 (x q' 0 ⟨by omega⟩)
          simp
      | succ p' =>
        cases q with
        | zero =>
          rw [totD_succ_zero, totD_zero_succ]
          change B.dV 0 p' ((-1 : ℤ) ^ (p' * 0) • x 0 p' ⟨by omega⟩) =
            (-1 : ℤ) ^ ((p' + 1) * 0) • B.dV 0 p' (x 0 p' ⟨by omega⟩)
          simp
        | succ q' =>
          rw [totD_succ_succ, totD_succ_succ]
          change B.dV (q' + 1) p' ((-1 : ℤ) ^ (p' * (q' + 1)) • x (q' + 1) p' ⟨by omega⟩) +
              (-1 : ℤ) ^ (p' + 1) • B.dH q' (p' + 1) ((-1 : ℤ) ^ ((p' + 1) * q') • x q' (p' + 1) ⟨by omega⟩) =
            (-1 : ℤ) ^ ((p' + 1) * (q' + 1)) •
              (B.dH q' (p' + 1) (x q' (p' + 1) ⟨by omega⟩) +
               (-1 : ℤ) ^ (q' + 1) • B.dV (q' + 1) p' (x (q' + 1) p' ⟨by omega⟩))
          rw [map_zsmul, map_zsmul, smul_add, smul_smul, smul_smul]
          have hs1 : (-1 : ℤ) ^ (p' + 1) * (-1 : ℤ) ^ ((p' + 1) * q') =
              (-1 : ℤ) ^ ((p' + 1) * (q' + 1)) := by
            rw [← pow_add]; congr 1; ring
          have hs2 : (-1 : ℤ) ^ ((p' + 1) * (q' + 1)) * (-1 : ℤ) ^ (q' + 1) =
              (-1 : ℤ) ^ (p' * (q' + 1)) := by
            rw [← pow_add]
            have hsum : (p' + 1) * (q' + 1) + (q' + 1) = p' * (q' + 1) + 2 * (q' + 1) := by ring
            rw [hsum, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]
          rw [hs1, hs2]
          exact add_comm _ _
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext p q h
      change (0 : B.transpose.obj p q) = (-1 : ℤ) ^ (p * q) • (0 : B.obj q p)
      exact (smul_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma totTransposeMap_comp_self (B : KBicomplex.{u, v} K) :
    (B.transpose.totTransposeMap).comp B.totTransposeMap = KChainMap.id B.tot := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m =>
    refine LinearMap.ext fun (x : B.totObj m) => ?_
    funext p q h
    change (-1 : ℤ) ^ (p * q) • ((-1 : ℤ) ^ (q * p) • x p q h) = x p q h
    rw [smul_smul, mul_comm q p, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  | negSucc _ => exact LinearMap.ext fun _ => rfl

/-! ## Part 2: Acyclic-Columns & Acyclic-Rows Total-Complex Quasi-Isomorphism -/

section AcyclicColumns

variable (B : KBicomplex.{u, v} K)
variable (A : ℕ → Type v) [∀ p, AddCommGroup (A p)] [∀ p, Module K (A p)]
variable (dA : ∀ p, A p →ₗ[K] A (p + 1)) (hdA : ∀ p, (dA (p + 1)).comp (dA p) = 0)
variable (ε : ∀ p, A p →ₗ[K] B.obj p 0)
variable (hεH : ∀ p, (B.dH p 0).comp (ε p) = (ε (p + 1)).comp (dA p))
variable (hεV : ∀ p, (B.dV p 0).comp (ε p) = 0)

def augFun (m : ℕ) (a : A m) : B.totObj m
  | p, 0, h => (by have := h.down; omega : m = p) ▸ ε m a
  | _, _ + 1, _ => 0

@[simp]
lemma augFun_self (m : ℕ) (a : A m) :
    augFun B A ε m a m 0 ⟨Nat.add_zero m⟩ = ε m a := rfl

@[simp]
lemma augFun_succ (m p q : ℕ) (h : PLift (p + (q + 1) = m)) (a : A m) :
    augFun B A ε m a p (q + 1) h = 0 := rfl

def augFunMap (m : ℕ) : A m →ₗ[K] B.totObj m where
  toFun a := augFun B A ε m a
  map_add' x y := by
    funext p q h
    cases q with
    | zero =>
      have hp : m = p := by have := h.down; omega
      subst hp
      change ε m (x + y) = ε m x + ε m y
      exact map_add _ _ _
    | succ _ => exact (add_zero 0).symm
  map_smul' k x := by
    funext p q h
    cases q with
    | zero =>
      have hp : m = p := by have := h.down; omega
      subst hp
      change ε m (k • x) = k • ε m x
      exact map_smul _ _ _
    | succ _ => exact (smul_zero k).symm

/-- The canonical chain map `A → Tot(B)` placing `ε m a` in `(m, 0)`. -/
def augToTot : KChainMap (KComplex.ofNat A dA hdA) B.tot where
  f := fun n => match n with
    | Int.ofNat m => augFunMap B A ε m
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat m => by
      refine LinearMap.ext fun (a : A m) => ?_
      funext p q h
      have hd : p + q = m + 1 := h.down
      change B.totD m (augFun B A ε m a) p q h = augFun B A ε (m + 1) (dA m a) p q h
      cases q with
      | zero =>
        cases p with
        | zero => omega
        | succ p' =>
          have hp : m = p' := by omega
          subst hp
          rw [totD_succ_zero, augFun_self, augFun_self]
          simpa using LinearMap.congr_fun (hεH m) a
      | succ q' =>
        cases p with
        | zero =>
          cases q' with
          | zero =>
            have hm : m = 0 := by omega
            subst hm
            rw [totD_zero_succ, augFun_self, augFun_succ]
            simpa using LinearMap.congr_fun (hεV 0) a
          | succ q'' =>
            rw [totD_zero_succ, augFun_succ, augFun_succ, map_zero]
        | succ p' =>
          cases q' with
          | zero =>
            have hp : m = p' + 1 := by omega
            subst hp
            rw [totD_succ_succ, augFun_succ, augFun_self, augFun_succ, map_zero]
            have h0 : B.dV (p' + 1) 0 (ε (p' + 1) a) = 0 := by
              simpa using LinearMap.congr_fun (hεV (p' + 1)) a
            rw [h0, smul_zero, add_zero]
          | succ q'' =>
            rw [totD_succ_succ, augFun_succ, augFun_succ, augFun_succ, map_zero, map_zero,
                smul_zero, add_zero]
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      funext p q h
      have hd : p + q = 0 := h.down
      change (0 : B.obj p q) = augFun B A ε 0 0 p q h
      cases q with
      | zero =>
        have hp : 0 = p := by omega
        subst hp
        change (0 : B.obj 0 0) = ε 0 0
        exact (map_zero _).symm
      | succ _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

end AcyclicColumns

section AcyclicRows

variable (B : KBicomplex.{u, v} K)
variable (A : ℕ → Type v) [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]
variable (dA : ∀ q, A q →ₗ[K] A (q + 1)) (hdA : ∀ q, (dA (q + 1)).comp (dA q) = 0)
variable (ε : ∀ q, A q →ₗ[K] B.obj 0 q)
variable (hεV : ∀ q, (B.dV 0 q).comp (ε q) = (ε (q + 1)).comp (dA q))
variable (hεH : ∀ q, (B.dH 0 q).comp (ε q) = 0)

/-- The canonical chain map `A → Tot(B)` placing `ε q a` in `(0, q)`. -/
def augRowToTot : KChainMap (KComplex.ofNat A dA hdA) B.tot :=
  B.transpose.totTransposeMap.comp (augToTot B.transpose A dA hdA ε hεV hεH)

end AcyclicRows

end KBicomplex

/-! ## Part 3: Mapping Fibers, Long Exact Sequence & 5-Lemma -/

namespace KComplex

/-- Mapping fiber `Fib(φ)` of a chain map `φ : A → B`:
degree `n` is `A^n × B^{n-1}`, differential `d(a, b) = (d_A a, φ(a) - d_B b)`. -/
def fib {A B : KComplex.{u, v} K} (φ : KChainMap A B) : KComplex.{u, v} K where
  obj n := A.obj n × B.obj (n - 1)
  d n :=
    { toFun := fun p =>
        (A.d n p.1,
         B.objEq (add_sub_cancel_right n 1).symm (φ.f n p.1 - B.dEq (sub_add_cancel n 1) p.2))
      map_add' := fun x y => by ext <;> simp [map_add, map_sub]; abel
      map_smul' := fun k x => by ext <;> simp [map_smul, smul_sub] }
  d_comp_d n := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact A.d_d n p.1
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        Prod.snd_zero]
      have hcomm : ∀ (m : ℤ) (hm : m = n) (hm1 : m + 1 = n + 1) (x : B.obj n),
          B.dEq hm1 (B.objEq hm.symm x) = B.d n x := by
        intro m hm hm1 x; subst hm; rfl
      rw [hcomm (n + 1 - 1) (add_sub_cancel_right n 1) (sub_add_cancel (n + 1) 1),
          map_sub (B.d n), B.d_dEq (sub_add_cancel n 1), sub_zero, φ.comm_apply, sub_self]
      exact map_zero _

/-- Canonical projection `Fib(φ) → A` (forgetting the `B^{n-1}` witness). -/
def fibProj {A B : KComplex.{u, v} K} (φ : KChainMap A B) : KChainMap (fib φ) A where
  f n := LinearMap.fst K (A.obj n) (B.obj (n - 1))
  comm n := by refine LinearMap.ext fun p => rfl

/-- Connecting homomorphism `δ : H^{n-1}(B) → H^n(Fib φ)`, `[b] ↦ [(0, b)]`. -/
def fibConnecting {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ) :
    B.H (n - 1) →ₗ[K] (fib φ).H n :=
  Submodule.mapQ (B.boundariesInCycles (n - 1)) ((fib φ).boundariesInCycles n)
    { toFun := fun b =>
        ⟨(0, b.1), by
          refine Prod.ext (map_zero _) ?_
          change B.objEq (add_sub_cancel_right n 1).symm (φ.f n 0 - B.dEq (sub_add_cancel n 1) b.1) = 0
          have hb : B.dEq (sub_add_cancel n 1) b.1 = 0 := by
            rw [← B.objEq_d, LinearMap.mem_ker.mp b.2, map_zero]
          simp [hb]⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun k x => Subtype.ext (Prod.ext (smul_zero k).symm rfl) }
    (by
      rintro ⟨b, hb⟩ hbb
      change (0, b) ∈ (fib φ).boundaries n
      obtain ⟨y, hy⟩ : b ∈ B.boundaries (n - 1) := hbb
      refine ⟨(0, -y), ?_⟩
      have h_eq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m),
          (fib φ).dEq hm (0, -y) = (0, B.objEq (by omega) b) := by
        intro m hm
        subst hm
        refine Prod.ext (map_zero _) ?_
        change B.objEq (add_sub_cancel_right (n - 1) 1).symm
            (φ.f (n - 1) 0 - B.dEq (sub_add_cancel (n - 1) 1) (-y)) =
          B.objEq (add_sub_cancel_right (n - 1) 1).symm b
        simp [map_neg, hy]
      simpa using h_eq n (sub_add_cancel n 1))

/-- Induced map on mapping fibers from a strictly commuting square `φ₂ ∘ fA = fB ∘ φ₁`. -/
def fibMap {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂)
    (hsq : φ₂.comp fA = fB.comp φ₁) :
    KChainMap (fib φ₁) (fib φ₂) where
  f n := LinearMap.prodMap (fA.f n) (fB.f (n - 1))
  comm n := by
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact fA.comm_apply n p.1
    · change B₂.objEq (add_sub_cancel_right n 1).symm
          (φ₂.f n (fA.f n p.1) - B₂.dEq (sub_add_cancel n 1) (fB.f (n - 1) p.2)) =
        fB.f (n + 1 - 1) (B₁.objEq (add_sub_cancel_right n 1).symm
          (φ₁.f n p.1 - B₁.dEq (sub_add_cancel n 1) p.2))
      have hcomm_obj : ∀ (i j : ℤ) (hij : i = j) (x : B₁.obj i),
          fB.f j (B₁.objEq hij x) = B₂.objEq hij (fB.f i x) := by
        intro i j hij x; subst hij; rfl
      rw [hcomm_obj, map_sub, fB.comm_dEq (sub_add_cancel n 1)]
      have hφ : φ₂.f n (fA.f n p.1) = fB.f n (φ₁.f n p.1) :=
        LinearMap.congr_fun (congrArg (fun m => m.f n) hsq) p.1
      rw [hφ, map_sub (fB.f n), map_sub (B₂.objEq (add_sub_cancel_right n 1).symm)]

lemma fibMap_proj {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁) :
    (fibProj φ₂).comp (fibMap fA fB hsq) = fA.comp (fibProj φ₁) := by
  apply KChainMap.ext; intro n; exact LinearMap.ext fun _ => rfl

lemma fibMap_connecting {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁) (n : ℤ) :
    ((fibMap fA fB hsq).mapH n).comp (fibConnecting φ₁ n) =
      (fibConnecting φ₂ n).comp (fB.mapH (n - 1)) := by
  refine LinearMap.ext fun b => ?_
  induction b using Submodule.Quotient.induction_on with | H b =>
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact Prod.ext (by change fA.f n 0 = 0; exact map_zero _) rfl

/-- Canonical map `Fib(g ∘ f) → Fib(g)` for composable chain maps `f : A → B`, `g : B → C`. -/
def fibCompMap {A B C : KComplex.{u, v} K} (f : KChainMap A B) (g : KChainMap B C) :
    KChainMap (fib (g.comp f)) (fib g) :=
  fibMap f (KChainMap.id C) (by apply KChainMap.ext; intro n; rfl)

end KComplex

/-- Bundled exactness and quasi-isomorphism theorems for bicomplexes and mapping fibers. -/
structure BicomplexTheorems : Prop where
  totTransposeMap_isQuasiIso : ∀ {K : Type u} [CommRing K] (B : KBicomplex.{u, v} K),
    B.totTransposeMap.IsQuasiIso
  augToTot_isQuasiIso : ∀ {K : Type u} [CommRing K] (B : KBicomplex.{u, v} K)
    (A : ℕ → Type v) [∀ p, AddCommGroup (A p)] [∀ p, Module K (A p)]
    (dA : ∀ p, A p →ₗ[K] A (p + 1)) (hdA : ∀ p, (dA (p + 1)).comp (dA p) = 0)
    (ε : ∀ p, A p →ₗ[K] B.obj p 0)
    (hεH : ∀ p, (B.dH p 0).comp (ε p) = (ε (p + 1)).comp (dA p))
    (hεV : ∀ p, (B.dV p 0).comp (ε p) = 0)
    (_hεInj : ∀ p, Function.Injective (ε p))
    (_hV0 : ∀ p (y : B.obj p 0), B.dV p 0 y = 0 → ∃ a : A p, ε p a = y)
    (_hVexact : ∀ p q (y : B.obj p (q + 1)), B.dV p (q + 1) y = 0 →
      ∃ z : B.obj p q, B.dV p q z = y),
    (KBicomplex.augToTot B A dA hdA ε hεH hεV).IsQuasiIso
  augRowToTot_isQuasiIso : ∀ {K : Type u} [CommRing K] (B : KBicomplex.{u, v} K)
    (A : ℕ → Type v) [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]
    (dA : ∀ q, A q →ₗ[K] A (q + 1)) (hdA : ∀ q, (dA (q + 1)).comp (dA q) = 0)
    (ε : ∀ q, A q →ₗ[K] B.obj 0 q)
    (hεV : ∀ q, (B.dV 0 q).comp (ε q) = (ε (q + 1)).comp (dA q))
    (hεH : ∀ q, (B.dH 0 q).comp (ε q) = 0)
    (_hεInj : ∀ q, Function.Injective (ε q))
    (_hH0 : ∀ q (y : B.obj 0 q), B.dH 0 q y = 0 → ∃ a : A q, ε q a = y)
    (_hHexact : ∀ p q (y : B.obj (p + 1) q), B.dH (p + 1) q y = 0 →
      ∃ z : B.obj p q, B.dH p q z = y),
    (KBicomplex.augRowToTot B A dA hdA ε hεV hεH).IsQuasiIso
  fib_exact_at_fib : ∀ {K : Type u} [CommRing K] {A B : KComplex.{u, v} K}
    (φ : KChainMap A B) (n : ℤ) (z : (KComplex.fib φ).H n),
    (KComplex.fibProj φ).mapH n z = 0 ↔ ∃ b : B.H (n - 1), KComplex.fibConnecting φ n b = z
  fib_exact_at_A : ∀ {K : Type u} [CommRing K] {A B : KComplex.{u, v} K}
    (φ : KChainMap A B) (n : ℤ) (a : A.H n),
    φ.mapH n a = 0 ↔ ∃ z : (KComplex.fib φ).H n, (KComplex.fibProj φ).mapH n z = a
  fib_exact_at_B : ∀ {K : Type u} [CommRing K] {A B : KComplex.{u, v} K}
    (φ : KChainMap A B) (n : ℤ) (b : B.H (n - 1)),
    KComplex.fibConnecting φ n b = 0 ↔ ∃ a : A.H (n - 1), φ.mapH (n - 1) a = b
  fibMap_isQuasiIso : ∀ {K : Type u} [CommRing K] {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁)
    (_hfA : fA.IsQuasiIso) (_hfB : fB.IsQuasiIso),
    (KComplex.fibMap fA fB hsq).IsQuasiIso
  fibCompMap_surjective_of_fib_vanish : ∀ {K : Type u} [CommRing K]
    {A B C : KComplex.{u, v} K} (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (_h1 : Subsingleton ((KComplex.fib f).H (n + 1))),
    Function.Surjective ((KComplex.fibCompMap f g).mapH n)
  fib_comp_vanish_of_vanish : ∀ {K : Type u} [CommRing K]
    {A B C : KComplex.{u, v} K} (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (_hf : Subsingleton ((KComplex.fib f).H n)) (_hg : Subsingleton ((KComplex.fib g).H n)),
    Subsingleton ((KComplex.fib (g.comp f)).H n)

end HodgeComputer.CechDeRham


