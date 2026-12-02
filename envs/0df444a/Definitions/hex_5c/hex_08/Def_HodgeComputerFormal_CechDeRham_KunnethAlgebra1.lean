-- Prove2me | Definitions.hex_5c.hex_08.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebra1
-- name    : HodgeComputerFormal_CechDeRham_KunnethAlgebra1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:14:19.026565+00:00
-- url     : https://prove2.me/theorems/5c084a8e-2771-5d10-8683-28e9d3a7ef04
-- title:
--   KunnethAlgebra1: Tensor Product of `KComplex K` and Graded Symmetry
-- statement:
--   Core linear-algebraic definitions for the tensor product bicomplex `tensorBicomplex A B`,
--   total complex `tensorComplex A B`, functoriality `tensorChainMap`, pure tensors `tensorSingle`,
--   and graded symmetry `tensorSwap`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethAlgebra.lean

import Definitions.hex_be.hex_55.Def_HodgeComputerFormal_CechDeRham_Support1API

/-!
# KunnethAlgebra1: Tensor Product of `KComplex K` and Graded Symmetry

Core linear-algebraic definitions for the tensor product bicomplex `tensorBicomplex A B`,
total complex `tensorComplex A B`, functoriality `tensorChainMap`, pure tensors `tensorSingle`,
and graded symmetry `tensorSwap`.
-/

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section AlgebraicKunneth

variable {K : Type u} [CommRing K]

/-- Non-negative support predicate on a `KComplex K` (`obj (negSucc k)` is subsingleton). -/
def KComplex.IsNatSupported (A : KComplex.{u, v} K) : Prop :=
  ∀ k : ℕ, Subsingleton (A.obj (Int.negSucc k))

lemma KComplex.ofNat_isNatSupported (X : ℕ → Type v) [∀ n, AddCommGroup (X n)]
    [∀ n, Module K (X n)] (d : ∀ n, X n →ₗ[K] X (n + 1))
    (hd : ∀ n, (d (n + 1)).comp (d n) = 0) :
    (KComplex.ofNat X d hd).IsNatSupported :=
  fun _ => inferInstanceAs (Subsingleton PUnit)

lemma KComplex.fib_isNatSupported {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) :
    (KComplex.fib φ).IsNatSupported := fun k => by
  have h1 : Subsingleton (A.obj (Int.negSucc k)) := hA k
  have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
  have h2 : Subsingleton (B.obj (Int.negSucc k - 1)) := by rw [hneg]; exact hB (k + 1)
  exact @instSubsingletonProd _ _ h1 h2

/-- Helper differential `A.obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat (p + 1))`. -/
def KComplex.dNat (A : KComplex.{u, v} K) (p : ℕ) :
    A.obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat (p + 1)) :=
  A.d (Int.ofNat p)

lemma KComplex.dNat_comp_dNat (A : KComplex.{u, v} K) (p : ℕ) :
    (A.dNat (p + 1)).comp (A.dNat p) = 0 := by
  ext x
  exact A.d_d (Int.ofNat p) x

lemma KChainMap.comm_dNat {A B : KComplex.{u, v} K} (φ : KChainMap A B) (p : ℕ)
    (x : A.obj (Int.ofNat p)) :
    B.dNat p (φ.f (Int.ofNat p) x) = φ.f (Int.ofNat (p + 1)) (A.dNat p x) :=
  φ.comm_dEq (rfl : Int.ofNat p + 1 = Int.ofNat (p + 1)) x

/-- First-quadrant tensor-product bicomplex `(A ⊗_K B)^{p,q} = A^p ⊗_K B^q`. -/
abbrev tensorBicomplex (A B : KComplex.{u, v} K) : KBicomplex.{u, v} K where
  obj p q := A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat q)
  dH p q := (A.dNat p).rTensor (B.obj (Int.ofNat q))
  dV p q := (B.dNat q).lTensor (A.obj (Int.ofNat p))
  dH_dH p q := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.zero_apply]
    have h0 : A.dNat (p + 1) (A.dNat p a) = 0 := LinearMap.congr_fun (A.dNat_comp_dNat p) a
    rw [h0, TensorProduct.zero_tmul]
  dV_dV p q := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.zero_apply]
    have h0 : B.dNat (q + 1) (B.dNat q b) = 0 := LinearMap.congr_fun (B.dNat_comp_dNat q) b
    rw [h0, TensorProduct.tmul_zero]
  comm p q := by
    apply TensorProduct.ext'; intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

/-- Total tensor-product complex `A ⊗_K B := Tot(tensorBicomplex A B)`. -/
abbrev tensorComplex (A B : KComplex.{u, v} K) : KComplex.{u, v} K :=
  (tensorBicomplex A B).tot

lemma tensorComplex_isNatSupported (A B : KComplex.{u, v} K) :
    (tensorComplex A B).IsNatSupported :=
  KComplex.ofNat_isNatSupported _ _ (tensorBicomplex A B).totD_comp_totD

/-- Degree-`m` map on total tensor objects induced by chain maps `φ : A₁ → A₂`, `ψ : B₁ → B₂`. -/
def tensorChainMapFun {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) (m : ℕ) :
    (tensorBicomplex A₁ B₁).totObj m →ₗ[K] (tensorBicomplex A₂ B₂).totObj m where
  toFun x p q h := TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q)) (x p q h)
  map_add' x₁ x₂ := by
    funext p q h
    exact map_add (TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q))) (x₁ p q h) (x₂ p q h)
  map_smul' r x := by
    funext p q h
    exact map_smul (TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q))) r (x p q h)

/-- Functorial tensor product of chain maps `φ ⊗ ψ : A₁ ⊗ B₁ → A₂ ⊗ B₂`. -/
def tensorChainMap {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) :
    KChainMap (tensorComplex A₁ B₁) (tensorComplex A₂ B₂) where
  f n := match n with
    | Int.ofNat m => tensorChainMapFun φ ψ m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext fun (x : (tensorBicomplex A₁ B₁).totObj m) => by
        funext p q h
        have hd : p + q = m + 1 := h.down
        have hdH : ∀ (p' q' : ℕ) (v : A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')),
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat q'))
              (TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q')) v) =
            TensorProduct.map (φ.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat q'))
              ((A₁.dNat p').rTensor (B₁.obj (Int.ofNat q')) v) := by
          intro p' q' v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, φ.comm_dNat]
          | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
        have hdV : ∀ (p' q' : ℕ) (v : A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')),
            (B₂.dNat q').lTensor (A₂.obj (Int.ofNat p'))
              (TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q')) v) =
            TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat (q' + 1)))
              ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat p')) v) := by
          intro p' q' v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, ψ.comm_dNat]
          | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            change (tensorBicomplex A₂ B₂).totD m (tensorChainMapFun φ ψ m x) 0 (q' + 1) h =
              TensorProduct.map (φ.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1)))
                ((tensorBicomplex A₁ B₁).totD m x 0 (q' + 1) h)
            rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
            exact hdV 0 q' (x 0 q' ⟨by omega⟩)
        | succ p' =>
          cases q with
          | zero =>
            change (tensorBicomplex A₂ B₂).totD m (tensorChainMapFun φ ψ m x) (p' + 1) 0 h =
              TensorProduct.map (φ.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0))
                ((tensorBicomplex A₁ B₁).totD m x (p' + 1) 0 h)
            rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
            exact hdH p' 0 (x p' 0 ⟨by omega⟩)
          | succ q' =>
            change (tensorBicomplex A₂ B₂).totD m (tensorChainMapFun φ ψ m x) (p' + 1) (q' + 1) h =
              TensorProduct.map (φ.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1)))
                ((tensorBicomplex A₁ B₁).totD m x (p' + 1) (q' + 1) h)
            rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ, map_add, map_zsmul]
            exact congrArg₂ (· + ·) (hdH p' (q' + 1) _) (congrArg ((-1 : ℤ) ^ (p' + 1) • ·) (hdV (p' + 1) q' _))
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        funext p q h
        change (0 : A₂.obj (Int.ofNat p) ⊗[K] B₂.obj (Int.ofNat q)) =
          TensorProduct.map (φ.f (Int.ofNat p)) (ψ.f (Int.ofNat q)) 0
        exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma tensorChainMap_id (A B : KComplex.{u, v} K) :
    tensorChainMap (KChainMap.id A) (KChainMap.id B) = KChainMap.id (tensorComplex A B) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A B).totObj m) => ?_
    funext p q h
    change TensorProduct.map LinearMap.id LinearMap.id (x p q h) = x p q h
    rw [TensorProduct.map_id, LinearMap.id_apply]

lemma tensorChainMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : KComplex.{u, v} K}
    (φ₂ : KChainMap A₂ A₃) (φ₁ : KChainMap A₁ A₂)
    (ψ₂ : KChainMap B₂ B₃) (ψ₁ : KChainMap B₁ B₂) :
    tensorChainMap (φ₂.comp φ₁) (ψ₂.comp ψ₁) =
      (tensorChainMap φ₂ ψ₂).comp (tensorChainMap φ₁ ψ₁) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A₁ B₁).totObj m) => ?_
    funext p q h
    change TensorProduct.map ((φ₂.f (Int.ofNat p)).comp (φ₁.f (Int.ofNat p)))
        ((ψ₂.f (Int.ofNat q)).comp (ψ₁.f (Int.ofNat q))) (x p q h) =
      TensorProduct.map (φ₂.f (Int.ofNat p)) (ψ₂.f (Int.ofNat q))
        (TensorProduct.map (φ₁.f (Int.ofNat p)) (ψ₁.f (Int.ofNat q)) (x p q h))
    rw [TensorProduct.map_comp, LinearMap.comp_apply]

/-- Pure-tensor element in `(tensorComplex A B).obj (Int.ofNat (p + q))` concentrated at `(p, q)`. -/
def tensorSingle {A B : KComplex.{u, v} K} (p q : ℕ) :
    A.obj (Int.ofNat p) ⊗[K] B.obj (Int.ofNat q) →ₗ[K] (tensorBicomplex A B).totObj (p + q) where
  toFun v p' q' _ :=
    if hp : p' = p then
      if hq : q' = q then hp ▸ hq ▸ v else 0
    else 0
  map_add' v₁ v₂ := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp
      by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]
  map_smul' r v := by
    funext p' q' h
    by_cases hp : p' = p
    · subst hp
      by_cases hq : q' = q
      · subst hq; simp
      · simp [hq]
    · simp [hp]

lemma tensorSingle_totD {A B : KComplex.{u, v} K} (p q : ℕ)
    (a : A.obj (Int.ofNat p)) (b : B.obj (Int.ofNat q)) :
    (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a ⊗ₜ[K] b)) =
      (fun (p' q' : ℕ) (_ : PLift (p' + q' = p + q + 1)) =>
        if hp : p' = p + 1 then
          if hq : q' = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0
        else 0 : (tensorBicomplex A B).totObj (p + q + 1)) +
      (-1 : ℤ) ^ p • (fun (p' q' : ℕ) (_ : PLift (p' + q' = p + q + 1)) =>
        if hp : p' = p then
          if hq : q' = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0
        else 0 : (tensorBicomplex A B).totObj (p + q + 1)) := by
  funext p' q' h
  have hd : p' + q' = p + q + 1 := h.down
  change (tensorBicomplex A B).totD (p + q) (tensorSingle p q (a ⊗ₜ[K] b)) p' q' h =
    (if hp : p' = p + 1 then if hq : q' = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0 else 0) +
    (-1 : ℤ) ^ p • (if hp : p' = p then if hq : q' = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0 else 0)
  cases p' with
  | zero =>
    cases q' with
    | zero => omega
    | succ q'' =>
      rw [KBicomplex.totD_zero_succ]
      have hL0 : (if hp : 0 = p + 1 then if hq : q'' + 1 = q then hp ▸ hq ▸ (A.dNat p a ⊗ₜ[K] b) else 0 else 0 :
          A.obj (Int.ofNat 0) ⊗[K] B.obj (Int.ofNat (q'' + 1))) = 0 := by simp
      rw [hL0]
      conv_rhs => rw [zero_add]
      change (B.dNat q'').lTensor (A.obj (Int.ofNat 0)) (tensorSingle p q (a ⊗ₜ b) 0 q'' _) = _
      dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hp : 0 = p
      · subst hp
        simp only [↓reduceDIte, pow_zero, one_zsmul]
        by_cases hq : q'' = q
        · subst hq; simp only [↓reduceDIte]; exact LinearMap.lTensor_tmul _ _ _ _
        · have hq1 : ¬ (q'' + 1 = q + 1) := fun e => hq (Nat.succ.inj e)
          simp only [hq, hq1, ↓reduceDIte, map_zero]
      · simp only [hp, ↓reduceDIte, map_zero, smul_zero]
  | succ p'' =>
    cases q' with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      have hR0 : (if hp : p'' + 1 = p then if hq : 0 = q + 1 then hp ▸ hq ▸ (a ⊗ₜ[K] B.dNat q b) else 0 else 0 :
          A.obj (Int.ofNat (p'' + 1)) ⊗[K] B.obj (Int.ofNat 0)) = 0 := by
        by_cases hp : p'' + 1 = p
        · simp [hp]
        · simp [hp]
      rw [hR0, smul_zero]
      conv_rhs => rw [add_zero]
      change (A.dNat p'').rTensor (B.obj (Int.ofNat 0)) (tensorSingle p q (a ⊗ₜ b) p'' 0 _) = _
      dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hp : p'' = p
      · subst hp
        simp only [↓reduceDIte]
        by_cases hq : 0 = q
        · subst hq; simp only [↓reduceDIte]; exact LinearMap.rTensor_tmul _ _ _ _
        · simp only [hq, ↓reduceDIte, map_zero]
      · have hp1 : ¬ (p'' + 1 = p + 1) := fun e => hp (Nat.succ.inj e)
        simp only [hp, hp1, ↓reduceDIte, map_zero]
    | succ q'' =>
      rw [KBicomplex.totD_succ_succ]
      change (A.dNat p'').rTensor _ (tensorSingle p q (a ⊗ₜ b) p'' (q'' + 1) _) +
          (-1 : ℤ) ^ (p'' + 1) • (B.dNat q'').lTensor _ (tensorSingle p q (a ⊗ₜ b) (p'' + 1) q'' _) = _
      congr 1
      · dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hp : p'' = p
        · subst hp
          simp only [↓reduceDIte]
          by_cases hq : q'' + 1 = q
          · subst hq; simp only [↓reduceDIte]; exact LinearMap.rTensor_tmul _ _ _ _
          · simp only [hq, ↓reduceDIte, map_zero]
        · have hp1 : ¬ (p'' + 1 = p + 1) := fun e => hp (Nat.succ.inj e)
          simp only [hp, hp1, ↓reduceDIte, map_zero]
      · dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hp : p'' + 1 = p
        · subst hp
          simp only [↓reduceDIte]
          by_cases hq : q'' = q
          · subst hq; simp only [↓reduceDIte]; congr 1
          · have hq1 : ¬ (q'' + 1 = q + 1) := fun e => hq (Nat.succ.inj e)
            simp only [hq, hq1, ↓reduceDIte, map_zero, smul_zero]
        · simp only [hp, ↓reduceDIte, map_zero, smul_zero]

def tensorSwap (A B : KComplex.{u, v} K) :
    KChainMap (tensorComplex A B) (tensorComplex B A) :=
  let swB : KChainMap (tensorBicomplex A B).transpose.tot (tensorComplex B A) :=
    { f := fun n => match n with
        | Int.ofNat m =>
          { toFun := fun (x : (tensorBicomplex A B).transpose.totObj m) p q h =>
              TensorProduct.comm K _ _ (x p q h)
            map_add' := fun (x₁ x₂ : (tensorBicomplex A B).transpose.totObj m) => by
              funext p q h; exact map_add (TensorProduct.comm K _ _) _ _
            map_smul' := fun r (x : (tensorBicomplex A B).transpose.totObj m) => by
              funext p q h; exact map_smul (TensorProduct.comm K _ _) r _ }
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat m => LinearMap.ext fun (x : (tensorBicomplex A B).transpose.totObj m) => by
            let sx : (tensorBicomplex B A).totObj m := fun p q h => TensorProduct.comm K _ _ (x p q h)
            funext p q h
            have hd : p + q = m + 1 := h.down
            cases p with
            | zero =>
              cases q with
              | zero => omega
              | succ q' =>
                change (tensorBicomplex B A).totD m sx 0 (q' + 1) h =
                  TensorProduct.comm K _ _ ((tensorBicomplex A B).transpose.totD m x 0 (q' + 1) h)
                rw [KBicomplex.totD_zero_succ (tensorBicomplex B A) m q' h sx,
                    KBicomplex.totD_zero_succ (tensorBicomplex A B).transpose m q' h x]
                change (A.dNat q').lTensor (B.obj (Int.ofNat 0)) (TensorProduct.comm K _ _ (x 0 q' ⟨by omega⟩)) =
                  TensorProduct.comm K _ _ ((A.dNat q').rTensor (B.obj (Int.ofNat 0)) (x 0 q' ⟨by omega⟩))
                generalize (x 0 q' ⟨by omega⟩ : A.obj (Int.ofNat q') ⊗[K] B.obj (Int.ofNat 0)) = v
                induction v using TensorProduct.inductionOn with
                | tmul a b => simp
                | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
            | succ p' =>
              cases q with
              | zero =>
                change (tensorBicomplex B A).totD m sx (p' + 1) 0 h =
                  TensorProduct.comm K _ _ ((tensorBicomplex A B).transpose.totD m x (p' + 1) 0 h)
                rw [KBicomplex.totD_succ_zero (tensorBicomplex B A) m p' h sx,
                    KBicomplex.totD_succ_zero (tensorBicomplex A B).transpose m p' h x]
                change (B.dNat p').rTensor (A.obj (Int.ofNat 0)) (TensorProduct.comm K _ _ (x p' 0 ⟨by omega⟩)) =
                  TensorProduct.comm K _ _ ((B.dNat p').lTensor (A.obj (Int.ofNat 0)) (x p' 0 ⟨by omega⟩))
                generalize (x p' 0 ⟨by omega⟩ : A.obj (Int.ofNat 0) ⊗[K] B.obj (Int.ofNat p')) = v
                induction v using TensorProduct.inductionOn with
                | tmul a b => simp
                | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
              | succ q' =>
                change (tensorBicomplex B A).totD m sx (p' + 1) (q' + 1) h =
                  TensorProduct.comm K _ _ ((tensorBicomplex A B).transpose.totD m x (p' + 1) (q' + 1) h)
                rw [KBicomplex.totD_succ_succ (tensorBicomplex B A) m p' q' h sx,
                    KBicomplex.totD_succ_succ (tensorBicomplex A B).transpose m p' q' h x]
                change (B.dNat p').rTensor (A.obj (Int.ofNat (q' + 1)))
                      (TensorProduct.comm K _ _ (x p' (q' + 1) ⟨by omega⟩)) +
                    (-1 : ℤ) ^ (p' + 1) • (A.dNat q').lTensor (B.obj (Int.ofNat (p' + 1)))
                      (TensorProduct.comm K _ _ (x (p' + 1) q' ⟨by omega⟩)) =
                  TensorProduct.comm K _ _
                    ((B.dNat p').lTensor (A.obj (Int.ofNat (q' + 1))) (x p' (q' + 1) ⟨by omega⟩) +
                     (-1 : ℤ) ^ (p' + 1) • (A.dNat q').rTensor (B.obj (Int.ofNat (p' + 1))) (x (p' + 1) q' ⟨by omega⟩))
                rw [map_add, map_zsmul]
                congr 1
                · generalize (x p' (q' + 1) ⟨by omega⟩ : A.obj (Int.ofNat (q' + 1)) ⊗[K] B.obj (Int.ofNat p')) = v
                  induction v using TensorProduct.inductionOn with
                  | tmul a b => simp
                  | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
                · congr 1
                  generalize (x (p' + 1) q' ⟨by omega⟩ : A.obj (Int.ofNat q') ⊗[K] B.obj (Int.ofNat (p' + 1))) = v
                  induction v using TensorProduct.inductionOn with
                  | tmul a b => simp
                  | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
        | Int.negSucc 0 => LinearMap.ext fun _ => by
            funext p q h; change (0 : _) = TensorProduct.comm K _ _ 0; exact (map_zero _).symm
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
  swB.comp (tensorBicomplex A B).totTransposeMap

lemma tensorSwap_comp_self (A B : KComplex.{u, v} K) :
    (tensorSwap B A).comp (tensorSwap A B) = KChainMap.id (tensorComplex A B) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A B).totObj m) => ?_
    funext p q h
    change TensorProduct.comm K _ _
        ((-1 : ℤ) ^ (p * q) • TensorProduct.comm K _ _ ((-1 : ℤ) ^ (q * p) • x p q h)) = x p q h
    rw [map_zsmul, map_zsmul, map_zsmul, ← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply,
        smul_smul, mul_comm p q, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]

lemma tensorSwap_natural {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) :
    (tensorSwap A₂ B₂).comp (tensorChainMap φ ψ) =
      (tensorChainMap ψ φ).comp (tensorSwap A₁ B₁) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex A₁ B₁).totObj m) => ?_
    funext p q h
    change TensorProduct.comm K _ _ ((-1 : ℤ) ^ (p * q) •
        TensorProduct.map (φ.f (Int.ofNat q)) (ψ.f (Int.ofNat p)) (x q p ⟨by have := h.down; omega⟩)) =
      TensorProduct.map (ψ.f (Int.ofNat p)) (φ.f (Int.ofNat q))
        (TensorProduct.comm K _ _ ((-1 : ℤ) ^ (p * q) • x q p ⟨by have := h.down; omega⟩))
    rw [map_zsmul, map_zsmul, map_zsmul]
    congr 1
    generalize x q p ⟨by have := h.down; omega⟩ = v
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp
    | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]

end AlgebraicKunneth

/-- Bundled chain-homotopy invariance of `tensorChainMap` on cohomology and the left 5-lemma. -/
structure KunnethTensorHomotopyBundle : Prop where
  mapH_eq_left : ∀ {K : Type u} [CommRing K] {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    {φ₁ φ₂ : KChainMap A₁ A₂} (_ : KHomotopy φ₁ φ₂) (ψ : KChainMap B₁ B₂)
    (_ : A₂.IsNatSupported) (n : ℤ),
    (tensorChainMap φ₁ ψ).mapH n = (tensorChainMap φ₂ ψ).mapH n
  mapH_eq_right : ∀ {K : Type u} [CommRing K] {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) {ψ₁ ψ₂ : KChainMap B₁ B₂} (_ : KHomotopy ψ₁ ψ₂)
    (_ : B₂.IsNatSupported) (n : ℤ),
    (tensorChainMap φ ψ₁).mapH n = (tensorChainMap φ ψ₂).mapH n
  fibMap_isQuasiIso_left : ∀ {K : Type u} [CommRing K] {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁),
    (KComplex.fibMap fA fB hsq).IsQuasiIso → fB.IsQuasiIso → fA.IsQuasiIso

end HodgeComputer.CechDeRham


