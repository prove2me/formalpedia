-- Prove2me | Definitions.hex_b2.hex_7e.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraFib
-- name    : HodgeComputerFormal_CechDeRham_KunnethAlgebraFib
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:15:10.010595+00:00
-- url     : https://prove2.me/theorems/b27e4fbf-594a-500c-a6dd-72b11ea1c00c
-- title:
--   KunnethAlgebraFib: Tensor-Fiber Compatibility Chain Map
-- statement:
--   Defines `tensorFibMapFun` and the chain map
--   `tensorFibMap : tensorComplex (KComplex.fib f) C → KComplex.fib (tensorChainMap f (id C))`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethAlgebra.lean

import Definitions.hex_5c.hex_08.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebra1

/-!
# KunnethAlgebraFib: Tensor-Fiber Compatibility Chain Map

Defines `tensorFibMapFun` and the chain map
`tensorFibMap : tensorComplex (KComplex.fib f) C → KComplex.fib (tensorChainMap f (id C))`.
-/

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section TensorFibDef

variable {K : Type u} [CommRing K]

def tensorFibMapFun {A B C : KComplex.{u, v} K} (f : KChainMap A B) (m : ℕ) :
    (tensorComplex (KComplex.fib f) C).obj (Int.ofNat m) →ₗ[K]
      (KComplex.fib (tensorChainMap f (KChainMap.id C))).obj (Int.ofNat m) :=
  let projA : ∀ p : ℕ, (KComplex.fib f).obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p) :=
    fun p => LinearMap.fst K _ _
  let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K] B.obj (Int.ofNat p') :=
    fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
      change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
  { toFun := fun (x : (tensorBicomplex (KComplex.fib f) C).totObj m) =>
      ((fun p q h => TensorProduct.map (projA p) LinearMap.id (x p q h) :
          (tensorBicomplex A C).totObj m),
       match m, x with
       | 0, _ => (tensorComplex B C).objEq (show Int.negSucc 0 = Int.ofNat 0 - 1 from rfl) PUnit.unit
       | m' + 1, x =>
         (tensorComplex B C).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
           change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)
           (fun p' q h => TensorProduct.map (projB p') LinearMap.id
             (x (p' + 1) q ⟨by have := h.down; omega⟩)))
    map_add' := fun (x₁ x₂ : (tensorBicomplex (KComplex.fib f) C).totObj m) => by
      refine Prod.ext (by funext p q h; exact map_add (TensorProduct.map (projA p) LinearMap.id) _ _) ?_
      cases m with
      | zero =>
        have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ m' =>
        let e := (tensorComplex B C).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
          change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)
        let fB : (tensorBicomplex (KComplex.fib f) C).totObj (m' + 1) → (tensorComplex B C).obj (Int.ofNat m') :=
          fun y p' q h => TensorProduct.map (projB p') LinearMap.id (y (p' + 1) q ⟨by have := h.down; omega⟩)
        change e (fB (x₁ + x₂)) = e (fB x₁) + e (fB x₂)
        rw [← map_add e]; congr 1
        funext p' q h; exact map_add (TensorProduct.map (projB p') LinearMap.id) _ _
    map_smul' := fun r (x : (tensorBicomplex (KComplex.fib f) C).totObj m) => by
      refine Prod.ext (by funext p q h; exact map_smul (TensorProduct.map (projA p) LinearMap.id) r _) ?_
      cases m with
      | zero =>
        have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ m' =>
        let e := (tensorComplex B C).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
          change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)
        let fB : (tensorBicomplex (KComplex.fib f) C).totObj (m' + 1) → (tensorComplex B C).obj (Int.ofNat m') :=
          fun y p' q h => TensorProduct.map (projB p') LinearMap.id (y (p' + 1) q ⟨by have := h.down; omega⟩)
        change e (fB (r • x)) = r • e (fB x)
        rw [← map_smul e]; congr 1
        funext p' q h; exact map_smul (TensorProduct.map (projB p') LinearMap.id) r _ }

/-- Degreewise bijective chain map `tensorComplex (fib f) C → fib (f ⊗ id_C)` for `ofNat`-supported
complexes `A, B, C`. -/
def tensorFibMap {A B C : KComplex.{u, v} K} (f : KChainMap A B)
    (hB : B.IsNatSupported) :
    KChainMap (tensorComplex (KComplex.fib f) C) (KComplex.fib (tensorChainMap f (KChainMap.id C))) where
  f n := match n with
    | Int.ofNat m => tensorFibMapFun (C := C) f m
    | Int.negSucc _ => 0
  comm n := by
    let projA : ∀ p : ℕ, (KComplex.fib f).obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p) :=
      fun p => LinearMap.fst K _ _
    let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K] B.obj (Int.ofNat p') :=
      fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
        change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
    have hprojB_d0 : ∀ z : (KComplex.fib f).obj (Int.ofNat 0),
        projB 0 ((KComplex.fib f).dNat 0 z) = f.f (Int.ofNat 0) z.1 := by
      intro z
      have hcomp : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
          B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
      have h0 : B.dEq (sub_add_cancel (Int.ofNat 0) 1) z.2 = 0 := by
        have hsub : Subsingleton (B.obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact hB 0
        have hz2 : z.2 = 0 := @Subsingleton.elim _ hsub _ _
        rw [hz2, map_zero]
      have h1 := hcomp (Int.ofNat 0) (Int.ofNat (0 + 1) - 1)
        (add_sub_cancel_right (Int.ofNat 0) 1).symm
        (show Int.ofNat (0 + 1) - 1 = Int.ofNat 0 by change (0 + 1 : ℤ) - 1 = 0; omega)
        (f.f (Int.ofNat 0) z.1 - B.dEq (sub_add_cancel (Int.ofNat 0) 1) z.2)
      exact h1.trans (by rw [h0, sub_zero])
    have hprojB_dSucc : ∀ (p' : ℕ) (z : (KComplex.fib f).obj (Int.ofNat (p' + 1))),
        projB (p' + 1) ((KComplex.fib f).dNat (p' + 1) z) =
          f.f (Int.ofNat (p' + 1)) z.1 - B.dNat p' (projB p' z) := by
      intro p' z
      have hcomp : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B.obj i),
          B.objEq h2 (B.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
      have hd : B.dEq (sub_add_cancel (Int.ofNat (p' + 1)) 1) z.2 = B.dNat p' (projB p' z) := by
        have haux : ∀ (i j : ℤ) (hij : i = j) (hik : i + 1 = j + 1) (v : B.obj i),
            B.dEq hik v = B.d j (B.objEq hij v) := by intro i j hij hik v; subst hij; rfl
        exact haux (Int.ofNat (p' + 1) - 1) (Int.ofNat p')
          (by change (p' + 1 : ℤ) - 1 = p'; omega) (sub_add_cancel (Int.ofNat (p' + 1)) 1) _
      have h1 := hcomp (Int.ofNat (p' + 1)) (Int.ofNat ((p' + 1) + 1) - 1)
        (add_sub_cancel_right (Int.ofNat (p' + 1)) 1).symm
        (show Int.ofNat ((p' + 1) + 1) - 1 = Int.ofNat (p' + 1) by change (p' + 2 : ℤ) - 1 = p' + 1; omega)
        (f.f (Int.ofNat (p' + 1)) z.1 - B.dEq (sub_add_cancel (Int.ofNat (p' + 1)) 1) z.2)
      exact h1.trans (by rw [hd])
    cases n with
    | negSucc k =>
      cases k with
      | zero =>
        refine LinearMap.ext fun _ => Prod.ext (by funext p q h; exact (map_zero _).symm) ?_
        have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ _ => exact LinearMap.ext fun _ => rfl
    | ofNat m =>
      refine LinearMap.ext fun (x : (tensorBicomplex (KComplex.fib f) C).totObj m) => ?_
      let fx1 : (tensorBicomplex A C).totObj m :=
        fun p q h => TensorProduct.map (projA p) LinearMap.id (x p q h)
      refine Prod.ext ?_ ?_
      · -- First component (A ⊗ C):
        funext p q h
        have hd : p + q = m + 1 := h.down
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            change (tensorBicomplex A C).totD m fx1 0 (q' + 1) h =
              TensorProduct.map (projA 0) LinearMap.id ((tensorBicomplex (KComplex.fib f) C).totD m x 0 (q' + 1) h)
            rw [KBicomplex.totD_zero_succ (tensorBicomplex A C) m q' h fx1,
                KBicomplex.totD_zero_succ (tensorBicomplex (KComplex.fib f) C) m q' h x]
            change (C.dNat q').lTensor (A.obj (Int.ofNat 0)) (TensorProduct.map (projA 0) LinearMap.id (x 0 q' ⟨by omega⟩)) =
              TensorProduct.map (projA 0) LinearMap.id ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat 0)) (x 0 q' ⟨by omega⟩))
            generalize x 0 q' ⟨by omega⟩ = v
            induction v using TensorProduct.inductionOn with
            | tmul a c => simp
            | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
        | succ p' =>
          cases q with
          | zero =>
            change (tensorBicomplex A C).totD m fx1 (p' + 1) 0 h =
              TensorProduct.map (projA (p' + 1)) LinearMap.id ((tensorBicomplex (KComplex.fib f) C).totD m x (p' + 1) 0 h)
            rw [KBicomplex.totD_succ_zero (tensorBicomplex A C) m p' h fx1,
                KBicomplex.totD_succ_zero (tensorBicomplex (KComplex.fib f) C) m p' h x]
            change (A.dNat p').rTensor (C.obj (Int.ofNat 0)) (TensorProduct.map (projA p') LinearMap.id (x p' 0 ⟨by omega⟩)) =
              TensorProduct.map (projA (p' + 1)) LinearMap.id (((KComplex.fib f).dNat p').rTensor (C.obj (Int.ofNat 0)) (x p' 0 ⟨by omega⟩))
            generalize x p' 0 ⟨by omega⟩ = v
            induction v using TensorProduct.inductionOn with
            | tmul a c => simp [projA]; rfl
            | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
          | succ q' =>
            change (tensorBicomplex A C).totD m fx1 (p' + 1) (q' + 1) h =
              TensorProduct.map (projA (p' + 1)) LinearMap.id
                ((tensorBicomplex (KComplex.fib f) C).totD m x (p' + 1) (q' + 1) h)
            rw [KBicomplex.totD_succ_succ (tensorBicomplex A C) m p' q' h fx1,
                KBicomplex.totD_succ_succ (tensorBicomplex (KComplex.fib f) C) m p' q' h x,
                map_add, map_zsmul]
            congr 1
            · change (A.dNat p').rTensor (C.obj (Int.ofNat (q' + 1)))
                  (TensorProduct.map (projA p') LinearMap.id (x p' (q' + 1) ⟨by omega⟩)) =
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  (((KComplex.fib f).dNat p').rTensor (C.obj (Int.ofNat (q' + 1))) (x p' (q' + 1) ⟨by omega⟩))
              generalize x p' (q' + 1) ⟨by omega⟩ = v
              induction v using TensorProduct.inductionOn with
              | tmul a c => simp [projA]; rfl
              | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
            · congr 1
              change (C.dNat q').lTensor (A.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (projA (p' + 1)) LinearMap.id (x (p' + 1) q' ⟨by omega⟩)) =
                TensorProduct.map (projA (p' + 1)) LinearMap.id
                  ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat (p' + 1))) (x (p' + 1) q' ⟨by omega⟩))
              generalize x (p' + 1) q' ⟨by omega⟩ = v
              induction v using TensorProduct.inductionOn with
              | tmul a c => simp
              | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
      · -- Second component (B ⊗ C):
        apply ((tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)).injective
        have hcomp : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex B C).obj i),
            (tensorComplex B C).objEq h2 ((tensorComplex B C).objEq h1 v) = v := by
          intro i j h1 h2 v; subst h1; rfl
        change (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (((KComplex.fib (tensorChainMap f (KChainMap.id C))).d (Int.ofNat m) (tensorFibMapFun (C := C) f m x)).2) =
          (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            ((tensorFibMapFun (C := C) f (m + 1) ((tensorComplex (KComplex.fib f) C).d (Int.ofNat m) x)).2)
        have hLHS : (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            (((KComplex.fib (tensorChainMap f (KChainMap.id C))).d (Int.ofNat m) (tensorFibMapFun (C := C) f m x)).2) =
            (tensorChainMap f (KChainMap.id C)).f (Int.ofNat m) (tensorFibMapFun (C := C) f m x).1 -
              (tensorComplex B C).dEq (sub_add_cancel (Int.ofNat m) 1) (tensorFibMapFun (C := C) f m x).2 :=
          hcomp (Int.ofNat m) (Int.ofNat m + 1 - 1) _ _ _
        have hRHS : (tensorComplex B C).objEq (add_sub_cancel_right (Int.ofNat m) 1)
            ((tensorFibMapFun (C := C) f (m + 1) ((tensorComplex (KComplex.fib f) C).d (Int.ofNat m) x)).2) =
            (fun p' q h => TensorProduct.map (projB p') LinearMap.id
              ((tensorBicomplex (KComplex.fib f) C).totD m x (p' + 1) q ⟨by have := h.down; omega⟩) :
                (tensorBicomplex B C).totObj m) :=
          hcomp (Int.ofNat m) (Int.ofNat (m + 1) - 1) _ _ _
        rw [hLHS, hRHS]
        cases m with
        | zero =>
          have hd0 : (tensorComplex B C).dEq (sub_add_cancel (Int.ofNat 0) 1) (tensorFibMapFun (C := C) f 0 x).2 = 0 := by
            have hsub : Subsingleton ((tensorComplex B C).obj (Int.ofNat 0 - 1)) := by
              have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
              rw [this]; exact inferInstanceAs (Subsingleton PUnit)
            have hz : (tensorFibMapFun (C := C) f 0 x).2 = 0 := @Subsingleton.elim _ hsub _ _
            rw [hz, map_zero]
          rw [hd0, sub_zero]
          funext p' q h
          have hpq : p' + q = 0 := h.down
          have hp : p' = 0 := by omega
          have hq : q = 0 := by omega
          subst hp; subst hq
          change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
              (TensorProduct.map (projA 0) LinearMap.id (x 0 0 h)) =
            TensorProduct.map (projB 0) LinearMap.id
              ((tensorBicomplex (KComplex.fib f) C).totD 0 x 1 0 ⟨rfl⟩)
          rw [KBicomplex.totD_succ_zero (tensorBicomplex (KComplex.fib f) C) 0 0]
          change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
              (TensorProduct.map (projA 0) LinearMap.id (x 0 0 h)) =
            TensorProduct.map (projB 0) LinearMap.id
              (((KComplex.fib f).dNat 0).rTensor (C.obj (Int.ofNat 0)) (x 0 0 h))
          generalize x 0 0 h = v
          induction v using TensorProduct.inductionOn with
          | tmul z c =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul, hprojB_d0]
            rfl
          | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
        | succ m' =>
          let gx : (tensorBicomplex B C).totObj m' :=
            fun p' q h => TensorProduct.map (projB p') LinearMap.id (x (p' + 1) q ⟨by have := h.down; omega⟩)
          have hd_m : (tensorComplex B C).dEq (sub_add_cancel (Int.ofNat (m' + 1)) 1) (tensorFibMapFun (C := C) f (m' + 1) x).2 =
              (tensorBicomplex B C).totD m' gx := by
            have haux : ∀ (i j : ℤ) (hij : i = j) (h1 : j + 1 = Int.ofNat (m' + 1))
                (h2 : i + 1 = Int.ofNat (m' + 1)) (v : (tensorComplex B C).obj i),
                (tensorComplex B C).dEq h1 ((tensorComplex B C).objEq hij v) =
                  (tensorComplex B C).dEq h2 v := by intro i j hij h1 h2 v; subst hij; rfl
            exact haux (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ rfl _
          rw [hd_m]
          funext p' q h
          have hd : p' + q = m' + 1 := h.down
          have hV_id : ∀ (a : ℕ) (b : ℕ) (v : (KComplex.fib f).obj (Int.ofNat (a + 1)) ⊗[K] C.obj (Int.ofNat b)),
              (C.dNat b).lTensor (B.obj (Int.ofNat a)) (TensorProduct.map (projB a) LinearMap.id v) =
                TensorProduct.map (projB a) LinearMap.id
                  ((C.dNat b).lTensor ((KComplex.fib f).obj (Int.ofNat (a + 1))) v) := by
            intro a b v
            induction v using TensorProduct.inductionOn with
            | tmul z c => simp
            | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
          cases p' with
          | zero =>
            cases q with
            | zero => omega
            | succ q' =>
              change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
                  (TensorProduct.map (projA 0) LinearMap.id (x 0 (q' + 1) h)) -
                  ((tensorBicomplex B C).totD m' gx 0 (q' + 1) h :
                    B.obj (Int.ofNat 0) ⊗[K] C.obj (Int.ofNat (q' + 1))) =
                TensorProduct.map (projB 0) LinearMap.id
                  ((tensorBicomplex (KComplex.fib f) C).totD (m' + 1) x 1 (q' + 1) ⟨by omega⟩)
              rw [KBicomplex.totD_zero_succ (tensorBicomplex B C) m' q' h gx,
                  KBicomplex.totD_succ_succ (tensorBicomplex (KComplex.fib f) C) (m' + 1) 0 q' ⟨by omega⟩ x,
                  map_add, map_zsmul, pow_one, neg_one_zsmul]
              have hV0 := hV_id 0 q' (x 1 q' ⟨by omega⟩)
              change TensorProduct.map (f.f (Int.ofNat 0)) LinearMap.id
                  (TensorProduct.map (projA 0) LinearMap.id (x 0 (q' + 1) h)) -
                  (C.dNat q').lTensor (B.obj (Int.ofNat 0))
                    (TensorProduct.map (projB 0) LinearMap.id (x 1 q' ⟨by omega⟩)) =
                TensorProduct.map (projB 0) LinearMap.id
                  (((KComplex.fib f).dNat 0).rTensor (C.obj (Int.ofNat (q' + 1))) (x 0 (q' + 1) h)) +
                -(TensorProduct.map (projB 0) LinearMap.id
                  ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat 1)) (x 1 q' ⟨by omega⟩)))
              rw [← hV0, sub_eq_add_neg]
              congr 1
              generalize x 0 (q' + 1) h = v
              induction v using TensorProduct.inductionOn with
              | tmul z c =>
                simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul, hprojB_d0]
                rfl
              | add v₁ v₂ h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
          | succ p'' =>
            cases q with
            | zero =>
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) 0 h)) -
                  ((tensorBicomplex B C).totD m' gx (p'' + 1) 0 h :
                    B.obj (Int.ofNat (p'' + 1)) ⊗[K] C.obj (Int.ofNat 0)) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  ((tensorBicomplex (KComplex.fib f) C).totD (m' + 1) x (p'' + 2) 0 ⟨by omega⟩)
              rw [KBicomplex.totD_succ_zero (tensorBicomplex B C) m' p'' h gx,
                  KBicomplex.totD_succ_zero (tensorBicomplex (KComplex.fib f) C) (m' + 1) (p'' + 1) ⟨by omega⟩ x]
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) 0 h)) -
                  (B.dNat p'').rTensor (C.obj (Int.ofNat 0))
                    (TensorProduct.map (projB p'') LinearMap.id (x (p'' + 1) 0 h)) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  (((KComplex.fib f).dNat (p'' + 1)).rTensor (C.obj (Int.ofNat 0)) (x (p'' + 1) 0 h))
              generalize x (p'' + 1) 0 h = v
              induction v using TensorProduct.inductionOn with
              | tmul z c =>
                simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
                  hprojB_dSucc, TensorProduct.sub_tmul]
                rfl
              | add v₁ v₂ h1 h2 =>
                simp only [map_add]
                rw [← sub_add_sub_comm, h1, h2]
            | succ q' =>
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) (q' + 1) h)) -
                  ((tensorBicomplex B C).totD m' gx (p'' + 1) (q' + 1) h :
                    B.obj (Int.ofNat (p'' + 1)) ⊗[K] C.obj (Int.ofNat (q' + 1))) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  ((tensorBicomplex (KComplex.fib f) C).totD (m' + 1) x (p'' + 2) (q' + 1) ⟨by omega⟩)
              rw [KBicomplex.totD_succ_succ (tensorBicomplex B C) m' p'' q' h gx,
                  KBicomplex.totD_succ_succ (tensorBicomplex (KComplex.fib f) C) (m' + 1) (p'' + 1) q' ⟨by omega⟩ x,
                  map_add, map_zsmul]
              have hVp := hV_id (p'' + 1) q' (x (p'' + 2) q' ⟨by omega⟩)
              change TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                  (TensorProduct.map (projA (p'' + 1)) LinearMap.id (x (p'' + 1) (q' + 1) h)) -
                  ((B.dNat p'').rTensor (C.obj (Int.ofNat (q' + 1)))
                      (TensorProduct.map (projB p'') LinearMap.id (x (p'' + 1) (q' + 1) h)) +
                    (-1 : ℤ) ^ (p'' + 1) •
                      ((C.dNat q').lTensor (B.obj (Int.ofNat (p'' + 1)))
                        (TensorProduct.map (projB (p'' + 1)) LinearMap.id (x (p'' + 2) q' ⟨by omega⟩)))) =
                TensorProduct.map (projB (p'' + 1)) LinearMap.id
                  (((KComplex.fib f).dNat (p'' + 1)).rTensor (C.obj (Int.ofNat (q' + 1)))
                    (x (p'' + 1) (q' + 1) h)) +
                (-1 : ℤ) ^ (p'' + 2) •
                  (TensorProduct.map (projB (p'' + 1)) LinearMap.id
                    ((C.dNat q').lTensor ((KComplex.fib f).obj (Int.ofNat (p'' + 2)))
                      (x (p'' + 2) q' ⟨by omega⟩)))
              rw [← hVp]
              have hpart1 : ∀ (v : (KComplex.fib f).obj (Int.ofNat (p'' + 1)) ⊗[K] C.obj (Int.ofNat (q' + 1))),
                  TensorProduct.map (f.f (Int.ofNat (p'' + 1))) LinearMap.id
                    (TensorProduct.map (projA (p'' + 1)) LinearMap.id v) -
                  (B.dNat p'').rTensor (C.obj (Int.ofNat (q' + 1)))
                    (TensorProduct.map (projB p'') LinearMap.id v) =
                  TensorProduct.map (projB (p'' + 1)) LinearMap.id
                    (((KComplex.fib f).dNat (p'' + 1)).rTensor (C.obj (Int.ofNat (q' + 1))) v) := by
                intro v
                induction v using TensorProduct.inductionOn with
                | tmul z c =>
                  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
                    hprojB_dSucc, TensorProduct.sub_tmul]
                  rfl
                | add v₁ v₂ h1 h2 =>
                  simp only [map_add]
                  rw [← sub_add_sub_comm, h1, h2]
              have hsign : -((-1 : ℤ) ^ (p'' + 1) •
                  ((C.dNat q').lTensor (B.obj (Int.ofNat (p'' + 1)))
                    (TensorProduct.map (projB (p'' + 1)) LinearMap.id (x (p'' + 2) q' ⟨by omega⟩)))) =
                  (-1 : ℤ) ^ (p'' + 2) •
                    ((C.dNat q').lTensor (B.obj (Int.ofNat (p'' + 1)))
                      (TensorProduct.map (projB (p'' + 1)) LinearMap.id (x (p'' + 2) q' ⟨by omega⟩))) := by
                rw [pow_succ (-1 : ℤ) (p'' + 1), mul_neg_one, neg_smul]
              rw [sub_add_eq_sub_sub, hpart1, sub_eq_add_neg, hsign]

end TensorFibDef

end HodgeComputer.CechDeRham


