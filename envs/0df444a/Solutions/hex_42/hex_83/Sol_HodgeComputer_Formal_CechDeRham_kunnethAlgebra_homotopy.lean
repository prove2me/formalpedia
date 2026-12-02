-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethAlgebra_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:15:27.076972+00:00
-- url     : https://prove2.me/submissions/ea67931e-1c6d-4978-bbbf-e2b4ed306fd3

import Definitions.hex_5c.hex_08.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebra1

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section TensorHomotopyProof

variable {K : Type u} [CommRing K]

def tensorHomotopyLeft {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    {φ₁ φ₂ : KChainMap A₁ A₂} (H : KHomotopy φ₁ φ₂) (ψ : KChainMap B₁ B₂)
    (hA₂ : A₂.IsNatSupported) :
    KHomotopy (tensorChainMap φ₁ ψ) (tensorChainMap φ₂ ψ) := by
  let hNat : ∀ (p : ℕ), A₁.obj (Int.ofNat (p + 1)) →ₗ[K] A₂.obj (Int.ofNat p) := fun p =>
    (A₂.objEq (show Int.ofNat (p + 1) - 1 = Int.ofNat p by change (p + 1 : ℤ) - 1 = p; omega)).toLinearMap.comp
      (H.h (Int.ofNat (p + 1)))
  have hH_zero : ∀ a : A₁.obj (Int.ofNat 0),
      φ₁.f (Int.ofNat 0) a - φ₂.f (Int.ofNat 0) a = hNat 0 (A₁.dNat 0 a) := by
    intro a
    have heq := H.eq (Int.ofNat 0) a
    have hsub0 : Subsingleton (A₂.obj (Int.ofNat 0 - 1)) := by
      have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
      rw [this]; exact hA₂ 0
    have h0 : H.h (Int.ofNat 0) a = 0 := @Subsingleton.elim _ hsub0 _ _
    rw [h0, map_zero, zero_add] at heq
    exact heq
  have hH_succ : ∀ (p : ℕ) (a : A₁.obj (Int.ofNat (p + 1))),
      φ₁.f (Int.ofNat (p + 1)) a - φ₂.f (Int.ofNat (p + 1)) a =
        A₂.dNat p (hNat p a) + hNat (p + 1) (A₁.dNat (p + 1) a) := by
    intro p a
    have heq := H.eq (Int.ofNat (p + 1)) a
    have hd : A₂.dEq (sub_add_cancel (Int.ofNat (p + 1)) 1) (H.h (Int.ofNat (p + 1)) a) =
        A₂.dNat p (hNat p a) := by
      have haux : ∀ (i j : ℤ) (hij : i = j) (hik : i + 1 = j + 1) (z : A₂.obj i),
          A₂.dEq hik z = A₂.d j (A₂.objEq hij z) := by
        intro i j hij hik z; subst hij; rfl
      exact haux (Int.ofNat (p + 1) - 1) (Int.ofNat p)
        (by change (p + 1 : ℤ) - 1 = p; omega) (sub_add_cancel (Int.ofNat (p + 1)) 1) _
    rw [hd] at heq
    exact heq
  let hMap : ∀ n : ℤ, (tensorComplex A₁ B₁).obj n →ₗ[K] (tensorComplex A₂ B₂).obj (n - 1) := fun n =>
    match n with
    | Int.ofNat 0 => 0
    | Int.ofNat (m' + 1) =>
      ((tensorComplex A₂ B₂).objEq (show Int.ofNat m' = Int.ofNat (m' + 1) - 1 by
        change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega)).toLinearMap.comp
      ({ toFun := fun x p q h =>
           TensorProduct.map (hNat p) (ψ.f (Int.ofNat q)) (x (p + 1) q ⟨by have := h.down; omega⟩)
         map_add' := fun x₁ x₂ => by
           funext p q h; exact map_add (TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))) _ _
         map_smul' := fun r x => by
           funext p q h; exact map_smul (TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))) r _ } :
         (tensorBicomplex A₁ B₁).totObj (m' + 1) →ₗ[K] (tensorBicomplex A₂ B₂).totObj m')
    | Int.negSucc _ => 0
  refine ⟨hMap, fun n x => ?_⟩
  cases n with
  | negSucc k =>
    have hsub : Subsingleton ((tensorComplex A₂ B₂).obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    exact @Subsingleton.elim _ hsub _ _
  | ofNat m =>
    have hobj_succ : ∀ (z : (tensorBicomplex A₂ B₂).totObj m),
        (tensorComplex A₂ B₂).objEq (add_sub_cancel_right (Int.ofNat m) 1)
          ((tensorComplex A₂ B₂).objEq (show Int.ofNat m = Int.ofNat (m + 1) - 1 by
            change (m : ℤ) = (m + 1 : ℤ) - 1; omega) z) = z := by
      intro z
      have haux : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : (tensorComplex A₂ B₂).obj i),
          (tensorComplex A₂ B₂).objEq h2 ((tensorComplex A₂ B₂).objEq h1 v) = v := by
        intro i j h1 h2 v; subst h1; rfl
      exact haux (Int.ofNat m) (Int.ofNat (m + 1) - 1) _ _ z
    let x0 : (tensorBicomplex A₁ B₁).totObj m := x
    have hR : (tensorComplex A₂ B₂).objEq (add_sub_cancel_right (Int.ofNat m) 1)
        (hMap (Int.ofNat m + 1) ((tensorComplex A₁ B₁).d (Int.ofNat m) x)) =
        (fun p q h => TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))
          ((tensorBicomplex A₁ B₁).totD m x0 (p + 1) q ⟨by have := h.down; omega⟩) :
            (tensorBicomplex A₂ B₂).totObj m) :=
      hobj_succ _
    rw [hR]
    cases m with
    | zero =>
      have hd0 : (tensorComplex A₂ B₂).dEq (sub_add_cancel (Int.ofNat 0) 1) (hMap (Int.ofNat 0) x) = 0 := rfl
      rw [hd0]
      funext p q h
      have hpq : p + q = 0 := h.down
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) -
          TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) =
        0 + TensorProduct.map (hNat 0) (ψ.f (Int.ofNat 0))
          ((tensorBicomplex A₁ B₁).totD 0 x0 1 0 ⟨rfl⟩)
      rw [zero_add, KBicomplex.totD_succ_zero (tensorBicomplex A₁ B₁) 0 0]
      change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) -
          TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat 0)) (x0 0 0 h) =
        TensorProduct.map (hNat 0) (ψ.f (Int.ofNat 0))
          ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat 0)) (x0 0 0 h))
      generalize x0 0 0 h = v
      induction v using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul, hH_zero]
      | add v₁ v₂ h1 h2 =>
        rw [map_add, map_add, map_add, map_add, ← sub_add_sub_comm, h1, h2]
    | succ m' =>
      let hx0 : (tensorBicomplex A₂ B₂).totObj m' :=
        fun p q h => TensorProduct.map (hNat p) (ψ.f (Int.ofNat q))
          (x0 (p + 1) q ⟨by have := h.down; omega⟩)
      have hL : (tensorComplex A₂ B₂).dEq (sub_add_cancel (Int.ofNat (m' + 1)) 1)
          (hMap (Int.ofNat (m' + 1)) x) =
          (tensorBicomplex A₂ B₂).totD m' hx0 := by
        have haux : ∀ (i j : ℤ) (hij : i = j) (h1 : j + 1 = Int.ofNat (m' + 1))
            (h2 : i + 1 = Int.ofNat (m' + 1)) (v : (tensorComplex A₂ B₂).obj i),
            (tensorComplex A₂ B₂).dEq h1 ((tensorComplex A₂ B₂).objEq hij v) =
              (tensorComplex A₂ B₂).dEq h2 v := by
          intro i j hij h1 h2 v; subst hij; rfl
        exact haux (Int.ofNat m') (Int.ofNat (m' + 1) - 1) _ _ rfl _
      rw [hL]
      funext p q h
      have hd : p + q = m' + 1 := h.down
      have hVcomm : ∀ (p' q' : ℕ) (v : A₁.obj (Int.ofNat (p' + 1)) ⊗[K] B₁.obj (Int.ofNat q')),
          (B₂.dNat q').lTensor (A₂.obj (Int.ofNat p'))
            (TensorProduct.map (hNat p') (ψ.f (Int.ofNat q')) v) =
          TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1)))
            ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat (p' + 1))) v) := by
        intro p' q' v
        induction v using TensorProduct.inductionOn with
        | tmul a b => simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, ψ.comm_dNat]
        | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          have htotA : ((tensorBicomplex A₂ B₂).totD m' hx0 0 (q' + 1) h :
              A₂.obj (Int.ofNat 0) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) =
            (B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0)) (hx0 0 q' ⟨by omega⟩) :=
            KBicomplex.totD_zero_succ (tensorBicomplex A₂ B₂) m' q' h hx0
          have htotB : ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 1 (q' + 1) ⟨by omega⟩ :
              A₁.obj (Int.ofNat 1) ⊗[K] B₁.obj (Int.ofNat (q' + 1))) =
            (A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) +
            (-1 : ℤ) ^ (1 : ℕ) • (B₁.dNat q').lTensor (A₁.obj (Int.ofNat 1)) (x0 1 q' ⟨by omega⟩) :=
            KBicomplex.totD_succ_succ (tensorBicomplex A₁ B₁) (m' + 1) 0 q' ⟨by omega⟩ x0
          change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) =
            ((tensorBicomplex A₂ B₂).totD m' hx0 0 (q' + 1) h :
              A₂.obj (Int.ofNat 0) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) +
            TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
              ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 1 (q' + 1) ⟨by omega⟩)
          rw [htotA, htotB, map_add, map_zsmul, pow_one, neg_one_zsmul]
          have hV0 := hVcomm 0 q' (x0 1 q' ⟨by omega⟩)
          change TensorProduct.map (φ₁.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat 0)) (ψ.f (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h) =
            (B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0))
              (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat q')) (x0 1 q' ⟨by omega⟩)) +
            (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
                ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h)) +
              -(TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
                ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat 1)) (x0 1 q' ⟨by omega⟩))))
          rw [← hV0]
          have hcancel : (B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0))
              (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat q')) (x0 1 q' ⟨by omega⟩)) +
            (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
                ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h)) +
             -((B₂.dNat q').lTensor (A₂.obj (Int.ofNat 0))
                (TensorProduct.map (hNat 0) (ψ.f (Int.ofNat q')) (x0 1 q' ⟨by omega⟩)))) =
            TensorProduct.map (hNat 0) (ψ.f (Int.ofNat (q' + 1)))
              ((A₁.dNat 0).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 0 (q' + 1) h)) := by abel
          rw [hcancel]
          generalize x0 0 (q' + 1) h = v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul, hH_zero]
          | add v₁ v₂ h1 h2 =>
            rw [map_add, map_add, map_add, map_add, ← sub_add_sub_comm, h1, h2]
      | succ p' =>
        cases q with
        | zero =>
          have htotA : ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) 0 h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat 0)) =
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat 0)) (hx0 p' 0 ⟨by omega⟩) :=
            KBicomplex.totD_succ_zero (tensorBicomplex A₂ B₂) m' p' h hx0
          have htotB : ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) 0 ⟨by omega⟩ :
              A₁.obj (Int.ofNat (p' + 2)) ⊗[K] B₁.obj (Int.ofNat 0)) =
            (A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat 0)) (x0 (p' + 1) 0 h) :=
            KBicomplex.totD_succ_zero (tensorBicomplex A₁ B₁) (m' + 1) (p' + 1) ⟨by omega⟩ x0
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) =
            ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) 0 h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat 0)) +
            TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat 0))
              ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) 0 ⟨by omega⟩)
          rw [htotA, htotB]
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h) =
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat 0))
              (TensorProduct.map (hNat p') (ψ.f (Int.ofNat 0)) (x0 (p' + 1) 0 h)) +
            TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat 0))
              ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat 0)) (x0 (p' + 1) 0 h))
          generalize x0 (p' + 1) 0 h = v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul,
              ← TensorProduct.add_tmul, hH_succ]
          | add v₁ v₂ h1 h2 =>
            simp only [map_add]
            rw [← sub_add_sub_comm, h1, h2]; abel
        | succ q' =>
          have htotA : ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) (q' + 1) h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) =
            (A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1))) (hx0 p' (q' + 1) ⟨by omega⟩) +
            (-1 : ℤ) ^ (p' + 1) • (B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1))) (hx0 (p' + 1) q' ⟨by omega⟩) :=
            KBicomplex.totD_succ_succ (tensorBicomplex A₂ B₂) m' p' q' h hx0
          have htotB : ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) (q' + 1) ⟨by omega⟩ :
              A₁.obj (Int.ofNat (p' + 2)) ⊗[K] B₁.obj (Int.ofNat (q' + 1))) =
            (A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) +
            (-1 : ℤ) ^ (p' + 2) • (B₁.dNat q').lTensor (A₁.obj (Int.ofNat (p' + 2))) (x0 (p' + 2) q' ⟨by omega⟩) :=
            KBicomplex.totD_succ_succ (tensorBicomplex A₁ B₁) (m' + 1) (p' + 1) q' ⟨by omega⟩ x0
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) =
            ((tensorBicomplex A₂ B₂).totD m' hx0 (p' + 1) (q' + 1) h :
              A₂.obj (Int.ofNat (p' + 1)) ⊗[K] B₂.obj (Int.ofNat (q' + 1))) +
            TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
              ((tensorBicomplex A₁ B₁).totD (m' + 1) x0 (p' + 2) (q' + 1) ⟨by omega⟩)
          rw [htotA, htotB, map_add, map_zsmul]
          have hVp := hVcomm (p' + 1) q' (x0 (p' + 2) q' ⟨by omega⟩)
          change TensorProduct.map (φ₁.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) -
              TensorProduct.map (φ₂.f (Int.ofNat (p' + 1))) (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h) =
            ((A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
              (-1 : ℤ) ^ (p' + 1) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩)))) +
              (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                  ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
               (-1 : ℤ) ^ (p' + 2) •
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                    ((B₁.dNat q').lTensor (A₁.obj (Int.ofNat (p' + 2))) (x0 (p' + 2) q' ⟨by omega⟩))))
          rw [← hVp]
          have hsign : (-1 : ℤ) ^ (p' + 1) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩))) +
              (-1 : ℤ) ^ (p' + 2) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩))) = 0 := by
            rw [← add_zsmul, pow_succ (-1 : ℤ) (p' + 1), mul_neg_one, add_neg_cancel, zero_zsmul]
          have hrearr : ((A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
              (-1 : ℤ) ^ (p' + 1) •
                ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                  (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩)))) +
              (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                  ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
               (-1 : ℤ) ^ (p' + 2) •
                  ((B₂.dNat q').lTensor (A₂.obj (Int.ofNat (p' + 1)))
                    (TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat q')) (x0 (p' + 2) q' ⟨by omega⟩)))) =
              (A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
              TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) := by
            calc _ = ((A₂.dNat p').rTensor (B₂.obj (Int.ofNat (q' + 1)))
                  (TensorProduct.map (hNat p') (ψ.f (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h)) +
                TensorProduct.map (hNat (p' + 1)) (ψ.f (Int.ofNat (q' + 1)))
                  ((A₁.dNat (p' + 1)).rTensor (B₁.obj (Int.ofNat (q' + 1))) (x0 (p' + 1) (q' + 1) h))) +
                ((-1 : ℤ) ^ (p' + 1) • _ + (-1 : ℤ) ^ (p' + 2) • _) := by abel
              _ = _ := by rw [hsign, add_zero]
          rw [hrearr]
          generalize x0 (p' + 1) (q' + 1) h = v
          induction v using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul,
              ← TensorProduct.add_tmul, hH_succ]
          | add v₁ v₂ h1 h2 =>
            simp only [map_add]
            rw [← sub_add_sub_comm, h1, h2]; abel

lemma tensorChainMap_mapH_eq_right {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (φ : KChainMap A₁ A₂) {ψ₁ ψ₂ : KChainMap B₁ B₂} (H : KHomotopy ψ₁ ψ₂)
    (hB₂ : B₂.IsNatSupported) (n : ℤ) :
    (tensorChainMap φ ψ₁).mapH n = (tensorChainMap φ ψ₂).mapH n := by
  have hL := (tensorHomotopyLeft H φ hB₂).mapH_eq n
  have h1 := congrArg (fun f => KChainMap.mapH f n) (tensorSwap_natural φ ψ₁)
  have h2 := congrArg (fun f => KChainMap.mapH f n) (tensorSwap_natural φ ψ₂)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h1 h2
  refine LinearMap.ext fun z => ?_
  have hsw_inj : Function.Injective ((tensorSwap A₂ B₂).mapH n) :=
    Function.LeftInverse.injective (g := (tensorSwap B₂ A₂).mapH n) fun w => by
      have := LinearMap.congr_fun (KChainMap.mapH_comp (tensorSwap B₂ A₂) (tensorSwap A₂ B₂) n).symm w
      rw [tensorSwap_comp_self, KChainMap.mapH_id] at this
      exact this
  apply hsw_inj
  have e1 := LinearMap.congr_fun h1 z
  have e2 := LinearMap.congr_fun h2 z
  simp only [LinearMap.comp_apply] at e1 e2
  rw [e1, e2, hL]

theorem fibMap_isQuasiIso_left {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁)
    (hFib : (KComplex.fibMap fA fB hsq).IsQuasiIso) (hfB : fB.IsQuasiIso) :
    fA.IsQuasiIso := by
  intro n
  have hsqH : ∀ k, (φ₂.mapH k).comp (fA.mapH k) = (fB.mapH k).comp (φ₁.mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, hsq, KChainMap.mapH_comp]
  have hprojH : ∀ k, ((KComplex.fibProj φ₂).mapH k).comp ((KComplex.fibMap fA fB hsq).mapH k) =
      (fA.mapH k).comp ((KComplex.fibProj φ₁).mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, KComplex.fibMap_proj, KChainMap.mapH_comp]
  constructor
  · intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set a := x₁ - x₂
    have hφa2 : fB.mapH n (φ₁.mapH n a) = 0 := by
      have := LinearMap.congr_fun (hsqH n) a
      simp only [LinearMap.comp_apply] at this
      rw [← this, hEq, map_zero]
    have hφa1 : φ₁.mapH n a = 0 := (hfB n).1 (by simpa using hφa2)
    obtain ⟨z₁, hz₁⟩ := (KComplex.fib_exact_at_A φ₁ n a).mp hφa1
    have hproj2 : (KComplex.fibProj φ₂).mapH n ((KComplex.fibMap fA fB hsq).mapH n z₁) = 0 := by
      have := LinearMap.congr_fun (hprojH n) z₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hz₁, hEq]
    obtain ⟨b₂, hb₂⟩ := (KComplex.fib_exact_at_fib φ₂ n _).mp hproj2
    obtain ⟨b₁, hb₁⟩ := (hfB (n - 1)).2 b₂
    have hEqz : (KComplex.fibMap fA fB hsq).mapH n z₁ =
        (KComplex.fibMap fA fB hsq).mapH n (KComplex.fibConnecting φ₁ n b₁) := by
      have := LinearMap.congr_fun (KComplex.fibMap_connecting fA fB hsq n) b₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hb₁, hb₂]
    have hz_eq : z₁ = KComplex.fibConnecting φ₁ n b₁ := (hFib n).1 hEqz
    rw [← hz₁, hz_eq]
    exact (KComplex.fib_exact_at_fib φ₁ n _).mpr ⟨b₁, rfl⟩
  · intro a₂
    obtain ⟨b₁, hb₁⟩ := (hfB n).2 (φ₂.mapH n a₂)
    have hconn2 : (KComplex.fibMap fA fB hsq).mapH (n + 1) (KComplex.fibConnecting φ₁ (n + 1)
        (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁)) = 0 := by
      have h1 := LinearMap.congr_fun (KComplex.fibMap_connecting fA fB hsq (n + 1))
        (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁)
      simp only [LinearMap.comp_apply] at h1
      rw [h1]
      have hcomm : fB.mapH (n + 1 - 1) (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁) =
          B₂.H_equiv (add_sub_cancel_right n 1).symm (fB.mapH n b₁) := by
        have haux : ∀ (i j : ℤ) (hij : i = j) (v : B₁.H i),
            fB.mapH j (B₁.H_equiv hij v) = B₂.H_equiv hij (fB.mapH i v) := by
          intro i j hij v; subst hij; rfl
        exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm b₁
      rw [hcomm, hb₁]
      refine (KComplex.fib_exact_at_B φ₂ (n + 1) _).mpr ⟨A₂.H_equiv (add_sub_cancel_right n 1).symm a₂, ?_⟩
      have haux : ∀ (i j : ℤ) (hij : i = j) (v : A₂.H i),
          φ₂.mapH j (A₂.H_equiv hij v) = B₂.H_equiv hij (φ₂.mapH i v) := by
        intro i j hij v; subst hij; rfl
      exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm a₂
    have hconn1 : KComplex.fibConnecting φ₁ (n + 1) (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁) = 0 :=
      (hFib (n + 1)).1 (by simpa using hconn2)
    obtain ⟨a₁', ha₁'⟩ := (KComplex.fib_exact_at_B φ₁ (n + 1) _).mp hconn1
    let a₁ : A₁.H n := A₁.H_equiv (add_sub_cancel_right n 1) a₁'
    have hφa₁ : φ₁.mapH n a₁ = b₁ := by
      have haux : ∀ (i j : ℤ) (hij : i = j) (v : A₁.H i),
          φ₁.mapH j (A₁.H_equiv hij v) = B₁.H_equiv hij (φ₁.mapH i v) := by
        intro i j hij v; subst hij; rfl
      have h1 := haux (n + 1 - 1) n (add_sub_cancel_right n 1) a₁'
      rw [ha₁'] at h1
      have h2 : B₁.H_equiv (add_sub_cancel_right n 1) (B₁.H_equiv (add_sub_cancel_right n 1).symm b₁) = b₁ := by
        have haux2 : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : B₁.H i),
            B₁.H_equiv h2 (B₁.H_equiv h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
        exact haux2 n (n + 1 - 1) _ _ b₁
      exact h1.trans h2
    have hdiff_φ : φ₂.mapH n (a₂ - fA.mapH n a₁) = 0 := by
      rw [map_sub]
      have := LinearMap.congr_fun (hsqH n) a₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hφa₁, hb₁, sub_self]
    obtain ⟨z₂, hz₂⟩ := (KComplex.fib_exact_at_A φ₂ n _).mp hdiff_φ
    obtain ⟨z₁, hz₁⟩ := (hFib n).2 z₂
    refine ⟨a₁ + (KComplex.fibProj φ₁).mapH n z₁, ?_⟩
    rw [map_add]
    have := LinearMap.congr_fun (hprojH n) z₁
    simp only [LinearMap.comp_apply] at this
    rw [← this, hz₁, hz₂, add_sub_cancel]

end TensorHomotopyProof

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.KunnethTensorHomotopyBundle.{u, v} where
  mapH_eq_left := fun {_} _ {_ _ _ _ _ _} H ψ hA₂ n =>
    (HodgeComputer.CechDeRham.tensorHomotopyLeft.{u, v} H ψ hA₂).mapH_eq n
  mapH_eq_right := fun {_} _ {_ _ _ _} φ {_ _} H hB₂ n =>
    HodgeComputer.CechDeRham.tensorChainMap_mapH_eq_right.{u, v} φ H hB₂ n
  fibMap_isQuasiIso_left := @HodgeComputer.CechDeRham.fibMap_isQuasiIso_left.{u, v}
