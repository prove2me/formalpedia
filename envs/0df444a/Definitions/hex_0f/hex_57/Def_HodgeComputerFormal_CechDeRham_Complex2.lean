-- Prove2me | Definitions.hex_0f.hex_57.Def_HodgeComputerFormal_CechDeRham_Complex2
-- name    : HodgeComputerFormal_CechDeRham_Complex2
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:04:41.938416+00:00
-- url     : https://prove2.me/theorems/0f573d88-8b09-5c54-a12a-d1419aa1df14
-- title:
--   HodgeComputer definitions: CechDeRham Complex2
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_Complex2` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Complex.lean

import Definitions.hex_e5.hex_d2.Def_HodgeComputerFormal_CechDeRham_Complex1
import Theorems.hex_59.hex_66.Thm_HodgeComputer_Formal_CechDeRham_complex_doubleCech_laws

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section DoubleCechDefs

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- The double-Čech–de Rham bicomplex `E(U, V) : KBicomplex K`. -/
def doubleCechBicomplex (U V : FinAffineCover X) : KBicomplex.{u, u} K where
  obj r b := doubleCechObj sX U V r b
  dH r b := doubleCechDH sX U V r b
  dV r b := doubleCechDV sX U V r b
  dH_dH r b := HodgeComputer.Formal.CechDeRham.complex_doubleCech_laws.{u}.dH_dH sX U V r b
  dV_dV r b := HodgeComputer.Formal.CechDeRham.complex_doubleCech_laws.{u}.dV_dV sX U V r b
  comm r b := HodgeComputer.Formal.CechDeRham.complex_doubleCech_laws.{u}.comm sX U V r b

/-- Augmentation `C(U) → Tot(E(U, V))` placing `C(U)` in column `b = 0`. -/
def doubleCechAugLin (U V : FinAffineCover X) (r : ℕ) :
    (cechDeRhamBicomplex sX U).totObj r →ₗ[K] (doubleCechBicomplex sX U V).obj r 0 where
  toFun c p a h α _ := deRhamSecRes sX inf_le_left p (c p a h α)
  map_add' _ _ := by funext p a h α β; exact map_add _ _ _
  map_smul' k c := by
    funext p a h α β; exact map_smul (deRhamSecRes sX inf_le_left p) k (c p a h α)

/-- Canonical chain map `C(U) → Tot(E(U, V))`. -/
def doubleCechIncl (U V : FinAffineCover X) :
    KChainMap (cechDeRhamComplex sX U) (doubleCechBicomplex sX U V).tot :=
  (doubleCechBicomplex sX U V).augToTot
    (fun r => (cechDeRhamBicomplex sX U).totObj r)
    (fun r => (cechDeRhamBicomplex sX U).totD r)
    (fun r => (cechDeRhamBicomplex sX U).totD_comp_totD r)
    (doubleCechAugLin sX U V)
    (fun r => by
      refine LinearMap.ext fun c => ?_
      funext p a h α β
      cases p with
      | zero =>
        cases a with
        | zero =>
          change (0 : deRhamSec sX (U.inter α ⊓ V.inter β) 0) =
            deRhamSecRes sX inf_le_left 0 ((0 : deRhamSec sX (U.inter α) 0) + 0)
          rw [add_zero, map_zero]
        | succ a' =>
          have h' : 0 + a' = r := by have := h.down; omega
          change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
                (deRhamSecRes sX inf_le_left 0 (c 0 a' ⟨h'⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left 0
              ((cechDeRhamBicomplex sX U).totD r c 0 (a' + 1) h α)
          rw [KBicomplex.totD_zero_succ]
          change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
                (deRhamSecRes sX inf_le_left 0 (c 0 a' ⟨h'⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left 0 (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face U.open_ α i) 0 (c 0 a' ⟨h'⟩ (α ∘ i.succAbove)))
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
      | succ p' =>
        cases a with
        | zero =>
          have h' : p' + 0 = r := by have := h.down; omega
          change deRhamDiff K _ p' (deRhamSecRes sX inf_le_left p' (c p' 0 ⟨h'⟩ α)) =
            deRhamSecRes sX inf_le_left (p' + 1)
              ((cechDeRhamBicomplex sX U).totD r c (p' + 1) 0 h α)
          rw [KBicomplex.totD_succ_zero]
          exact (deRhamMap_diff _ p' _).symm
        | succ a' =>
          have h1 : p' + (a' + 1) = r := by have := h.down; omega
          have h2 : (p' + 1) + a' = r := by have := h.down; omega
          change deRhamDiff K _ p' (deRhamSecRes sX inf_le_left p' (c p' (a' + 1) ⟨h1⟩ α)) +
              (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
                  (p' + 1) (deRhamSecRes sX inf_le_left (p' + 1) (c (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left (p' + 1)
              ((cechDeRhamBicomplex sX U).totD r c (p' + 1) (a' + 1) h α)
          rw [KBicomplex.totD_succ_succ]
          change deRhamDiff K _ p' (deRhamSecRes sX inf_le_left p' (c p' (a' + 1) ⟨h1⟩ α)) +
              (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
                  (p' + 1) (deRhamSecRes sX inf_le_left (p' + 1) (c (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove))) =
            deRhamSecRes sX inf_le_left (p' + 1)
              (deRhamDiff K _ p' (c p' (a' + 1) ⟨h1⟩ α) +
                (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                  deRhamSecRes sX (opensInter_le_face U.open_ α i) (p' + 1)
                    (c (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove)))
          rw [map_add, deRhamMap_diff, map_zsmul, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun i _ => by
            rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply])
    (fun r => by
      refine LinearMap.ext fun c => ?_
      funext p a h α β
      change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
            (deRhamSecRes sX inf_le_left p (c p a h α)) = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
        deRhamSecRes_comp_apply, add_neg_cancel])

/-- Sign-twisted swap involution `Tot(E(U, V)) → Tot(E(V, U))` sending `(p, a, b)` to
`(-1)^{a*b} • (p, b, a)`. -/
def doubleCechSwapLin (U V : FinAffineCover X) (n : ℕ) :
    (doubleCechBicomplex sX U V).totObj n →ₗ[K] (doubleCechBicomplex sX V U).totObj n where
  toFun x r' b' hrb' p a' hpa' β α :=
    have h1 : r' + b' = n := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have hsum : (p + b') + a' = n := by omega
    (-1 : ℤ) ^ (b' * a') •
      deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
        (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β)
  map_add' x y := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = n := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have hsum : (p + b') + a' = n := by omega
    change (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β + y (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β) =
      (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β) +
      (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (y (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β)
    rw [map_add, smul_add]
  map_smul' k x := by
    funext r' b' hrb' p a' hpa' β α
    have h1 : r' + b' = n := hrb'.down
    have h2 : p + a' = r' := hpa'.down
    have hsum : (p + b') + a' = n := by omega
    change (-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (k • x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β) =
      k • ((-1 : ℤ) ^ (b' * a') •
        deRhamSecRes sX (le_of_eq (inf_comm (a := V.inter β) (b := U.inter α))) p
          (x (p + b') a' ⟨hsum⟩ p b' ⟨rfl⟩ α β))
    rw [map_smul, smul_comm]

end DoubleCechDefs

end HodgeComputer.CechDeRham


