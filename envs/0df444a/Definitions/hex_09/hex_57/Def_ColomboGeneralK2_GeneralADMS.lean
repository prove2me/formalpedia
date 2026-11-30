-- Prove2me | Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
-- name    : ColomboGeneralK2_GeneralADMS
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:17:08.655517+00:00
-- url     : https://prove2.me/theorems/09576d32-a3c2-5ee0-a80b-b5b6f68f072c
-- title:
--   General ADMS
-- statement:
--   Definitions and structural lemmas for General ADMS, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
set_option autoImplicit true
namespace ColomboGeneralK2
section WideMatrixAdapter
variable {R I : Type*}
def widePairMatrix {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R) :
    Matrix (Fin (2 * m)) (I × Fin 2) R :=
  fun row col ↦ Z col.1 row col.2
def selectedPairColumn {m : Nat} (pairs : List.Vector I m) :
    Fin (2 * m) → I × Fin 2 :=
  fun col ↦
    let qside := (pairColumnEquiv m).symm col
    (pairs.get qside.1, qside.2)
end WideMatrixAdapter
section WideDeterminantAdapter
variable {R I : Type*} [CommRing R]
end WideDeterminantAdapter
def sortedPairVector {I : Type*} [LinearOrder I] (S : Finset I) :
    List.Vector I S.card :=
  ⟨S.sort, Finset.length_sort (s := S) (fun a b ↦ a ≤ b)⟩
def sortedPairVectorOfCard {I : Type*} [LinearOrder I] {m : Nat}
    (S : Finset I) (hs : S.card = m) : List.Vector I m :=
  ⟨S.sort, (Finset.length_sort (s := S) (fun a b ↦ a ≤ b)).trans hs⟩
theorem sortedPairVectorOfCard_get_mem {I : Type*} [LinearOrder I] {m : Nat}
    (S : Finset I) (hs : S.card = m) (h : Fin m) :
    (sortedPairVectorOfCard S hs).get h ∈ S := by
  apply (Finset.mem_sort (s := S) (fun a b ↦ a ≤ b)).mp
  exact List.get_mem _ _
def sortedPairEquiv {I : Type*} [LinearOrder I] {m : Nat}
    (S : Finset I) (hs : S.card = m) : Fin m ≃ {x // x ∈ S} :=
  (finCongr ((Finset.length_sort (s := S) (fun a b ↦ a ≤ b)).trans hs)).symm |>.trans
    ((Finset.sort_nodup S (fun a b ↦ a ≤ b)).getEquiv S.sort) |>.trans
      (Equiv.subtypeEquivRight fun x ↦ Finset.mem_sort (s := S) (fun a b ↦ a ≤ b))
variable {R I : Type*} [CommRing R] [LinearOrder I]
def selectedPairDetFinset {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (S : Finset I) : R :=
  if hs : S.card = m then selectedPairDet Z (sortedPairVectorOfCard S hs) else 0
def sideAugmentedMatrix {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I n) (t : I) (side : Fin 2) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
  fun row col ↦ Fin.cases (Z t (Fin.succ row) side)
    (fun c ↦
      let qside := (pairColumnEquiv n).symm c
      Z (pairs.get qside.1) (Fin.succ row) qside.2) col
def finsetADMSRhs (m : Nat) (Z : I → Fin (2 * m) → Fin 2 → R)
    (w : I → R) (U : Finset I) : R :=
  ∑ S ∈ U.powersetCard m,
    (∏ t ∈ S, w t) * selectedPairDetFinset Z S
def pullbackFinset {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (w : I → R) (U : Finset I) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  fun i j ↦ ∑ t ∈ U, w t * pairWedge Z t i j
def recursivePf : (m : Nat) → Matrix (Fin (2 * m)) (Fin (2 * m)) R → R
  | 0, _ => 1
  | n + 1, A =>
      ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * A 0 (Fin.succ k) *
          recursivePf n
            (A.submatrix (fun i ↦ Fin.succ (k.succAbove i))
              (fun j ↦ Fin.succ (k.succAbove j)))
end ColomboGeneralK2


