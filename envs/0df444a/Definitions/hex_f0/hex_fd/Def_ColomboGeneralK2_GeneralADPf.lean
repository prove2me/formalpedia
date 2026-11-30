-- Prove2me | Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
-- name    : ColomboGeneralK2_GeneralADPf
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:16:24.022508+00:00
-- url     : https://prove2.me/theorems/f0fd62a5-273f-4387-af5a-cdc2b5affa47
-- title:
--   General ADPf
-- statement:
--   Definitions and structural lemmas for General ADPf, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
set_option autoImplicit true
namespace ColomboGeneralK2
section TwoColumnLaplace
variable {R : Type*} [CommRing R]
end TwoColumnLaplace
section SelectedPairs
variable {R I : Type*} [CommRing R]
def pairColumnEquiv (m : Nat) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  (finProdFinEquiv (m := m) (n := 2)).trans (finCongr (Nat.mul_comm m 2))
def selectedPairMatrix {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (pairs : List.Vector I m) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  fun row col ↦
    let qside := (pairColumnEquiv m).symm col
    Z (pairs.get qside.1) row qside.2
def selectedPairDet {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (pairs : List.Vector I m) : R :=
  (selectedPairMatrix Z pairs).det
def selectedPairDetOfList {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (pairs : List I) : R :=
  if h : pairs.length = m then selectedPairDet Z ⟨pairs, h⟩ else 0
def selectedPairWeight (w : I → R) (pairs : List I) : R :=
  (pairs.map w).prod
def generalADMSRhs {m : Nat} (Z : I → Fin (2 * m) → Fin 2 → R)
    (w : I → R) (pairs : List I) : R :=
  ((pairs.sublistsLen m).map fun chosen ↦
    selectedPairWeight w chosen * selectedPairDetOfList Z chosen).sum
end SelectedPairs
section OwnerLaplaceCoordinates
variable {R I ρ : Type*}
def pairCol (m : Nat) (q : Fin m) (side : Fin 2) : Fin (2 * m) :=
  pairColumnEquiv m (q, side)
def reducedPairCol {n : Nat} (h : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * (h : Nat), by omega⟩
def erasePairVector {n : Nat} (pairs : List.Vector I (n + 1))
    (h : Fin (n + 1)) : List.Vector I n :=
  List.Vector.ofFn fun q ↦ pairs.get (h.succAbove q)
def eraseFirstPartnerRows {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R) (k : Fin (2 * n + 1)) :
    I → Fin (2 * n) → Fin 2 → R :=
  fun t row side ↦ Z t (Fin.succ (k.succAbove row)) side
def pairWedge [CommRing R] (Z : I → ρ → Fin 2 → R) (t : I) (i j : ρ) : R :=
  Z t i 0 * Z t j 1 - Z t i 1 * Z t j 0
end OwnerLaplaceCoordinates
section OwnerLaplace
variable {R I : Type*} [CommRing R]
end OwnerLaplace
end ColomboGeneralK2


