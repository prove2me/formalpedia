-- Prove2me | Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
-- name    : ColomboGeneralK2_OddPlucker
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:33:12.273144+00:00
-- url     : https://prove2.me/theorems/e8498c86-bc12-5190-8102-de071ab3a79a
-- title:
--   Odd Plucker
-- statement:
--   Definitions and structural lemmas for Odd Plucker, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPlucker.lean

import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option autoImplicit true
namespace ColomboGeneralK2
namespace OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
def pairSelection (x y : Fin 3) : Fin 2 → Fin 3 := ![x, y]
def pairFrame {n : Nat} (A : Matrix (Fin 2) (Fin 3) R)
    (B : Matrix (Fin 2) (Fin n) R) (C : Matrix (Fin n) (Fin 3) R)
    (D : Matrix (Fin n) (Fin n) R) (x y : Fin 3) :
    Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) R :=
  Matrix.fromBlocks (A.submatrix id (pairSelection x y)) B
    (C.submatrix id (pairSelection x y)) D
def singletonFrame {n : Nat} (A : Matrix (Fin 2) (Fin 3) R)
    (B : Matrix (Fin 2) (Fin n) R) (C : Matrix (Fin n) (Fin 3) R)
    (D : Matrix (Fin n) (Fin n) R) (x : Fin 3) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R :=
  Matrix.fromBlocks (fun _ _ ↦ A 0 x) (fun _ j ↦ B 0 j)
    (fun i _ ↦ C i x) D
section Ordered
variable [LinearOrder R] [IsStrictOrderedRing R]
end Ordered
def middleEmb (n : Nat) : Fin n ↪o Fin (n + 2) :=
  (Fin.succOrderEmb n).comp (Fin.castLEOrderEmb (by omega))
def topEmb (n : Nat) : Fin (n + 1) ↪o Fin (n + 2) :=
  Fin.castLEOrderEmb (by omega)
def interiorEmb (n : Nat) : Fin (n + 1) ↪o Fin (n + 3) :=
  (Fin.succOrderEmb (n + 1)).comp (Fin.castLEOrderEmb (by omega))
def prefixEmb (n : Nat) : Fin (n + 2) ↪o Fin (n + 3) :=
  Fin.castLEOrderEmb (by omega)
def commonColEmb {n : Nat} (p : Fin (n + 3)) : Fin n ↪o Fin (n + 3) :=
  (middleEmb n).comp p.succAboveOrderEmb
def smallJOneEmb {n : Nat} (p : Fin (n + 3)) (hpLast : p < Fin.last (n + 2)) :
    Fin (n + 1) ↪o Fin (n + 3) :=
  (p.castLT hpLast).succAboveOrderEmb.comp (prefixEmb n)
def smallJLastEmb {n : Nat} (p : Fin (n + 3)) :
    Fin (n + 1) ↪o Fin (n + 3) :=
  (Fin.succOrderEmb (n + 1)).comp p.succAboveOrderEmb
def rowSpecial (n : Nat) : Fin 2 → Fin (n + 2) :=
  ![0, Fin.last (n + 1)]
def colSpecial {n : Nat} (p : Fin (n + 3)) : Fin 3 → Fin (n + 3) :=
  ![0, p, Fin.last (n + 2)]
def internalPos {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p)
    (hpLast : p < Fin.last (n + 2)) : Fin (n + 1) :=
  ⟨(p : Nat) - 1, by omega⟩
def afterFirstPos {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p) : Fin (n + 2) :=
  ⟨(p : Nat) - 1, by omega⟩
def prefixPos {n : Nat} (p : Fin (n + 3))
    (hpLast : p < Fin.last (n + 2)) : Fin (n + 2) :=
  ⟨p, by omega⟩
def qRow (n : Nat) : Equiv.Perm (Fin (n + 2)) :=
  (Fin.cycleIcc 1 (Fin.last (n + 1)))⁻¹
def frontPerm {m : Nat} (p : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  (Fin.cycleRange p)⁻¹
def qDen {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p)
    (hpLast : p < Fin.last (n + 2)) : Equiv.Perm (Fin (n + 1)) :=
  (Fin.cycleRange (internalPos p hp0 hpLast))⁻¹
def qLastSmall (n : Nat) : Equiv.Perm (Fin (n + 1)) :=
  (Fin.cycleRange (Fin.last n))⁻¹
def qBigPJLast {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p) :
    Equiv.Perm (Fin (n + 2)) :=
  (Fin.cycleRange (afterFirstPos p hp0))⁻¹ * qRow n
def qBigJOneP {n : Nat} (p : Fin (n + 3)) (hpLast : p < Fin.last (n + 2)) :
    Equiv.Perm (Fin (n + 2)) :=
  (Fin.cycleIcc 1 (prefixPos p hpLast))⁻¹
def pairSumEquiv (n : Nat) : (Fin 2 ⊕ Fin n) ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))
def singleSumEquiv (n : Nat) : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))
def pairRowFrameIndex (n : Nat) : Fin 2 ⊕ Fin n → Fin (n + 2) :=
  Sum.elim (rowSpecial n) (middleEmb n)
def pairTargetColFrameIndex {n : Nat} (p : Fin (n + 3)) :
    Fin 2 ⊕ Fin n → Fin (n + 3) :=
  Sum.elim (fun x ↦ colSpecial p (pairSelection 0 2 x)) (commonColEmb p)
def pairPJLastColFrameIndex {n : Nat} (p : Fin (n + 3)) :
    Fin 2 ⊕ Fin n → Fin (n + 3) :=
  Sum.elim (fun x ↦ colSpecial p (pairSelection 1 2 x)) (commonColEmb p)
def pairJOnePColFrameIndex {n : Nat} (p : Fin (n + 3)) :
    Fin 2 ⊕ Fin n → Fin (n + 3) :=
  Sum.elim (fun x ↦ colSpecial p (pairSelection 0 1 x)) (commonColEmb p)
def singleRowFrameIndex (n : Nat) : Fin 1 ⊕ Fin n → Fin (n + 2) :=
  Sum.elim (fun _ ↦ 0) (middleEmb n)
def singleDenColFrameIndex {n : Nat} (p : Fin (n + 3)) :
    Fin 1 ⊕ Fin n → Fin (n + 3) :=
  Sum.elim (fun _ ↦ p) (commonColEmb p)
def singleJOneColFrameIndex {n : Nat} (p : Fin (n + 3)) :
    Fin 1 ⊕ Fin n → Fin (n + 3) :=
  Sum.elim (fun _ ↦ 0) (commonColEmb p)
def singleJLastColFrameIndex {n : Nat} (p : Fin (n + 3)) :
    Fin 1 ⊕ Fin n → Fin (n + 3) :=
  Sum.elim (fun _ ↦ Fin.last (n + 2)) (commonColEmb p)
def denMinor {n : Nat} (X : Matrix (Fin (n + 2)) (Fin (n + 3)) R) : R :=
  (X.submatrix (topEmb n) (interiorEmb n)).det
def targetMinor {n : Nat} (X : Matrix (Fin (n + 2)) (Fin (n + 3)) R)
    (p : Fin (n + 3)) : R :=
  (X.submatrix (id : Fin (n + 2) → Fin (n + 2)) p.succAboveOrderEmb).det
def smallJOneMinor {n : Nat} (X : Matrix (Fin (n + 2)) (Fin (n + 3)) R)
    (p : Fin (n + 3)) (hpLast : p < Fin.last (n + 2)) : R :=
  (X.submatrix (topEmb n) (smallJOneEmb p hpLast)).det
def bigPJLastMinor {n : Nat} (X : Matrix (Fin (n + 2)) (Fin (n + 3)) R) : R :=
  (X.submatrix (id : Fin (n + 2) → Fin (n + 2)) (Fin.succOrderEmb (n + 2))).det
def smallJLastMinor {n : Nat} (X : Matrix (Fin (n + 2)) (Fin (n + 3)) R)
    (p : Fin (n + 3)) : R :=
  (X.submatrix (topEmb n) (smallJLastEmb p)).det
def bigJOnePMinor {n : Nat} (X : Matrix (Fin (n + 2)) (Fin (n + 3)) R) : R :=
  (X.submatrix (id : Fin (n + 2) → Fin (n + 2)) (prefixEmb n)).det
end OddPlucker
end ColomboGeneralK2


