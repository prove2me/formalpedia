-- Prove2me | Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
-- name    : QseriesFormalization_Ch10_PrimeBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T20:10:57.136583+00:00
-- url     : https://prove2.me/theorems/d5795573-1b5b-5df1-a48e-fb1dc5a7bfff
-- title:
--   Ch10 Prime Bridge
-- statement:
--   Definitions and structural lemmas for Ch10 Prime Bridge, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeBridge.lean

import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def AAtoms (N : Nat) : Finset (Nat × Nat) :=
  ((Finset.range (N + 1) ×ˢ Finset.range (2 * N + 2)).filter
    (fun q => E (↑q.1) (↑q.2) = ↑N))
def DAtoms (N : Nat) : Finset (Nat × Nat) :=
  ((Finset.range (N + 1) ×ˢ Finset.range (2 * N + 2)).filter
    (fun q => E (-((↑q.1 : Int) + 1)) (-((↑q.2 : Int) + 1)) = ↑N))
def AAtomWeight (q : Nat × Nat) : Int :=
  -negOnePowInt (↑q.2)
def DAtomWeight (q : Nat × Nat) : Int :=
  negOnePowInt (-((↑q.2 : Int) + 1))
def atomCount (N : Nat) : Nat := (AAtoms N).card + (DAtoms N).card
structure PrimeAtomCertificate {p : Nat} (sp : SplitPrimeCert p)
    (c : SectorCert sp.π) where
  sign : Int
  all_A : ∀ q ∈ AAtoms ((p - 1) / 10), AAtomWeight q = sign
  all_D : ∀ q ∈ DAtoms ((p - 1) / 10), DAtomWeight q = sign
  one_atom_bound : atomCount ((p - 1) / 10) ≤ 2
  atom_of_left_contributes :
    Contributes sp.π c → 0 < atomCount ((p - 1) / 10)
  atom_of_right_contributes :
    Contributes (PhiInt.star sp.π) (reflectedSectorCert sp.π c) →
      0 < atomCount ((p - 1) / 10)
end Ch10
end QseriesFormalization


