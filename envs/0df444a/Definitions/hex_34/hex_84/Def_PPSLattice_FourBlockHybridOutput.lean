-- Prove2me | Definitions.hex_34.hex_84.Def_PPSLattice_FourBlockHybridOutput
-- name    : PPSLattice_FourBlockHybridOutput
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:54:45.245693+00:00
-- url     : https://prove2.me/theorems/3484b375-6284-5b46-b80d-4afb784252de
-- title:
--   Uniform four-block output in PPS Hybrid 8
-- statement:
--   The exact encoded Figure 1 output with independently uniform field blocks and a uniformly random bit trailer, including the quotient coins of Remark 4.9.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Hybrids 8 and 9.

import Definitions.hex_26.hex_15.Def_PPSLattice_MiddleHybridGames

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

/-- Encode the independent field blocks and the trailer exactly as in Figure 1. -/
noncomputable def packPPSBlocks {q n a lam : ℕ} (c : Fin a → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (d : Fin lam → ZMod q) (h : Str) : PMF Str :=
  (iidVec (MinSumClust.unifOr (Finset.range (2^(Nat.clog 2 q + lam)/q)) 0)
    (a+n*lam+lam)).map fun coins =>
    encElems q lam 0 (List.ofFn coins)
      (List.ofFn c ++ List.ofFn (fun t : Fin (n*lam) =>
        P (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ++ List.ofFn d) ++ h

/-- The raw output of Hybrid 8. Its four blocks are independently uniform. -/
noncomputable def ppsUniformFourBlocks (P : Params) (lam N : ℕ) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let a := Nat.clog 2 N * P.m lam N
  (iidVec (uniformZq q) a).bind fun c =>
    (uniformMat q n lam).bind fun Pm =>
      (iidVec (uniformZq q) lam).bind fun d =>
        (AvgPHETH.uniformDist lam).bind fun h => packPPSBlocks c Pm d h

theorem xorStr_roundTag_eq {q lam : ℕ} (tag : Fin lam → ZMod q) (mu : Str)
    (hlen : mu.length = lam) :
    List.ofFn (fun j : Fin lam => xor (round2 (tag j)) (mu.getD j false)) =
      xorStr (List.ofFn fun j => round2 (tag j)) mu := by
  apply List.ext_getElem
  · simp [xorStr, hlen]
  · intro i hi hj
    have hi' : i < mu.length := by simpa [hlen] using hi
    simp [xorStr, List.getElem?_eq_getElem hi']

end PPSLattice


