-- Prove2me | Definitions.hex_43.hex_59.Def_PPSLattice_FigureNoiseHybrids
-- name    : PPSLattice_FigureNoiseHybrids
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:44:10.508347+00:00
-- url     : https://prove2.me/theorems/43593a75-e1a4-574a-8eaf-0bd442c4b199
-- title:
--   Figure 1 Gaussian-noise hybrids in the adaptive PPS games
-- statement:
--   The exact Figure 1 simulated garbling outputs of Hybrids 4 and 5 in both PPS security games. The Gaussian law can also be replaced explicitly while keeping all other Figure 1 and adaptive-game operations identical.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Sections 4.5 and 4.6.

import Definitions.hex_26.hex_15.Def_PPSLattice_MiddleHybridGames

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace PPSLattice

/-- The real-versus-rewritten Figure 1 ciphertext law in the middle challenge.
The rewritten payload experiment inserts an independently sampled Gaussian for
the extra projection on the `P` block. -/
noncomputable def ppsFigureHybridRawWithNoise (P : Params) (H : HomEval)
    (payload rewritten : Bool) (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ)
    (noise : PMF (ZMod (P.q lam N))) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let A := decMat q n a crs
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let AS := H.evalF q n m (Nat.clog 2 N) A (memCircuit N S)
  (if payload then PMF.pure muA else AvgPHETH.uniformDist lam).bind fun mu =>
    (iidVec (uniformZq q) n).bind fun s =>
      (iidVec noise a).bind fun e =>
        (uniformMat q n lam).bind fun Pm =>
          (iidVec (tgLaw q (P.B lam N)) lam).bind fun tg =>
            (iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map fun z : ℤ => (z : ZMod q))
                lam).bind fun et =>
              (if payload && rewritten then iidVec noise lam
                else PMF.pure (fun _ => 0)).bind fun ep =>
                (iidVec (MinSumClust.unifOr (Finset.range (2^(Nat.clog 2 q + lam)/q)) 0)
                  (a+n*lam+lam)).map fun r =>
                    if rewritten then
                      let c : Fin a → ZMod q := fun j =>
                        (∑ t, s t * (A-kronG q n m (Nat.clog 2 N) (encvec N istar)) t j) + e j
                      let d : Fin lam → ZMod q := fun j =>
                        (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) + et j + tg j -
                          (if payload then (∑ t, s t * Pm t j) + ep j else 0)
                      let h := List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false)
                      encElems q lam 0 (List.ofFn r)
                        (List.ofFn c ++ List.ofFn (fun t : Fin (n*lam) =>
                          Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ++
                          List.ofFn d) ++ h
                    else
                      figOut q n m N lam A s e Pm et tg istar mu (List.ofFn r) (encMat q AS)

/-- Specialization to the original exact Gaussian laws in Hybrids 4 and 5. -/
noncomputable def ppsFigureHybridRaw (P : Params) (H : HomEval)
    (payload rewritten : Bool) (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ) : PMF Str :=
  ppsFigureHybridRawWithNoise P H payload rewritten lam N istar crs muA S
    (dGaussZq (P.q lam N) (P.chi lam N))

/-- The full adaptive Hybrids 4 and 5 in Sections 4.5 and 4.6. -/
noncomputable def ppsHybrid45 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload rewritten : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) : PMF Bool :=
  ppsMiddleHybrid P K sC H F G payload A lam
    (fun N istar crs muA => ppsFigureHybridRaw P H payload rewritten lam N istar crs muA)

end PPSLattice


