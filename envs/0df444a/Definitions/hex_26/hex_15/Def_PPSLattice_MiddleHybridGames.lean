-- Prove2me | Definitions.hex_26.hex_15.Def_PPSLattice_MiddleHybridGames
-- name    : PPSLattice_MiddleHybridGames
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:41:46.113054+00:00
-- url     : https://prove2.me/theorems/26153172-abc5-51c6-8d10-8324592ed9d1
-- title:
--   Adaptive middle hybrids of the PPS experiment
-- statement:
--   The common adaptive game for the simulated challenge garbling and its exact Figure 1 instantiation with a uniform LWE vector. The construction's public setup, challenge nonce and mask, query replies, recipient admissibility, and final answer rules are retained.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, Lemma 4.20 and Theorem 4.26.

import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

/-- Run the interior hybrids with the exact query and admissibility rules of the
mission. Only the challenge key sampler is replaced at the set-selection phase. -/
noncomputable def runMiddleHybrid (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keyLaw : Finset ℕ → PMF Str) (fuel : ℕ) (state input : Str) : PMF Bool :=
  ppsRunAbortQuery { E with kgen := fun _ _ _ _ => keyLaw } A lam N crs msk istar
    payload (fun ct => decide (ciphertextNonce ct = nonce)) fuel state input

/-- The challenge key in the simulated-garbling middle hybrids. Here `rawLaw`
returns the Figure 1 output in the precise encoding supplied to Garb.Sim. -/
noncomputable def middleKeyLaw (G : Garb) (F : SEPRF) (equivKey gk maskedChallenge : Str)
    (input garbInput : Finset ℕ → Str) (rawLaw : Finset ℕ → PMF Str) (S : Finset ℕ) : PMF Str :=
  (rawLaw S).bind fun raw =>
    (G.sim gk (input S) raw).bind fun garbled =>
      (F.sim2 equivKey (xorStr maskedChallenge garbled)).map fun key =>
        BeyondDS.tup [key, garbInput S]

/-- Figure 1 output in hybrids 6 and 7, after the uniform replacement of the
noisy LWE vector. The payload experiment includes a uniform subtractive vector. -/
noncomputable def ppsUniformVectorOutput (P : Params) (H : HomEval)
    (payload : Bool) (lam N istar : ℕ) (crs muA : Str)
    (tagLaw : PMF (Fin lam → ZMod (P.q lam N))) (S : Finset ℕ) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N * m
  let A := decMat q n a crs
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  (iidVec (uniformZq q) a).bind fun c =>
    (uniformMat q n lam).bind fun Pm =>
      (iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map
        fun z : ℤ => (z : ZMod q)) lam).bind fun et =>
        (if payload then iidVec (uniformZq q) lam else PMF.pure (fun _ => 0)).bind fun u =>
          (if payload then PMF.pure muA else AvgPHETH.uniformDist lam).bind fun mu =>
            tagLaw.bind fun tg =>
              (iidVec (MinSumClust.unifOr (Finset.range (2^(Nat.clog 2 q + lam)/q)) 0)
                (a+n*lam+lam)).map fun coins =>
                  let d : Fin lam → ZMod q := fun j =>
                    (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) - u j + et j + tg j
                  let h := List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j false)
                  encElems q lam 0 (List.ofFn coins)
                    (List.ofFn c ++ List.ofFn (fun t : Fin (n*lam) =>
                      Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ++
                      List.ofFn d) ++ h

/-- The adaptive middle games share the public setup and nonce-filtered queries.
The supplied law is used only to choose the raw simulated garbling output. -/
noncomputable def ppsMiddleHybrid (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ)
    (rawLaw : ℕ → ℕ → Str → Str → Finset ℕ → PMF Str) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun r0 =>
    let fs := BeyondDS.untup r0.2
    let N := decBin (fs.getD 0 [])
    let istar := decBin (fs.getD 1 [])
    let muA := fs.getD 2 []
    if istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) then
      let E := construction46 P K sC H F G
      let q := P.q lam N
      let n := P.n lam N
      let m := P.m lam N
      let L := c46L P sC G lam N
      (AvgPHETH.uniformDist lam).bind fun nonce =>
        (E.gsetup lam N).bind fun crs =>
          (G.setup lam (sC lam N n q) (c46InLen P lam N)).bind fun gk =>
            (F.sim1 lam L nonce).bind fun eqKey =>
              (AvgPHETH.uniformDist L).bind fun maskedChallenge =>
                let mat := decMat q n (Nat.clog 2 N * m) crs
                let inp := fun S => encMat q (H.evalF q n m (Nat.clog 2 N) mat (memCircuit N S))
                let keyLaw := middleKeyLaw G F eqKey gk maskedChallenge inp (G.inpGarb gk ∘ inp)
                  (rawLaw N istar crs muA)
                runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar payload nonce
                  keyLaw (A.p.eval lam) r0.1 (BeyondDS.tup [crs,BeyondDS.tup [nonce,maskedChallenge]])
    else PMF.uniformOfFintype Bool

/-- Hybrids 6 and 7 instantiate the common simulation with the Figure 1 output
after replacing the noisy LWE vector with a uniform vector. -/
noncomputable def ppsHybridUniformVector (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ)
    (tags : (N : ℕ) → PMF (Fin lam → ZMod (P.q lam N))) : PMF Bool :=
  ppsMiddleHybrid P K sC H F G payload A lam fun N istar crs muA =>
    ppsUniformVectorOutput P H payload lam N istar crs muA (tags N)

end PPSLattice


