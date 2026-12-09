-- Prove2me | Definitions.hex_c5.hex_22.Def_PPSLattice_UniformKeyHybrids
-- name    : PPSLattice_UniformKeyHybrids
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:00:08.739781+00:00
-- url     : https://prove2.me/theorems/c5228308-b6a8-5b79-bf32-b044522ee8fb
-- title:
--   Late-key and early-key PPS hybrids
-- statement:
--   The exact Construction 4.6 garbled-circuit sampling law and the late and early equivocation-key hybrids. Both use the original adaptive rules and a uniform masked challenge.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Hybrids 9 and 10.

import Definitions.hex_26.hex_15.Def_PPSLattice_MiddleHybridGames

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

/-- The circuit sampled by Construction 4.6 before masking it with the SEPRF
evaluation at an independently sampled ciphertext nonce. -/
noncomputable def ppsGarbCipherLaw (P : Params) (K : Str → RestrictedDec.Circuit) (G : Garb)
    (lam N : ℕ) (crs gk : Str) (i : ℕ) (mu : Str) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N * m
  let A := decMat q n a crs
  (iidVec (uniformZq q) n).bind fun s =>
    (iidVec (dGaussZq q (P.chi lam N)) a).bind fun e =>
      (uniformMat q n lam).bind fun Pm =>
        (iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map fun z : ℤ => (z : ZMod q))
            lam).bind fun et =>
          (iidVec (tgLaw q (P.B lam N)) lam).bind fun tg =>
            (iidVec (MinSumClust.unifOr (Finset.range (2 ^ (Nat.clog 2 q + lam) / q)) 0)
              (a + n * lam + lam)).bind fun r =>
                G.circGarb gk (K (figCode lam N n q A s e Pm et tg i mu (List.ofFn r)))

/-- Sample a uniformly random garbled challenge and use the equivocation key
until the challenge recipient set is chosen, as in Hybrid 9. -/
noncomputable def ppsHybrid9Run (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk eqKey nonce mask : Str)
    (payload : Bool) (garbedInput : Finset ℕ → Str) (fuel : ℕ) (state input : Str) : PMF Bool :=
  let level := c46L P sC G lam N
  let keyLaw := fun S => (AvgPHETH.uniformDist level).bind fun challenge =>
    (F.sim2 eqKey (xorStr mask challenge)).map fun key => BeyondDS.tup [key,garbedInput S]
  runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [eqKey,gk])
    istar payload nonce keyLaw fuel state input

/-- Sample a uniform equivocated output and a full key before running the
queries, as in Hybrid 10. -/
noncomputable def ppsHybrid10Run (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk eqKey nonce : Str)
    (payload : Bool) (garbedInput : Finset ℕ → Str) (fuel : ℕ) (state input : Str) : PMF Bool :=
  ((AvgPHETH.uniformDist (c46L P sC G lam N)).bind (F.sim2 eqKey)).bind fun key =>
    runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
      istar payload nonce (fun S => PMF.pure (BeyondDS.tup [key,garbedInput S])) fuel state input

/-- The late-key and early-key middle hybrids use the exact challenge and setup
format of Construction 4.6, with a uniform masked challenge in both branches. -/
noncomputable def ppsHybrid910 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload early : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun initial =>
    let fs := BeyondDS.untup initial.2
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
              (AvgPHETH.uniformDist L).bind fun mask =>
                let mat := decMat q n (Nat.clog 2 N * m) crs
                let garbedInput (S : Finset ℕ) :=
                  G.inpGarb gk (encMat q (H.evalF q n m (Nat.clog 2 N) mat (memCircuit N S)))
                let start := BeyondDS.tup [crs,BeyondDS.tup [nonce,mask]]
                if early then
                  ppsHybrid10Run P K sC H F G A lam N istar crs gk eqKey nonce payload garbedInput
                    (A.p.eval lam) initial.1 start
                else
                  ppsHybrid9Run P K sC H F G A lam N istar crs gk eqKey nonce mask payload garbedInput
                    (A.p.eval lam) initial.1 start
    else PMF.uniformOfFintype Bool

end PPSLattice


