-- Prove2me | Definitions.hex_b9.hex_ad.Def_PPSLattice_LateGarblingHybrids
-- name    : PPSLattice_LateGarblingHybrids
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:23:42.285051+00:00
-- url     : https://prove2.me/theorems/b9ad2e8c-1416-5e8e-a89d-6c074346160c
-- title:
--   Equivocated adaptive PPS Hybrids 2 and 3
-- statement:
--   Two exact nonce-filtered games for the PPS challenge using an equivocated key, with the garbled challenge sampled during initial setup or at key generation.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, Lemma 4.16 and Theorem 4.26.

import Definitions.hex_c5.hex_22.Def_PPSLattice_UniformKeyHybrids

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

/-- The second hybrid conditional on public setup and the equivocation key.
A true secret-key ciphertext is prepared with the equivocated full key. -/
noncomputable def ppsHybrid2Run (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk eqKey nonce : Str)
    (muLaw : PMF Str) (payload : Bool) (garbledInput : Finset ℕ → Str)
    (fuel : ℕ) (state : Str) : PMF Bool :=
  let E := construction46 P K sC H F G
  (muLaw.bind (ppsGarbCipherLaw P K G lam N crs gk istar)).bind fun Ct =>
    (AvgPHETH.uniformDist (c46L P sC G lam N)).bind fun target =>
      (F.sim2 eqKey target).bind fun key =>
        let start := BeyondDS.tup [crs, BeyondDS.tup [nonce, xorStr (F.eval key nonce) Ct]]
        runMiddleHybrid E A lam N crs (BeyondDS.tup [key,gk]) istar payload nonce
          (fun S => PMF.pure (BeyondDS.tup [key,garbledInput S])) fuel state start

/-- The third hybrid conditional on the same public setup. The garbled
challenge and full equivocation key are sampled only at set selection. -/
noncomputable def ppsHybrid3Run (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk eqKey nonce : Str)
    (muLaw : PMF Str) (payload : Bool) (garbledInput : Finset ℕ → Str)
    (fuel : ℕ) (state : Str) : PMF Bool :=
  let E := construction46 P K sC H F G
  let ctLaw := muLaw.bind (ppsGarbCipherLaw P K G lam N crs gk istar)
  (AvgPHETH.uniformDist (c46L P sC G lam N)).bind fun mask =>
    let keyLaw := fun S => ctLaw.bind fun Ct =>
      (F.sim2 eqKey (xorStr mask Ct)).map fun key => BeyondDS.tup [key,garbledInput S]
    runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar payload nonce keyLaw fuel state
      (BeyondDS.tup [crs, BeyondDS.tup [nonce,mask]])

/-- The two adaptive hybrids immediately after substituting an equivocated
key in the secret-key challenge experiment. -/
noncomputable def ppsHybrid23 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload late : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) : PMF Bool :=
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
              let mat := decMat q n (Nat.clog 2 N * m) crs
              let garbledInput (S : Finset ℕ) :=
                G.inpGarb gk (encMat q (H.evalF q n m (Nat.clog 2 N) mat (memCircuit N S)))
              let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
              if late then
                ppsHybrid3Run P K sC H F G A lam N istar crs gk eqKey nonce mu payload garbledInput
                  (A.p.eval lam) initial.1
              else
                ppsHybrid2Run P K sC H F G A lam N istar crs gk eqKey nonce mu payload garbledInput
                  (A.p.eval lam) initial.1
    else PMF.uniformOfFintype Bool

end PPSLattice


