-- Prove2me | Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames
-- name    : PPSLattice_GuessAndNonceGames
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:31:11.914071+00:00
-- url     : https://prove2.me/theorems/42dcbae6-9564-54a0-bfb8-c71612b9bd49
-- title:
--   Fixed-challenge and nonce-abort experiments for PPS
-- statement:
--   Separate the two hidden-bit branches of the published PPS experiment, and define their variants that abort on a repeated challenge nonce. The variants retain the original admissibility checks, randomized fallback, and adversary fuel.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Lemmas 4.14 and 4.25, and the corresponding edges in Theorem 4.26.

import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Definitions.hex_59.hex_05.Def_PPSLattice_ppsRun
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

noncomputable def ppsGuessFromInitial (payload : Bool) (E : PPS)
    (A : RestrictedDec.Adversary) (lam : ℕ) (b : Bool) (r0 : Str × Str) : PMF Bool :=
  let fs := BeyondDS.untup r0.2
  let N := decBin (fs.getD 0 [])
  let istar := decBin (fs.getD 1 [])
  let muA := fs.getD 2 []
  if istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) then
    (E.gsetup lam N).bind fun crs =>
      (E.mskgen lam N crs).bind fun msk =>
        (if b then
            ((if payload then PMF.pure muA else AvgPHETH.uniformDist lam).bind fun mu =>
              E.skEnc lam N crs msk istar mu)
          else E.pkEnc lam N crs istar).bind fun ct =>
          ppsRun E A lam N crs msk istar payload (A.p.eval lam) r0.1
            (BeyondDS.tup [crs, ct])
  else PMF.uniformOfFintype Bool

/-- The fixed-challenge experiment returns the adversary's guess in the PPS game. -/
noncomputable def ppsGuess (payload : Bool) (E : PPS) (A : RestrictedDec.Adversary)
    (lam : ℕ) (b : Bool) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind (ppsGuessFromInitial payload E A lam b)


/-- The PPS run with the additional rule that a rejected oracle ciphertext ends
the fixed-challenge experiment with output false. -/
noncomputable def ppsRunAbortQuery (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool) :
    ℕ → Str → Str → PMF Bool
  | 0, _, _ => PMF.uniformOfFintype Bool
  | fuel + 1, s, input =>
    (A.activate lam s input).bind fun r =>
      match decPMove r.2 with
      | .query i mu =>
        if i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam then
          (E.skEnc lam N crs msk i mu).bind fun ct =>
            if reject ct then PMF.pure false
            else ppsRunAbortQuery E A lam N crs msk istar payload reject fuel r.1 ct
        else ppsRunAbortQuery E A lam N crs msk istar payload reject fuel r.1 []
      | .setS S =>
        if S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
        then
          (E.kgen lam N crs msk S).bind fun sk =>
            match fuel with
            | 0 => PMF.uniformOfFintype Bool
            | _ + 1 =>
              (A.activate lam r.1 sk).bind fun r' =>
                match decPMove r'.2 with
                | .guess b' => PMF.pure b'
                | _ => PMF.uniformOfFintype Bool
        else PMF.uniformOfFintype Bool
      | .guess _ => PMF.uniformOfFintype Bool


/-- The first field of a construction ciphertext. -/
def ciphertextNonce (ct : Str) : Str := (BeyondDS.untup ct).getD 0 []


/-- The fixed-challenge guess experiment with the nonce-collision abort used at
both ends of the paper's hybrid sequence. -/
noncomputable def ppsGuessAbortNonce (payload : Bool) (E : PPS) (A : RestrictedDec.Adversary)
    (lam : ℕ) (b : Bool) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun r0 =>
    let fs := BeyondDS.untup r0.2
    let N := decBin (fs.getD 0 [])
    let istar := decBin (fs.getD 1 [])
    let muA := fs.getD 2 []
    if istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) then
      (E.gsetup lam N).bind fun crs =>
        (E.mskgen lam N crs).bind fun msk =>
          (if b then
              ((if payload then PMF.pure muA else AvgPHETH.uniformDist lam).bind fun mu =>
                E.skEnc lam N crs msk istar mu)
            else E.pkEnc lam N crs istar).bind fun ct =>
              ppsRunAbortQuery E A lam N crs msk istar payload
                (fun reply => decide (ciphertextNonce reply = ciphertextNonce ct))
                (A.p.eval lam) r0.1 (BeyondDS.tup [crs, ct])
    else PMF.uniformOfFintype Bool

end PPSLattice


