-- Prove2me | Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
-- name    : PPSLattice_ComputationalHybridEndpoints
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T00:47:54.512477+00:00
-- url     : https://prove2.me/theorems/99a13ad7-9d9f-57e5-a7d6-bc64ed5e63c3
-- title:
--   Exact PPS computational-hybrid challenge interfaces
-- statement:
--   The fixed SEPRF key challenge and its two-phase PPS replay, the single adaptive Figure 1 garbling challenge, and the negligible acceptance-gap relation used to compose these laws.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26.

import Definitions.hex_b9.hex_ad.Def_PPSLattice_LateGarblingHybrids
import Definitions.hex_43.hex_59.Def_PPSLattice_FigureNoiseHybrids
import Definitions.hex_c5.hex_22.Def_PPSLattice_UniformKeyHybrids
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

/-- Final key generation after a full key is already available. The matrix
calculation is the same as in the mission's original KGen. -/
noncomputable def ppsFixedKeyOutput (P : Params) (H : HomEval) (G : Garb)
    (lam N : ℕ) (crs gk key : Str) (S : Finset ℕ) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let A := decMat q n (Nat.clog 2 N*m) crs
  let AS := H.evalF q n m (Nat.clog 2 N) A (memCircuit N S)
  PMF.pure (BeyondDS.tup [key,G.inpGarb gk (encMat q AS)])

/-- The common exact PPS experiment for a PRF key supplied by an arbitrary
setup law. In the two SEPRF transitions only this source of the full key changes. -/
noncomputable def ppsKeyChallengeGame (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload secret : Bool) (A : RestrictedDec.Adversary) (lam : ℕ)
    (keys : ℕ → Str → PMF Str) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun initial =>
    let fs := BeyondDS.untup initial.2
    let N := decBin (fs.getD 0 [])
    let istar := decBin (fs.getD 1 [])
    let muA := fs.getD 2 []
    if istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) then
      let E := construction46 P K sC H F G
      let L := c46L P sC G lam N
      (AvgPHETH.uniformDist lam).bind fun nonce =>
        (E.gsetup lam N).bind fun crs =>
          (G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)).bind fun gk =>
            (keys L nonce).bind fun key =>
              let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
              let challenge := if secret then
                (mu.bind (ppsGarbCipherLaw P K G lam N crs gk istar)).map fun Ct =>
                  xorStr (F.eval key nonce) Ct
                else AvgPHETH.uniformDist L
              challenge.bind fun T =>
                runMiddleHybrid E A lam N crs (BeyondDS.tup [key,gk]) istar payload nonce
                  (ppsFixedKeyOutput P H G lam N crs gk key) (A.p.eval lam) initial.1
                  (BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])
    else PMF.uniformOfFintype Bool

/-- The exact second branch of the published SEPRF challenge. -/
noncomputable def equivocatedKeyLaw (F : SEPRF) (lam L : ℕ) (nonce : Str) : PMF Str :=
  (F.sim1 lam L nonce).bind fun eqKey =>
    (AvgPHETH.uniformDist L).bind (F.sim2 eqKey)

/-- The exact whole family of compiled Figure 1 challenge circuits, prior to
asking the garbling challenger for one of its two challenge responses. -/
noncomputable def ppsChallengeCircuits (P : Params) (K : Str → RestrictedDec.Circuit)
    (lam N istar : ℕ) (crs : Str) (muLaw : PMF Str) : PMF RestrictedDec.Circuit :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let A := decMat q n a crs
  muLaw.bind fun mu =>
    (iidVec (uniformZq q) n).bind fun s =>
      (iidVec (dGaussZq q (P.chi lam N)) a).bind fun e =>
        (uniformMat q n lam).bind fun Pm =>
          (iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map fun z : ℤ => (z : ZMod q)) lam).bind fun et =>
            (iidVec (tgLaw q (P.B lam N)) lam).bind fun tg =>
              (iidVec (MinSumClust.unifOr (Finset.range (2^(Nat.clog 2 q+lam)/q)) 0)
                (a+n*lam+lam)).map fun coins =>
                  K (figCode lam N n q A s e Pm et tg istar mu (List.ofFn coins))

def ppsChallengeInput (P : Params) (H : HomEval) (lam N : ℕ) (crs : Str) (S : Finset ℕ) : Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let ell := Nat.clog 2 N
  encMat q (H.evalF q n m ell (decMat q n (ell*m) crs) (memCircuit N S))

/-- At set selection the garbling challenger answers an ordinary input
and exactly one circuit challenge. Ordinary encryption queries are retained. -/
noncomputable def ppsHybrid34 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload simulated : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun r =>
    let fs := BeyondDS.untup r.2
    let N := decBin (fs.getD 0 [])
    let istar := decBin (fs.getD 1 [])
    let muA := fs.getD 2 []
    if istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) then
      let E := construction46 P K sC H F G
      let q := P.q lam N
      let n := P.n lam N
      let L := c46L P sC G lam N
      (AvgPHETH.uniformDist lam).bind fun nonce =>
        (E.gsetup lam N).bind fun crs =>
          (G.setup lam (sC lam N n q) (c46InLen P lam N)).bind fun gk =>
            (F.sim1 lam L nonce).bind fun eqKey =>
              (AvgPHETH.uniformDist L).bind fun mask =>
                let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
                let keys := fun S =>
                  let x := ppsChallengeInput P H lam N crs S
                  (ppsChallengeCircuits P K lam N istar crs mu).bind fun C =>
                    (if simulated then G.sim gk x (C.eval x) else G.circGarb gk C).bind fun Ct =>
                      (F.sim2 eqKey (xorStr mask Ct)).map fun key => BeyondDS.tup [key,G.inpGarb gk x]
                runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar payload nonce keys
                  (A.p.eval lam) r.1 (BeyondDS.tup [crs, BeyondDS.tup [nonce,mask]])
    else PMF.uniformOfFintype Bool

def validReplay (lam : ℕ) (payload : Bool) (move : Str) : Prop :=
  let fs := BeyondDS.untup move
  decBin (fs.getD 1 []) ∈ Finset.Icc 1 (decBin (fs.getD 0 [])) ∧
    (payload = true → (fs.getD 2 []).length = lam)

instance decValidReplay (lam : ℕ) (payload : Bool) (move : Str) :
    Decidable (validReplay lam payload move) := by unfold validReplay; infer_instance

/-- First stage of the SEPRF reduction. The chosen width and nonce are public
challenge parameters. The original adaptive transcript is retained in state. -/
noncomputable def ppsSeprfReplayStart (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) : PMF (Str × Str) :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun r =>
    if validReplay lam payload r.2 then
      (AvgPHETH.uniformDist lam).map fun nonce =>
        let N := decBin ((BeyondDS.untup r.2).getD 0 [])
        (BeyondDS.tup [r.1,r.2,nonce], BeyondDS.tup [encNat (c46L P sC G lam N),nonce])
    else PMF.pure ([],[])

/-- Given the response key, prepare the public setup and the challenge, then
replay the actual PPS query and set-selection rules. -/
noncomputable def ppsSeprfReplayFinish (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload secret : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (state key : Str) : PMF Bool :=
  let saved := BeyondDS.untup state
  let fs := BeyondDS.untup (saved.getD 1 [])
  let N := decBin (fs.getD 0 [])
  let istar := decBin (fs.getD 1 [])
  let muA := fs.getD 2 []
  let st := saved.getD 0 []
  let nonce := saved.getD 2 []
  let E := construction46 P K sC H F G
  let L := c46L P sC G lam N
  (E.gsetup lam N).bind fun crs =>
    (G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)).bind fun gk =>
      let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
      let challenge := if secret then
        (mu.bind (ppsGarbCipherLaw P K G lam N crs gk istar)).map fun Ct =>
          xorStr (F.eval key nonce) Ct
        else AvgPHETH.uniformDist L
      challenge.bind fun T =>
        runMiddleHybrid E A lam N crs (BeyondDS.tup [key,gk]) istar payload nonce
          (ppsFixedKeyOutput P H G lam N crs gk key) (A.p.eval lam) st
          (BeyondDS.tup [crs,BeyondDS.tup [nonce,T]])

/-- Two-stage form of the fixed-branch SEPRF game, with the activation laws
made explicit so that statistical finite-coin substitutions can be bounded. -/
noncomputable def seprfReplayExperiment (lam : ℕ) (keys : ℕ → Str → PMF Str)
    (first : PMF (Str × Str)) (finish : Str → Str → PMF Bool) : PMF Bool :=
  first.bind fun r =>
    let fs := BeyondDS.untup r.2
    let width := BeyondDS.decNat (fs.getD 0 [])
    let nonce := fs.getD 1 []
    if 1 ≤ width ∧ nonce.length = lam then (keys width nonce).bind (finish r.1)
    else PMF.uniformOfFintype Bool

/-- One fixed hidden-bit branch of the published SEPRF experiment, as a law
of the adversary's guess before converting it to a success bit. -/
noncomputable def seprfGuess (F : SEPRF) (D : RestrictedDec.Adversary) (lam : ℕ)
    (equivocated : Bool) : PMF Bool :=
  (D.activate lam [] (BeyondDS.tup [])).bind fun init =>
    let fields := BeyondDS.untup init.2
    let width := BeyondDS.decNat (fields.getD 0 [])
    let nonce := fields.getD 1 []
    if 1 ≤ width ∧ nonce.length = lam then
      (if equivocated then equivocatedKeyLaw F lam width nonce else F.setup lam width).bind
        fun key => (D.activate lam init.1 key).map fun out => out.2.headD false
    else PMF.uniformOfFintype Bool

noncomputable def replayKeys (F : SEPRF) (lam : ℕ) (equivocated : Bool) : ℕ → Str → PMF Str :=
  if equivocated then equivocatedKeyLaw F lam else fun width _ => F.setup lam width

/-- Two experiment families have negligibly different acceptance probabilities. -/
def HybridGap (left right : ℕ → PMF Bool) : Prop :=
  NoisyOWMPC.Negligible fun lam => |((left lam) true).toReal - ((right lam) true).toReal|

/-- The positive-population smudging condition used by the payload proof,
including the zero-index-width population N=1. -/
def Params.StrongSmudge (P : Params) (c : ℕ) : Prop :=
  ∀ k : ℕ, ∃ start : ℕ, ∀ lam ≥ start, ∀ N ≥ 1,
    (lam : ℝ)^k * P.chi lam N * max 1 (Nat.clog 2 N) * Real.sqrt (P.m lam N) *
      (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N

end PPSLattice


