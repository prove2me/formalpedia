-- Prove2me | Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
-- name    : PPSLattice_ActualFiniteConstruction46
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:54:30.868978+00:00
-- url     : https://prove2.me/theorems/f221af98-4d53-5d08-b405-5c21ad60861d
-- title:
--   Finite-coin realization of PPS Construction 4.6
-- statement:
--   These are the exact finite-coin encryption and scheme laws of the Construction 4.6 realization. The encryption law samples the six Figure 1 fields from finite tapes and uses the original compiler, nonce, garbling and mask.
-- source:
--   Construction 4.6, Figure 1, Remark 4.9 and Claim 4.10 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_88.hex_6f.Def_PPSLattice_Construction46FiniteGSetup
import Definitions.hex_0c.hex_2f.Def_PPSLattice_FiniteGuardTag
import Definitions.hex_57.hex_5e.Def_PPSLattice_FiniteSmudging
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
set_option autoImplicit false

namespace PPSLattice

def rationalTaylor (x : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, x^i / (i.factorial : ℚ)

def ratClamp (x : ℚ) : ℚ := max 0 (min 1 x)

def rationalExpNegative (x : ℚ) (L r : ℕ) : ℚ :=
  (ratClamp (rationalTaylor (-x / (L : ℚ)) (r+L+2)))^L

def floorMagnitude (x : ℚ) : ℕ := x.num.natAbs / x.den

def integerExpNegative (x : ℚ) (L r : ℕ) : ℕ :=
  floorMagnitude ((2 : ℚ)^r * rationalExpNegative x L r)

def weightedChoice : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, r => if r < w then 0 else 1 + weightedChoice ws (r-w)

def gaussianMagnitude (σ T i : ℕ) : ℚ :=
  ((i : ℚ)-(T : ℚ))^2 / (2 * (σ : ℚ)^2)

/-- A nonnegative integer approximation to each unnormalized Gaussian weight. -/
def gaussianWeights (σ T r : ℕ) : List ℕ :=
  (List.range (2*T+1)).map (fun i => integerExpNegative (gaussianMagnitude σ T i) (T^2+1) r)

def scalarGaussianOffset (σ T r ticket : ℕ) : ℕ :=
  let ws := gaussianWeights σ T r
  weightedChoice ws (ticket % ws.sum)

end PPSLattice

namespace PPSLattice.FiniteCoins

abbrev SkEncInput := ℕ × ℕ × Str × Str × ℕ × Str

/-- The same input code as the mission's efficient skEnc requirement. -/
def skEncInputCode (x : SkEncInput) : Str :=
  BeyondDS.tup [encNat x.1,encBin x.2.1,x.2.2.1,x.2.2.2.1,encBin x.2.2.2.2.1,x.2.2.2.2.2]

noncomputable def construction46SkEncFromHardwire (K : Str → RestrictedDec.Circuit)
    (F : SEPRF) (G : Garb) (hardwire : SkEncInput → PMF Str) (a : SkEncInput) : PMF Str :=
  let msk := BeyondDS.untup a.2.2.2.1
  (hardwire a).bind fun w => (G.circGarb (msk.getD 1 []) (K w)).bind fun Ct =>
    (AvgPHETH.uniformDist a.1).map fun nonce =>
      BeyondDS.tup [nonce,xorStr (F.eval (msk.getD 0 []) nonce) Ct]

noncomputable def pairLaw (p q : PMF Str) : PMF Str :=
  p.bind fun x => q.map fun y => BeyondDS.tup [x,y]

/-- Use a balanced self-delimiting product of the six independent random input fields. -/
noncomputable def hardwireRandomWords (secret error projection smudge tags padding : PMF Str) : PMF Str :=
  pairLaw (pairLaw (pairLaw secret error) (pairLaw projection smudge)) (pairLaw tags padding)

/-- Format the independent random fields in the exact order of the source Figure 1 hardwired
circuit description. The first input is the honest PPS argument code, and the second comprises
the compiled dimension/modulus fields and sampled state. -/
def assembleHardwiredWords (input parameters coinWords : Str) : Str :=
  let args := BeyondDS.untup input
  let dims := BeyondDS.untup parameters
  let words := BeyondDS.untup coinWords
  let left := BeyondDS.untup (words.getD 0 [])
  let se := BeyondDS.untup (left.getD 0 [])
  let pe := BeyondDS.untup (left.getD 1 [])
  let tr := BeyondDS.untup (words.getD 1 [])
  BeyondDS.tup [args.getD 0 [],args.getD 1 [],dims.getD 0 [],dims.getD 1 [],
    args.getD 2 [],se.getD 0 [],se.getD 1 [],pe.getD 0 [],pe.getD 1 [],tr.getD 0 [],
    args.getD 4 [],args.getD 5 [],tr.getD 1 []]

abbrev GaussianRequest := ℕ × ℕ × ℕ × ℕ

/-- Gaussian width in binary, with unary cutoff, precision, and number of ticket bits. -/
def gaussianRequestCode (a : GaussianRequest) : Str :=
  BeyondDS.tup [encBin a.1,encNat a.2.1,encNat a.2.2.1,encNat a.2.2.2]

/-- Finite Gaussian approximation backed by the dyadic weighted cumulative distribution. -/
noncomputable def finiteGaussian (σ T r b : ℕ) : PMF ℤ :=
  (AvgPHETH.uniformDist b).map (fun w => (scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ))

def sampleCode (a : ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1, encBin a.2]

/-- The finite-coin law whose output is the binary code of the reduction modulo the range size. -/
noncomputable def sampleLaw (a : ℕ × ℕ) : PMF Str :=
  (AvgPHETH.uniformDist (Nat.clog 2 a.2 + a.1)).map (fun w => encBin (decBin w % a.2))

abbrev MatrixInput := ((ℕ × ℕ) × ℕ) × ℕ

def matrixCode (cfg : MatrixInput) : Str :=
  BeyondDS.tup [BeyondDS.tup [sampleCode cfg.1.1, encNat cfg.1.2], encNat cfg.2]

structure PreparedSkEnc where
  lam : ℕ
  q : ℕ
  n : ℕ
  m : ℕ
  width : ℕ
  chi : ℕ
  chit : ℕ
  B : ℕ
  cutoff : ℕ
  precision : ℕ
  tickets : ℕ
  paddingRange : ℕ

def SecretInput (a : PreparedSkEnc) : (ℕ × ℕ) × ℕ × ℕ := ((a.lam,a.q),a.n,a.q)
def ErrorInput (a : PreparedSkEnc) : GaussianRequest × ℕ × ℕ :=
  ((a.chi,a.cutoff,a.precision,a.tickets),a.width,a.q)
def ProjectionInput (a : PreparedSkEnc) : MatrixInput := (((a.lam,a.q),a.lam),a.n)
def SmudgeInput (a : PreparedSkEnc) : (ℕ × ℕ × ℕ) × ℕ × ℕ := ((a.lam,a.m,a.chit),a.lam,a.q)
def TagInput (a : PreparedSkEnc) : (ℕ × ℕ × ℕ) × ℕ × ℕ := ((a.lam,a.q,a.B),a.lam,a.q)
def PaddingInput (a : PreparedSkEnc) : (ℕ × ℕ) × ℕ := ((a.lam,a.paddingRange),a.width+a.n*a.lam+a.lam)

def tripleCode (a : ℕ × ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2]

def vecCode {ι : Type} (f : ι → Str) (x : ι × ℕ × ℕ) : Str :=
  BeyondDS.tup [BeyondDS.tup [f x.1,encNat x.2.1],encBin x.2.2]

def paddingCode (a : (ℕ × ℕ) × ℕ) : Str := BeyondDS.tup [sampleCode a.1,encNat a.2]

def PreparedSkEnc.code (a : PreparedSkEnc) : Str :=
  BeyondDS.tup [vecCode sampleCode (SecretInput a),vecCode gaussianRequestCode (ErrorInput a),
    matrixCode (ProjectionInput a),vecCode tripleCode (SmudgeInput a),vecCode tripleCode (TagInput a),
    paddingCode (PaddingInput a),BeyondDS.tup [encNat a.n,encBin a.q]]

noncomputable def finiteSecret (a : ℕ × ℕ) : PMF ℤ :=
  (AvgPHETH.uniformDist (Nat.clog 2 a.2+a.1)).map (fun w => (decBin w % a.2 : ℕ))

noncomputable def tagInt (a : ℕ × ℕ × ℕ) : PMF ℤ :=
  (finiteGuardTag a.2.1 a.2.2 a.1).map fun z => (z.val : ℤ)

noncomputable def encodedResidues {ι : Type} (law : ι → PMF ℤ) (a : ι × ℕ × ℕ) : PMF Str :=
  (iidVec (law a.1) a.2.1).map fun z => encVec a.2.2 (fun i => (z i : ZMod a.2.2))

noncomputable def preparedHardwireLaw (prep : SkEncInput → PreparedSkEnc) (a : SkEncInput) : PMF Str :=
  let p := prep a
  let randoms := hardwireRandomWords (encodedResidues finiteSecret (SecretInput p))
    (encodedResidues (fun a : GaussianRequest => finiteGaussian a.1 a.2.1 a.2.2.1 a.2.2.2) (ErrorInput p))
    ((finiteMatrix p.q p.lam p.n p.lam).map (encMat p.q))
    (encodedResidues (fun a : ℕ × ℕ × ℕ => finiteSmudging a.2.1 a.2.2 a.1) (SmudgeInput p))
    (encodedResidues tagInt (TagInput p))
    ((iidVec (sampleLaw (p.lam,p.paddingRange)) (p.width+p.n*p.lam+p.lam)).map fun w => BeyondDS.tup (List.ofFn w))
  randoms.map (assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat p.n,encBin p.q]))

def rawParams (a : ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1,encBin a.2]

def countCutoff (lam chi : ℕ) := 2*chi^2+lam
def countPrecision (lam cutoff : ℕ) := 4*(lam+cutoff+1)
def countTickets (lam r : ℕ) := 2*r+lam

/-- Choose concrete finite Gaussian clocks and all Figure 1 field counts from the source
Construction 4.6 parameters. At zero recipients the two potentially unconstrained unary
parameters are set to zero. -/
def sourcePreparedSkEnc (P : Params) (a : SkEncInput) : PreparedSkEnc :=
  let lam := a.1
  let N := a.2.1
  let n := if N = 0 then 0 else P.n lam N
  let chi := if N = 0 then 0 else P.chi lam N
  let q := P.q lam N
  let k := Nat.clog 2 q
  let m := n*k
  let d := Nat.clog 2 N*m
  let T := countCutoff lam chi
  let r := countPrecision lam T
  ⟨lam,q,n,m,d,chi,P.chit lam N,P.B lam N,T,r,countTickets lam r,2^(k+lam)/q⟩

noncomputable def construction46FiniteSkEnc (P : Params) (K : Str → RestrictedDec.Circuit) (F : SEPRF)
    (G : Garb) : SkEncInput → PMF Str :=
  construction46SkEncFromHardwire K F G (preparedHardwireLaw (sourcePreparedSkEnc P))

noncomputable def finiteConstruction46 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb) : PPS :=
  { construction46 P K sC H F G with
    gsetup := construction46FiniteGSetup P
    skEnc := fun lam N crs msk i mu => construction46FiniteSkEnc P K F G (lam,N,crs,msk,i,mu) }

end PPSLattice.FiniteCoins


