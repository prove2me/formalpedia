-- Prove2me | Definitions.hex_39.hex_2e.Def_PPSLattice_UniformPRF
-- name    : PPSLattice_UniformPRF
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T01:51:00.74925+00:00
-- url     : https://prove2.me/theorems/392e4eb2-a5b1-538d-98dd-6dc93a104d33
-- title:
--   Uniform adaptive pseudorandom function security
-- statement:
--   Uniform adaptive chosen-input pseudorandomness for a family of functions keyed by n-bit words, with variable-length inputs and n+1-bit outputs. The same probabilistic polynomial-time reactive adversary has access either to a randomly keyed family member or to a lazy uniformly random function that repeats its previous response at each repeated address. Its distinguishing advantage must be negligible.
-- source:
--   Goldreich, Goldwasser, and Micali, How to Construct Random Functions, Journal of the ACM 33(4), 1986, https://doi.org/10.1145/6490.6503. Uniform adversary syntax from the mission’s RestrictedDec.Adversary.

import Definitions.hex_42.hex_0d.Def_PPSLattice_PointAndPermuteGarb

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.UniformPRF

open GarbRows

inductive Move
  | query (q : Str)
  | finish (b : Bool)

def decodeMove (o : Str) : Move :=
  let fs := BeyondDS.untup o
  if fs.getD 0 [] = [false] then .query (fs.getD 1 [])
  else .finish ((fs.getD 1 []).headD false)

abbrev Memo := List (Str × Str)

/-- Lazily expose a uniform random function with n+1-bit range. Existing queries return
the same sampled response, including repeated variable-length addresses. -/
noncomputable def randomResponse (n : ℕ) (seen : Memo) (q : Str) : PMF (Memo × Str) :=
  match seen.lookup q with
  | some word => PMF.pure (seen,word)
  | none => (AvgPHETH.uniformDist (n+1)).map (fun word => ((q,word)::seen,word))

noncomputable def oracleRun (A : RestrictedDec.Adversary) (n : ℕ)
    (step : Memo → Str → PMF (Memo × Str)) : ℕ → Memo → Str → Str → PMF Bool
  | 0, _, _, _ => PMF.pure false
  | k+1, seen, state, input =>
    (A.activate n state input).bind fun r =>
      match decodeMove r.2 with
      | .finish b => PMF.pure b
      | .query q => (step seen q).bind fun t => oracleRun A n step k t.1 r.1 t.2

noncomputable def realGame (F : PRFFamily) (A : RestrictedDec.Adversary) (n : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (Label n)).bind fun key =>
    oracleRun A n (fun seen q => PMF.pure (seen,List.ofFn (F n key q))) (A.p.eval n+1) [] [] []

noncomputable def idealGame (A : RestrictedDec.Adversary) (n : ℕ) : PMF Bool :=
  oracleRun A n (randomResponse n) (A.p.eval n+1) [] [] []

/-- Adaptive chosen-input pseudorandomness in the mission's uniform adversary model and
with an unbounded bit-string domain and a fixed n+1-bit range. -/
noncomputable def Secure (F : PRFFamily) : Prop :=
  ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun n =>
    |((realGame F A n) true).toReal-((idealGame A n) true).toReal|

end PPSLattice.UniformPRF


