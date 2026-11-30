-- Prove2me | Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
-- name    : CityLWE_DecisionExperiment
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-27T19:32:34.753062+00:00
-- url     : https://prove2.me/theorems/aa3ef3fb-347f-555f-94b8-4d190ddead42
-- title:
--   Decision LWE for an arbitrary modular error law
-- statement:
--   The real challenge is the public marginal of the joint search experiment. The ideal challenge gives an independently uniform matrix and label vector of the same shape. Decision hardness requires that the absolute difference of the two acceptance probabilities be negligible for every valid uniform probabilistic polynomial-time distinguisher and every unary polynomial-time sample schedule.
-- source:
--   Cryptology City, Learning with errors, Assumption and Search LWE. https://cryptology.city/Assumptions/learning-with-errors

import Definitions.hex_5d.hex_fd.Def_CityLWE_SearchExperiment

set_option autoImplicit false
open QAlgorithms.Complexity PPSLattice

namespace CityLWE

noncomputable def uniformTranscript (q n m : ℕ) : PMF (Transcript q n m) :=
  (uniformMat q n m).bind fun A =>
    (iidVec (uniformZq q) m).map fun labels => (A, labels)

noncomputable def decisionAccept (q n m param : ℕ)
    (D : RestrictedDec.Adversary) (views : PMF (Transcript q n m)) : ℝ :=
  ((views.bind fun ab =>
    (D.activate param [] (BeyondDS.tup [encMat q ab.1, encVec q ab.2])).map
      fun output => output.2.headD false) true).toReal

noncomputable def decisionAdvantage (q n m param : ℕ) (χ : PMF (ZMod q))
    (D : RestrictedDec.Adversary) : ℝ :=
  |decisionAccept q n m param D ((joint q n m χ).map Prod.snd) -
   decisionAccept q n m param D (uniformTranscript q n m)|

def DecisionHard (dim modulus : ℕ → ℕ)
    (error : (t : ℕ) → PMF (ZMod (modulus t))) : Prop :=
  ∀ m : ℕ → ℕ, PolyTimeOn (fun t : ℕ => encNat t) (fun t => encNat (m t)) →
    ∀ D : RestrictedDec.Adversary, D.Valid →
      NoisyOWMPC.Negligible fun t =>
        decisionAdvantage (modulus t) (dim t) (m t) t (error t) D

end CityLWE


