-- Prove2me | Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
-- name    : Section5Verified_HermiteProposalProfile
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-07T15:55:46.327654+00:00
-- url     : https://prove2.me/theorems/b492c47a-e9fd-5a2b-879a-54d9c88c78ce
-- title:
--   Explicit compact Hermite proposal
-- statement:
--   The proposal keeps a fixed bulk fraction of the turning-point interval using a quintic cutoff. It uses the exact wave for the finitely many low degrees and the signed elementary oscillatory profile for the remaining degrees.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, Lemmas 20–23

import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions

open Complex
set_option autoImplicit false

namespace Section5Verified.HermiteProposal

noncomputable def posPow (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x^n else 0

noncomputable def ramp (x : ℝ) : ℝ :=
  10*posPow 3 x-15*posPow 4 x+6*posPow 5 x
    - (10*posPow 3 (x-1)+15*posPow 4 (x-1)+6*posPow 5 (x-1))

noncomputable def cutoff (r s x : ℝ) : ℝ :=
  1-ramp ((x^2-r^2)/(s^2-r^2))

noncomputable def bulkLambda (k : ℕ) : ℝ := k+1/2

noncomputable def bulkP (lam x : ℝ) : ℝ := Real.sqrt (lam-x^2/4)

noncomputable def bulkAngle (lam x : ℝ) : ℝ :=
  x/2*bulkP lam x+lam*Real.arcsin (x/(2*Real.sqrt lam))

noncomputable def bulkPolar (k : ℕ) : ℂ :=
  ((-1:ℝ)^(k/2):ℂ) * (if k%2=0 then 1 else I)

noncomputable def bulkWindow (k : ℕ) : ℝ → ℝ :=
  cutoff ((8/5)*Real.sqrt (bulkLambda k)) ((9/5)*Real.sqrt (bulkLambda k))

noncomputable def bulkTrial (k : ℕ) (x : ℝ) : ℝ :=
  (Complex.exp (-(bulkAngle (bulkLambda k) x:ℂ)*I)*bulkPolar k).re /
    Real.sqrt (bulkP (bulkLambda k) x)

noncomputable def bulkProfile (K k : ℕ) (x : ℝ) : ℝ :=
  bulkWindow k x*(if k < K then section5_hermite_wave k x else bulkTrial k x)

end Section5Verified.HermiteProposal


