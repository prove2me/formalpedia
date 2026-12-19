-- Prove2me | Definitions.hex_14.hex_ed.Def_DerivativeChainContinuation_Sixth10TwoIdentitiesPart0
-- name    : DerivativeChainContinuation_Sixth10TwoIdentitiesPart0
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:36:25.029752+00:00
-- url     : https://prove2.me/theorems/14eddf55-5cd2-4d51-8d6e-db63442f1dd4
-- title:
--   Sixth10TwoIdentitiesPart0 exact polynomial certificate
-- statement:
--   For every complex t, sixth10TwoQ(t) times sixth10G(t,sixth10TwoP(t)) equals minus sixth10TwoC0(t). This is the unchanged original identity0.
-- source:
--   Original compiler-range source coefficient tables and newly kernel-checked exact rational polynomial product certificates

import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_be.hex_36.Def_DerivativeChainContinuation_Sixth10TwoIdentity0Graph
import Definitions.hex_88.hex_63.Def_DerivativeChainContinuation_Sixth10TwoIdentity0ProductLo
import Definitions.hex_1a.hex_d5.Def_DerivativeChainContinuation_Sixth10TwoIdentity0ProductHi

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
theorem sixth10Two_identity_0 (t : ℂ) : sixth10TwoQ t*sixth10G t (sixth10TwoP t)=-sixth10TwoC0 t := by
  rw [sixth10Two_identity0_graph_certificate]
  have hq : sixth10TwoQ t = sixth10TwoIdentity0QLo t + t^17*sixth10TwoIdentity0QHi t := by
    simp [sixth10TwoQ,sixth10TwoQCoeffs,sixth10TwoIdentity0QLo,sixth10TwoIdentity0QHi,Fin.sum_univ_succ]
    push_cast
    ring
  rw [hq,add_mul,mul_assoc,sixth10Two_identity0_product_lo,sixth10Two_identity0_product_hi]
  simp [sixth10TwoC0,sixth10TwoC0Coeffs,sixth10TwoIdentity0ProductLo,sixth10TwoIdentity0ProductHi,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


