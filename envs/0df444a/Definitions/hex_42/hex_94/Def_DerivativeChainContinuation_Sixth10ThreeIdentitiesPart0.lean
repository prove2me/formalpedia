-- Prove2me | Definitions.hex_42.hex_94.Def_DerivativeChainContinuation_Sixth10ThreeIdentitiesPart0
-- name    : DerivativeChainContinuation_Sixth10ThreeIdentitiesPart0
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:40:14.73233+00:00
-- url     : https://prove2.me/theorems/42948aee-1107-4c43-bb2a-7bb6682e9e99
-- title:
--   Sixth10ThreeIdentitiesPart0 exact polynomial certificate
-- statement:
--   For every complex t, sixth10ThreeQ(t) times sixth10G(t,sixth10ThreeP(t)) equals minus sixth10ThreeC0(t). This is the unchanged original identity0.
-- source:
--   Original compiler-range source coefficient tables and newly kernel-checked exact rational polynomial product certificates

import Mathlib
import Definitions.hex_af.hex_a4.Def_DerivativeChainContinuation_Sixth10InversePolynomial
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_92.hex_d9.Def_DerivativeChainContinuation_Sixth10ThreeIdentity0Graph
import Definitions.hex_1d.hex_6f.Def_DerivativeChainContinuation_Sixth10ThreeIdentity0ProductLo
import Definitions.hex_47.hex_a0.Def_DerivativeChainContinuation_Sixth10ThreeIdentity0ProductHi

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
theorem sixth10Three_identity_0 (t : ℂ) : sixth10ThreeQ t*sixth10G t (sixth10ThreeP t)=-sixth10ThreeC0 t := by
  rw [sixth10Three_identity0_graph_certificate]
  have hq : sixth10ThreeQ t = sixth10ThreeIdentity0QLo t + t^17*sixth10ThreeIdentity0QHi t := by
    simp [sixth10ThreeQ,sixth10ThreeQCoeffs,sixth10ThreeIdentity0QLo,sixth10ThreeIdentity0QHi,Fin.sum_univ_succ]
    push_cast
    ring
  rw [hq,add_mul,mul_assoc,sixth10Three_identity0_product_lo,sixth10Three_identity0_product_hi]
  simp [sixth10ThreeC0,sixth10ThreeC0Coeffs,sixth10ThreeIdentity0ProductLo,sixth10ThreeIdentity0ProductHi,Fin.sum_univ_succ]
  push_cast
  ring
end DerivativeChainContinuation


