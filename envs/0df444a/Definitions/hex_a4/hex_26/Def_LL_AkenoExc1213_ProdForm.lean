-- Prove2me | Definitions.hex_a4.hex_26.Def_LL_AkenoExc1213_ProdForm
-- name    : LL_AkenoExc1213_ProdForm
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T20:59:45.233208+00:00
-- url     : https://prove2.me/theorems/a42654c3-77db-56ad-8206-40a4c83e0951
-- title:
--   $N=p_1+p_2$ with $2p_1p_2+1\in P_k$
-- statement:
--   For natural numbers $k,N$: there are primes $p_1,p_2$ with $p_1+p_2=N$ and $2p_1p_2+1\in P_k$.

import Mathlib
import Definitions.hex_9a.hex_db.Def_LL_AkenoExc1213_InP

namespace LL_AkenoExc1213

noncomputable section

open Real Finset
open scoped ContDiff ArithmeticFunction.vonMangoldt
open scoped Classical

def ProdForm (k N : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = N ∧ InP k (2 * p₁ * p₂ + 1)

end

end LL_AkenoExc1213


