-- Prove2me | Definitions.hex_d9.hex_95.Def_OptLindbladSim_Amplification
-- name    : OptLindbladSim_Amplification
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:18.441486+00:00
-- url     : https://prove2.me/theorems/d995f42d-fe22-5edd-a16c-b7065a38b071
-- title:
--   Oblivious amplitude amplification: U_amp = −V(2Π_in − I)V†(2Π_out − I)V (84)
-- statement:
--   For a unitary $V$ and isometries $\iota_{\rm in},\iota_{\rm out}$, with $\Pi_{\rm in}=\iota_{\rm in}\iota_{\rm in}^\dagger$ and $\Pi_{\rm out}=\iota_{\rm out}\iota_{\rm out}^\dagger$: $U_{\rm amp}=-V(2\Pi_{\rm in}-I)V^\dagger(2\Pi_{\rm out}-I)V$ (84).
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Section 7.1, (84), p. 29

import Definitions.hex_a8.hex_21.Def_OptLindbladSim_Model

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Section 7.1, (84), p. 29: oblivious amplitude
amplification for isometries, `U_amp = −V(2Π_in − I)V†(2Π_out − I)V` with `Π_in = ι_in ι_in†` and
`Π_out = ι_out ι_out†`.
-/

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- `U_amp = −V(2Π_in − I)V†(2Π_out − I)V` (84). -/
def Uamp {W a b : Type} [Fintype W] [Fintype a] [Fintype b] [DecidableEq W]
    (V : Op W) (ιin : Matrix W a ℂ) (ιout : Matrix W b ℂ) : Op W :=
  -(V * ((2 : ℂ) • (ιin * ιinᴴ) - 1) * Vᴴ * ((2 : ℂ) • (ιout * ιoutᴴ) - 1) * V)

end OptLindbladSim


