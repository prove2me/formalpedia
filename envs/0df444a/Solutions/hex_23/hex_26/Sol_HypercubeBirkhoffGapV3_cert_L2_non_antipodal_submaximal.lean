-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.cert_L2_non_antipodal_submaximal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:36:44.421199+00:00
-- url     : https://prove2.me/submissions/2be86891-1052-4905-a0d4-686e6235799f

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3
theorem solution :
    let σ  : Nat → Int := fun _ => 1
    let σ' : Nat → Int := fun _ => -1
    let τ  : Nat → Int := fun j => if j = 0 then 1 else -1
    let τ' : Nat → Int := fun j => if j = 0 then -1 else 1
    hypercubeCrossExp σ σ' σ σ' 2 = 8 ∧
    hypercubeCrossExp σ σ' τ τ' 2 = 0 := by
  intro σ σ' τ τ'
  decide
