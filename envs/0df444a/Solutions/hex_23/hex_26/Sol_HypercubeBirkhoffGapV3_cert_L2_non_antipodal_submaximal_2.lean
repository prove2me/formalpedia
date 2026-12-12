-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.cert_L2_non_antipodal_submaximal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:37:57.500568+00:00
-- url     : https://prove2.me/submissions/c76a218c-07d2-4176-9b58-9fb83e64f88a

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution :
    let σ  : Nat → Int := fun _ => 1
    let σ' : Nat → Int := fun _ => -1
    let τ  : Nat → Int := fun j => if j = 0 then 1 else -1
    let τ' : Nat → Int := fun j => if j = 0 then -1 else 1
    hypercubeCrossExp σ σ' σ σ' 2 = 8 ∧
    hypercubeCrossExp σ σ' τ τ' 2 = 0 := by
  decide
