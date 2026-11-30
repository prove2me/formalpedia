-- Prove2me | solution 1 for FactorialHypergraph.fq_le_cube
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:00.264617+00:00
-- url     : https://prove2.me/submissions/6a661c9e-db6d-47c5-bf58-3fb129e92ff5

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N : ℕ} (hN : 4 ≤ N) : fq N ≤ N ^ 3 := by
  simp only [fq]
  nlinarith [hN, sq_nonneg N]
end FactorialHypergraph
