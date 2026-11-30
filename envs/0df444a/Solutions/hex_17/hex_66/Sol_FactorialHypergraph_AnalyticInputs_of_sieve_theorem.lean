-- Prove2me | solution 1 for FactorialHypergraph.AnalyticInputs.of_sieve_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:35:31.391604+00:00
-- url     : https://prove2.me/submissions/66afba72-0481-4b40-916b-6ea89f102a4e

import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
import Theorems.hex_56.hex_30.Thm_FactorialHypergraph_AnalyticInputs_of_smallCofactorSieve
import Theorems.hex_4a.hex_04.Thm_FactorialHypergraph_smallCofactorSieve_of_inputs


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
namespace AnalyticInputs
theorem _root_.solution (hs : UpperBoundSieveDimOne) : AnalyticInputs :=
  AnalyticInputs.of_smallCofactorSieve (smallCofactorSieve_of_inputs hs)
end AnalyticInputs
end FactorialHypergraph
