-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.nabUniq_of_chartIndep2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:06.016831+00:00
-- url     : https://prove2.me/submissions/bba450a0-49ec-4965-a8cd-530d33170a9c

import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatIndep
import Definitions.hex_4f.hex_42.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndNab
import Theorems.hex_05.hex_ff.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndNab_thValAt_iff
import Theorems.hex_94.hex_b1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_thExprUniq_of_chartIndep2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open CIndNab
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hC : ChartIndepSt2) {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) : NabUniq Xo c := by
  intro _ nab nab' h h' a n _
  have hU := thExprUniq_of_chartIndep2 hC
  refine Set.ext fun f => ⟨?_, ?_⟩
  · rintro ⟨x, P, hP, hf⟩
    exact ⟨x, P, hP, fun p y => (thValAt_iff Xo c hU nab nab' h h' y x a P hP _).1 (hf p y)⟩
  · rintro ⟨x, P, hP, hf⟩
    exact ⟨x, P, hP, fun p y => (thValAt_iff Xo c hU nab nab' h h' y x a P hP _).2 (hf p y)⟩
end Formalism.MainNotions.ModuliIntegralCharts.H1
