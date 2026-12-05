-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Facts.hasCentralChar_prodIrr_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:59:48.258038+00:00
-- url     : https://prove2.me/submissions/4dcaa30a-80eb-48d1-ad8a-e73b0fc2fe9c

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdQuotGenericOfStdSubGeneric
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_c8.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterTheta_HasCentralCharCompThetaW
import Theorems.hex_a2.hex_9b.Thm_GlobalTheory_CentralSupport_hasCentralChar_multiProd_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Facts
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (x y : IrrGL k) (N : ℕ) (hd : ∑ a, (![x, y] a).1 = N) (ω ω' : kˣ →* ℂˣ)
    (hx : HasCentralChar x.rep ω) (hy : HasCentralChar y.rep ω') :
    HasCentralChar (prodIrr ![x, y] hd) (ω * ω') := by
  have key := GlobalTheory.CentralSupport.hasCentralChar_multiProd_prod
    (stdBlocks (fun a : Fin 2 => (![x, y] a).fst) hd) (fun a : Fin 2 => (![x, y] a).rep) ![ω, ω']
    (by
      intro a
      fin_cases a
      · exact hx
      · exact hy)
  rw [Fin.prod_univ_two] at key
  exact key
