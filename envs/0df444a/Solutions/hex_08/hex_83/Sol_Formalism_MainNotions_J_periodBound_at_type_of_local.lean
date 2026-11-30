-- Prove2me | solution 1 for Formalism.MainNotions.J.periodBound_at_type_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:32:36.593996+00:00
-- url     : https://prove2.me/submissions/3a7678e7-fd45-4410-87d4-3e1a88b6166d

import Definitions.hex_ee.hex_4e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_PerCol
import Definitions.hex_8b.hex_16.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSx
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSy
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Theorems.hex_0e.hex_69.Thm_Formalism_MainNotions_J_sgAtG_of
import Theorems.hex_c3.hex_87.Thm_Formalism_MainNotions_DIV_perColSmul
import Theorems.hex_68.hex_62.Thm_Formalism_MainNotions_WeightDegreeSizes_period_integral_at_typePrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {K : Consts} {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {C1 C2 : ℝ} (hF : L.FDef)
    (hE : ErrDefs D L Xe lev K ce) (hC1 : 0 ≤ C1) (hC : 2 * C1 ≤ ce.g) (h : Formalism.MainNotions.LiftErrorLocal.PropositionCLatticeBound D L Xe C1 C2)
    (hN : Formalism.MainNotions.WeightDegreeSizes.NuInM D L) : PeriodBoundAtTypePrimes D L := by
  intro u w hw hgm φ hφ F hF1 _
  obtain ⟨i, hwi⟩ : ∃ i : Fin 2, D.what₂.places.resChar w = D.host.g i := by
    rcases Finset.mem_insert.1 hgm with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, Finset.mem_singleton.1 h1⟩
  exact Formalism.MainNotions.WeightDegreeSizes.period_integral_at_typePrime h (sgAtG_of hF hE hC1 hC) hN (Formalism.MainNotions.DIV.perColSmul D) u w i hwi hw φ hφ F hF1
end Formalism.MainNotions.J
