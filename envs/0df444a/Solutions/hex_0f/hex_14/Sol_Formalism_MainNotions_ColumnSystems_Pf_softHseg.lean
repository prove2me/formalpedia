-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.softHseg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T12:51:06.213695+00:00
-- url     : https://prove2.me/submissions/636c229b-49cc-4853-95cf-6a7a62c6f645

import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft
import Theorems.hex_02.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_softH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (C0 CE1 CE2 : ℝ) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) :
    SoftOK S.w (hTop O X (topOdd X j i) ^ ((X.seg C0 CE1 CE2 j).P X.p i)) ((X.seg C0 CE1 CE2 j).P X.p i)
      (EhatT O X (topOdd X j i) ((X.seg C0 CE1 CE2 j).P X.p i))
      (fun l => (X.seg C0 CE1 CE2 j).P X.p i * dgH (topOdd X j i) l) := by
  exact softH S hS (topOdd X j i) _
end Formalism.MainNotions.ColumnSystems.Pf
