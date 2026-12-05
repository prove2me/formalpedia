-- Prove2me | solution 1 for GlobalTheory.T.coordinateLattice_selfDual_isFullRank
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:49:46.611057+00:00
-- url     : https://prove2.me/submissions/b79af336-046e-47d3-a4e9-01bd34836506

import Mathlib
import Definitions.hex_25.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeSelfDualIsFullRank
import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeSelfDualIsFullRankStatement
import Theorems.hex_7d.hex_f9.Thm_GlobalTheory_St_G_coordLat_isLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D), IsLat ((VS D).L0.comap ((Fintype.linearCombination D.host.E X.bas).restrictScalars (𝓞 D.host.E))) := by
  first | exact @GlobalTheory.St.G.coordLat_isLat | exact GlobalTheory.St.G.coordLat_isLat | (intros; apply GlobalTheory.St.G.coordLat_isLat <;> assumption)
