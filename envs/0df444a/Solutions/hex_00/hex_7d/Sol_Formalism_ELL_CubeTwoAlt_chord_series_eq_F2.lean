-- Prove2me | solution 1 for Formalism.ELL.CubeTwoAlt.chord_series_eq_F2
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:41:05.399093+00:00
-- url     : https://prove2.me/submissions/9da5e11c-3ae5-4313-b283-97c052f48951

import Definitions.hex_c3.hex_cd.Def_Formalism_EllipticTorsion_CoeffRing
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
import Definitions.hex_95.hex_41.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ExistsUnitFactor
import Definitions.hex_9d.hex_27.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSubst
import Definitions.hex_c6.hex_d5.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSeries
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_fb.hex_92.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsHomDef
import Definitions.hex_e6.hex_64.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsTwo
import Definitions.hex_92.hex_86.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_CubeTwo
import Theorems.hex_3b.hex_e2.Thm_Formalism_ELL_CubeTwoAlt_w_eq_X_cube_mul_unit
import Theorems.hex_16.hex_13.Thm_Formalism_ELL_CubeTwoAlt_wU_cc
import Theorems.hex_79.hex_85.Thm_Formalism_ELL_WeierstrassChordSeries_chord
import Theorems.hex_07.hex_46.Thm_Formalism_ELL_WeierstrassChordSeries_constantCoeff_formalSum
import Theorems.hex_51.hex_a8.Thm_Formalism_ELL_WeierstrassCoordinateSubstitution_eq_of_xy
import Theorems.hex_63.hex_27.Thm_Formalism_ELL_wSeriesSubstUnique_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.CubeTwoAlt
open WeierstrassChordSeries
variable {K : Type u} [Field K]
local notation "cc" => MvPowerSeries.constantCoeff
variable {W : WeierstrassCurve K} {w : PowerSeries K}
namespace Formalism.ELL.CubeTwoAlt
theorem _root_.solution (hw : WFixed W w) {F : MvPowerSeries (Fin 2) K} (hF0 : cc F = 0)
    (hch : ChordAt W w (MvPowerSeries.X 0) (MvPowerSeries.X 1) F) : F = WeierstrassChordSeries.F2 W w := by
  have h2 := chord wSeriesSubstUnique_holds.{u} hw
  dsimp only [ChordAt] at hch h2
  exact WeierstrassCoordinateSubstitution.eq_of_xy (w_eq_X_cube_mul_unit hw) (wU_cc hw) F (WeierstrassChordSeries.F2 W w) hF0 (constantCoeff_formalSum hw)
    (hch.1.trans h2.1.symm) (hch.2.trans h2.2.symm)
end Formalism.ELL.CubeTwoAlt
