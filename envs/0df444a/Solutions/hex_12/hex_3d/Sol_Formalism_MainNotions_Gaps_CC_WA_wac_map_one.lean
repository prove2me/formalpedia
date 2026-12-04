-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_map_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:13.438383+00:00
-- url     : https://prove2.me/submissions/1f630d27-a04b-46ee-87c5-5b136063a8c4

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
variable {E A O : Type} [Field E] [CommRing A] [CommRing O] [IsDomain O]
  {n : Type} [Fintype n] [DecidableEq n]
variable {ι : E →+* A} {σ : E →+* E} {τ : A →+* A} {S : Subring A} {d : O →+* E}
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (ι : E →+* A) : (1 : Matrix n n E).map ι = 1 :=
  Matrix.map_one ι (map_zero ι) (map_one ι)
end Formalism.MainNotions.Gaps.CC.WA
