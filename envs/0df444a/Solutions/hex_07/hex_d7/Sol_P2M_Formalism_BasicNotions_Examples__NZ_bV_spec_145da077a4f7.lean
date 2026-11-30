-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_bV_spec_145da077a4f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:29.899247+00:00
-- url     : https://prove2.me/submissions/26a3a82e-d8dd-46bd-b724-f5956bd6f703

import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v : Fin P.nV) (s : Fin (P.n' v)) :
    IsWeightBasis Kf (P.m + 1) (P.m + 1) (nuV P v s) (bV P v s) (fun i => rowWt i.1) :=
  (sSBasis Kf (P.m + 1) (P.m + 1) (nuV P v s)).choose_spec.1
end Formalism.BasicNotions.Examples₂.NZ
