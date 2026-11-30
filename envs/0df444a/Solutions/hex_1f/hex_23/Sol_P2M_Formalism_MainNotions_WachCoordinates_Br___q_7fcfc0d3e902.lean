-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WachCoordinates_Br___q_7fcfc0d3e902
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:13:27.759058+00:00
-- url     : https://prove2.me/submissions/542a8043-500d-43d6-9a41-91d621fa0a9b

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hR : Ring9 W) : ιOf hR (baseIdOf hR).Bs.q = qP₁ W := by
  show ιOf hR (PowerSeries.X + PowerSeries.C ((PD.p : ℕ) : O)) = W.π₀₁ + ((PD.p : ℕ) : PowerSeries O)
  rw [map_add, ιOf_X, map_natCast, map_natCast]
end Formalism.MainNotions.WachCoordinates.Br
