-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.tot_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:24:38.264703+00:00
-- url     : https://prove2.me/submissions/87c46dc2-7ad8-4943-82c7-3d2a034c4ff6

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_54.hex_8a.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tot_N__b3c30dd050d7
import Theorems.hex_f5.hex_84.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_X
import Theorems.hex_45.hex_47.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_smul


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
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (C : Coord W I T) (M : ℕ) (z : ZMod n → C.V)
    (hz : ∀ i, z i ∈ Formalism.ExponentWindows.E.sm (PowerSeries.X ^ M) ((latOf C).N i)) :
    tot C z ∈ mulSet W T (W.π₀ ^ M) (W.NΔ T) := by
  have h : ∀ i, ∃ x ∈ (latOf C).N i, (PowerSeries.X ^ M : PowerSeries O) • x = z i := fun i => hz i
  choose x hx hxz using h
  refine ⟨tot C x, tot_NΔ C x hx, ?_⟩
  have : z = (PowerSeries.X ^ M : PowerSeries O) • x := by
    funext i
    exact (hxz i).symm
  rw [this, tot_smul, map_pow, I.d_X]
end Formalism.MainNotions.WachCoordinates.Br
