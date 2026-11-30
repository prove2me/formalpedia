-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.Pp_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:58:04.064762+00:00
-- url     : https://prove2.me/submissions/1153daea-22f5-436e-b997-3bb8ed69a2c5

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_64.hex_6b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_ind
import Theorems.hex_0d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_mapA_smul
import Theorems.hex_1f.hex_0f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_map__pow_c5b715685b4b
import Theorems.hex_7e.hex_f9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_map_6412686cd07c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution {T T' : LocLat G Qp LL O} (f : LatHom T.L T'.L) (hT : IsCrys PD T.ρ)
    (hT' : IsCrys PD T'.ρ) (c : ZMod n) (e : ℕ) :
    ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c e, W.map f y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T' c e := by
  refine Pp_ind W T c e _ (by rw [map_zero]; exact (Formalism.MainNotions.ArcLiftingSetup.Pp W T' c e).zero_mem)
    (fun x y hx hy => by rw [map_add]; exact (Formalism.MainNotions.ArcLiftingSetup.Pp W T' c e).add_mem hx hy)
    (fun x hx => by rw [map_neg]; exact (Formalism.MainNotions.ArcLiftingSetup.Pp W T' c e).neg_mem hx) ?_
  intro a ha x hx
  rw [mapA_smul, map_φpow]
  exact Pp_gen W T' c e ha (InNΔi_map W f hT hT' c hx)
end Formalism.MainNotions.UnusedSlot80.Relay2
