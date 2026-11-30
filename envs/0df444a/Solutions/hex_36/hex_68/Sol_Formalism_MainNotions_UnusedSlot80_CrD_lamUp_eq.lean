-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.CrD.lamUp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:46:41.213936+00:00
-- url     : https://prove2.me/submissions/4c1bb1e5-ec0e-45d6-a6e0-c4824e69daa2

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
import Definitions.hex_3f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_StageStep
import Definitions.hex_83.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineFiltrationAntitone
import Theorems.hex_df.hex_96.Thm_Formalism_MainNotions_UnusedSlot80_LevC_hs_succ
import Theorems.hex_69.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_LevC_ps_succ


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.CrD
theorem _root_.solution (A : ArcP n) (c' : ZMod n) (e : ℕ) :
    Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e = ∏ s ∈ Finset.range e,
      ps W (s + 1) ^ A.Hs (c' + ((e + 1 : ℕ) : ZMod n)) (e + 1) (s + 1) := by
  unfold Formalism.MainNotions.UnusedSlot80.LevC.LamUp abelian₂
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_pow, ← Formalism.MainNotions.UnusedSlot80.LevC.ps_succ, Formalism.MainNotions.UnusedSlot80.LevC.hs_succ]
  congr 2
  push_cast; ring
end Formalism.MainNotions.UnusedSlot80.CrD
