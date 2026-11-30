-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcF.arcHyp_nOfSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:26:41.85125+00:00
-- url     : https://prove2.me/submissions/fee742ef-131e-4a24-ab95-31a488c08397

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_c3.hex_94.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_pOfSec
import Theorems.hex_c7.hex_2d.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_inFr_lE
import Theorems.hex_eb.hex_35.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_secIn_lE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.ArcF
theorem _root_.solution [IsDomain O] (hO2 : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x)
    (hR : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (hSC : Formalism.MainNotions.UnusedSlot80.ArcC.ArcHyp W (Formalism.MainNotions.UnusedSlot80.ArcC.SecCrit W)) :
    Formalism.MainNotions.UnusedSlot80.ArcC.ArcHyp W (Formalism.MainNotions.UnusedSlot80.ArcC.NOfSec W) := by
  intro hCA h5p A hA c hc e hje hel T hT d b sol hb f hf
  obtain ⟨hfr, κ, hsec⟩ := hf
  obtain ⟨x, hΛx, hrep⟩ := pOfSec W hO2 hR hTr hH hCA h5p A hA _ e hje T hT.1 d b sol hb f hfr
  refine ⟨x, ?_, hrep⟩
  have hrep0 : Formalism.MainNotions.ArcLiftingSetup.RepVV W T (c - ((A.len c : ℕ) : ZMod n)) e (A.M PD.p)
      (Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) e) b sol
      (Formalism.MainNotions.ArcLiftingSetup.lA W ^ 0 • x) fun k => Formalism.MainNotions.ArcLiftingSetup.lE W (A.σ PD.p) * f k := by
    rw [pow_zero, one_smul]; exact hrep
  refine (hSC hCA h5p A hA c hc e hje hel T hT d b sol hb x 0 _ hΛx hrep0
    (fun m => inFr_lE W (hfr m) _)).2 ⟨κ, ?_⟩
  have := secIn_lE W hsec (A.σ PD.p)
  convert this using 2 with k
  ring
end Formalism.MainNotions.UnusedSlot80.ArcF
