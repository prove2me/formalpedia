-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.isTr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:02:44.399414+00:00
-- url     : https://prove2.me/submissions/135ceb4d-d71c-4f3c-8719-45644a98ed09

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_cc.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_good_to
import Theorems.hex_c9.hex_50.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_M_pos
import Theorems.hex_49.hex_b1.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solOK_of_sol
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj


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
noncomputable section
open Classical
noncomputable section
open Classical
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
theorem _root_.solution (T : LocLat G Qp LL O) (hC : Ctx W T) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c : ZMod n)
    (hM : 2 * A.G₀ ≤ (PD.p - 1) * A.M PD.p) {w τ : W.DD T}
    (hτ : Formalism.MainNotions.ArcLiftingSetup.InFP W T c A.j W.π₀ τ)
    (hG : Good W T c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) w τ)
    {d : ℕ} (b : Fin d → W.DD T) (cf : ℕ → Fin d → LL) (hb : Formalism.MainNotions.LiftingTheory.IsFrameΔ W T c b)
    (hsol : Formalism.MainNotions.LiftingTheory.IsSol W T c b (W.γ T w - w) cf) (hc0 : cf 0 = 0) (κ : ℕ)
    (y : ℕ → Fin d → O) (hy : ∀ r < A.M PD.p, ∀ m, algebraMap O LL (y r m) = (PD.p : LL) ^ κ * cf r m) :
    Formalism.MainNotions.ArcLiftingSetup.IsTr W A T c w τ := by
  have hS := solOK_of_sol W T hC.inj hC.hπ c b hb _ cf hsol hc0 (A.M PD.p) (M_pos A _) κ y hy
  obtain ⟨κ', hκ'⟩ := good_to W T hC c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) hM hG hS
  exact ⟨hτ, d, b, cf, hb, hsol, hc0, κ, κ', y, hy, hκ'⟩
end Formalism.MainNotions.UnusedSlot80.Relay2
