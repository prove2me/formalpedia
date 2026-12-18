-- Prove2me | solution 1 for GlobalTheory.HTGlue.isFilLiftV_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:49:04.943815+00:00
-- url     : https://prove2.me/submissions/fa7f39fa-6633-4ae9-a43f-5b745474246e

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
import Definitions.hex_a8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsLiftOrderActionHodgeSummandStatement
import Definitions.hex_4d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsPolarisationBundleLiftStatement
import Definitions.hex_dc.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftLieOfHodgeSummandLieStatement
import Definitions.hex_5e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieMultiplicitySquareZeroLiftStatement
import Definitions.hex_75.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPrimeToPLevelLiftSquareZeroStatement
import Definitions.hex_ee.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandAdmissibleStableStatement
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandIsotropicStatement
import Definitions.hex_4c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftHodgeSummandCrystallineLieStatement
import Definitions.hex_01.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsComplCrystalGluedHodgeGraphFiltrationStatement
import Definitions.hex_26.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffReductionGluedFiltrationStatement
import Definitions.hex_f9.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphOrderStableOfDirectionsStatement
import Definitions.hex_fa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphIsotropicOfDirectionsStatement
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphLieConditionOfDirectionsStatement
import Definitions.hex_a0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqZeroLiftRealisingKs
import Definitions.hex_db.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsDeRhamPairing
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsGluedFirstOrderDeformation
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_5b.hex_fd.Thm_GlobalTheory_HTGlue_exists_mem_glueFil
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
namespace GlobalTheory.HTGlue
theorem _root_.solution {k : Type} [Field k] {d : ℕ} {A₀ : Over (Sp k)} [GrpObj A₀] (hA : IsAbelianScheme A₀)
    {A : Over (Sp (TrivSqZeroExt k (Fin d → k)))} [GrpObj A] {i : A₀.left ⟶ A.left}
    (h : IsGrpPullback A₀ A (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom) i)
    (f : Fin d → (HdR A₀ →ₗ[k] HdR A₀))
    (hh : liftFil (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) h = GlobalTheory.HTGlue.glueFil A₀ f) {x : HdR A₀}
    (hx : x ∈ Fil A₀) : GlobalTheory.FODef.IsFilLiftV h x (LinearMap.pi fun j => f j x) := by
  obtain ⟨e, he, hc⟩ := GlobalTheory.HTGlue.exists_mem_glueFil A₀ hA f hx
  exact ⟨e, hh ▸ he, hc⟩
end GlobalTheory.HTGlue
