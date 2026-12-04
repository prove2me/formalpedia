-- Prove2me | solution 1 for GlobalTheory.UnifEvery.iota_mem_idl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:49.598275+00:00
-- url     : https://prove2.me/submissions/f7095033-4561-4174-ac52-921028e87d68

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDeterminantCongruentElement
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalVectorMemIdealCompletedLatticeIffStatement
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLatticeCongruence
import Definitions.hex_a0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAutomorphismModHalfLevelStatement
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_47.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOneOfCovolumeIdentity
import Theorems.hex_d2.hex_bc.Thm_GlobalTheory_UnifEvery_map_smul_top
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ad.hex_39.Thm_GlobalTheory_T_rationalVector_mem_ideal_completedLattice_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} (l : Level H)
variable {l} {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)}
namespace GlobalTheory.UnifEvery
theorem _root_.solution (hι : LatEmb V ι) {I : Ideal (𝓞 D.host.E)} (hI : I ≠ ⊥) (a : Dw.La) :
    finVec V (ι a) ∈ idl V I ↔ a ∈ I • (⊤ : Submodule (𝓞 D.host.E) Dw.La) := by
  refine (GlobalTheory.T.rationalVector_mem_ideal_completedLattice_iff D V I hI (ι a)).trans ?_
  rw [← map_smul_top hι]
  exact ⟨fun ⟨b, hb, e⟩ => hι.1 e ▸ hb, fun h => ⟨a, h, rfl⟩⟩
end GlobalTheory.UnifEvery
