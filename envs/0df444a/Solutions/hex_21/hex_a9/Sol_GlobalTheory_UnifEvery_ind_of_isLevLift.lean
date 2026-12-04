-- Prove2me | solution 1 for GlobalTheory.UnifEvery.ind_of_isLevLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:02.279963+00:00
-- url     : https://prove2.me/submissions/876d6f64-086f-4db9-aded-dfc40503e575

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
import Theorems.hex_04.hex_d6.Thm_GlobalTheory_UnifEvery_iA_add
import Theorems.hex_03.hex_8d.Thm_GlobalTheory_UnifEvery_iA_one
import Theorems.hex_09.hex_7e.Thm_GlobalTheory_UnifEvery_finVec_smul
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_UnifEvery_smul_mem_idl
import Theorems.hex_cf.hex_fd.Thm_GlobalTheory_UnifEvery_mem_levSet_one
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_UnifEvery_stab_latGHat
import Theorems.hex_ac.hex_54.Thm_GlobalTheory_UnifEvery_exists_split
import Theorems.hex_56.hex_77.Thm_GlobalTheory_UnifEvery_iota_mem
import Theorems.hex_23.hex_6e.Thm_GlobalTheory_UnifEvery_nsmul_mem_idl
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
theorem _root_.solution (hι : LatEmb V ι) {γ : LevGrp Dw l} {κ : GA D V} (h : IsLevLift l V ι γ κ) :
    Ind V l ι γ κ := by
  have h1 : κ ∈ IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V 1 := mem_levSet_one.2 ⟨h.1, fun z hz => by
    have : (finHom V κ).1 *ᵥ z ∈ gLat V κ := ⟨z, hz, rfl⟩
    rwa [h.2.1] at this⟩
  refine ⟨h1, fun a => ?_⟩
  obtain ⟨m, hm, c, hc, e⟩ := exists_split l
  have e0 : (l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)).mkQ (c • liftLa γ a) =
      γ ((l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)).mkQ (c • a)) := by
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearEquiv.map_smul, liftLa_spec]
  obtain ⟨w, hw, e1⟩ := h.2.2 (c • a) (Submodule.smul_mem_smul hc Submodule.mem_top) (c • liftLa γ a)
    (Submodule.smul_mem_smul hc Submodule.mem_top) e0
  have h0 := nsmul_mem_idl (l := l) hw
  rw [← e1, ι.map_smul, ι.map_smul, finVec_smul, finVec_smul, Matrix.mulVec_smul, ← smul_sub] at h0
  have h2 := add_mem (smul_mem_idl hm (sub_mem (stab_latGHat h1 (iota_mem hι a)) (iota_mem hι (liftLa γ a)))) h0
  rw [← add_smul, ← iA_add, e, iA_one, one_smul] at h2
  exact h2
end GlobalTheory.UnifEvery
