-- Prove2me | solution 1 for GlobalTheory.LocM.AllPrimesCheck.xn_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:00.399753+00:00
-- url     : https://prove2.me/submissions/33af3b19-e8b0-4c38-8922-9bd3db8eea87

import Mathlib
import Definitions.hex_6e.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocStOfLoc
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomAppHomOfRestrictImage
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChtTrueYEta
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_d2.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullbackAndTensorModule
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictionPoincareBundle
import Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostUnitAddConjEqOne
import Definitions.hex_85.hex_00.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackPtC
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_9c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocalization
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
import Theorems.hex_90.hex_f8.Thm_Formalism_L2_Geo_plL_ne
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_60.hex_b3.Thm_GlobalTheory_LocM_locStOf_loc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.AllPrimesCheck
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
variable (F : StFam S κ) (cts : Ats S κ)
namespace GlobalTheory.LocM.AllPrimesCheck
theorem _root_.solution (hp : p.Prime) : Function.Injective ((locStOf F cts).loc p).Xn := by
  haveI := Fact.mk hp
  rw [locStOf_loc]
  intro n m h
  obtain ⟨v⟩ := plL_ne D p
  have h1 := ((cts p v).B.lvl (some n)).2.2.1
  have h2 := ((cts p v).B.lvl (some m)).2.2.1
  have h3 : ((cts p v).B.X (some n)).i.l.A = ((cts p v).B.X (some m)).i.l.A :=
    congrArg (fun Z : (cts p v).Mdl => Z.i.l.A) (congrFun h v)
  rw [h1, h2] at h3
  exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left κ.l.A_pos h3)
end GlobalTheory.LocM.AllPrimesCheck
