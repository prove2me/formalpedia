-- Prove2me | solution 1 for GlobalTheory.LocM.AllPrimesCheck.over_induces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:33.794165+00:00
-- url     : https://prove2.me/submissions/6831298c-8374-4f8e-ac06-f34ab2d58990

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
import Theorems.hex_ad.hex_92.Thm_GlobalTheory_ShFam_Pad_placeW_over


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
namespace GlobalTheory.LocM.AllPrimesCheck
theorem _root_.solution {cts : Ats S κ} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} (h : cts.Over jC)
    (p : ℕ) [Fact p.Prime] (v : PlL D p) (hj : JcPin D p v (jC p v)) (x : D.what₂.LL) :
    ((κ.e x : κ.c.F) : ℂ) ∈ (cts p v).W ↔ v.1.valuation D.what₂.LL x ≤ 1 := by
  rw [h p v, κ.e_emb]
  exact (GlobalTheory.ShFam.Pad.placeW_over D p v _ hj).2 x
end GlobalTheory.LocM.AllPrimesCheck
