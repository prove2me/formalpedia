-- Prove2me | solution 1 for CrystallineSemistableComparison.cstSmooth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:54:10.077121+00:00
-- url     : https://prove2.me/submissions/4efe8519-3acd-4521-92d1-94c3e5f763b8

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_7a.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Development
import Definitions.hex_0b.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiMain
import Definitions.hex_4e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_admitted
import Definitions.hex_7a.hex_74.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_DualOf
import Definitions.hex_bb.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_Geo
import Definitions.hex_2c.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_Bock
import Definitions.hex_ee.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_EqZeroOfCast
import Definitions.hex_7b.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SecMapZero
import Definitions.hex_34.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOf
import Theorems.hex_1c.hex_09.Thm_CrystallineSemistableComparison_etSide
import Theorems.hex_92.hex_41.Thm_CrystallineSemistableComparison_Adic_IsSys_compat
import Theorems.hex_af.hex_68.Thm_CrystallineSemistableComparison_RelDim_uniq
import Theorems.hex_d5.hex_08.Thm_CrystallineSemistableComparison_adm
import Theorems.hex_80.hex_4d.Thm_CrystallineSemistableComparison_fac
import Theorems.hex_21.hex_cc.Thm_CrystallineSemistableComparison_inj
import Theorems.hex_42.hex_72.Thm_CrystallineSemistableComparison_phi
import Theorems.hex_f9.hex_78.Thm_CrystallineSemistableComparison_pre
import Theorems.hex_74.hex_12.Thm_CrystallineSemistableComparison_smooth_of
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_CompanionTheory_BaseAcris_main
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_CompanionTheory_ContFn_main
import Theorems.hex_33.hex_80.Thm_GlobalTheory_CompanionTheory_FilMul_main
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
import Theorems.hex_b6.hex_32.Thm_GlobalTheory_CompanionTheory_PerfFil_Expand_main
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_SecRules_main
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_CompanionTheory_TensOne_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution (gL : GlueL) (gE : GlueE) (gB : GlueB) (hF : PeriodRingFacts) (hR : BcrisRegularPeriodRing) (hC : BcrisPeriodFacts) (hX : ResEx)
    (hI : ZIn) (h : Chapters) : CstSmooth := by
  have hS : SeamS := by
    intro l _ K _
    obtain ⟨Amp, h1, h2, h3, h4⟩ := h.p l K
    obtain ⟨β, β₁, e⟩ := gB l K Amp (h.main l) (h.compat l) (h.c1 l)
    obtain ⟨r⟩ := hX l K
    obtain ⟨F⟩ := h4 r
    refine ⟨dat Amp, ⟨gL l K Amp (h.compatH l) (h.rin l) h.uniq h1 h2, gE l K Amp (h.et l K), ⟨β⟩, h3⟩, ?_⟩
    rw [← e] at F
    have := fac l K _ _ _ _ _ β β₁ F
    rwa [(hC l K r).2] at this
  obtain ⟨h1, h2⟩ := smooth_of hF hR pre inj adm etSide hI hS
  refine ⟨h1, h2, ?_⟩
  intro l _ K _ r
  obtain ⟨Amp, h1, h2, ⟨κ⟩, h4⟩ := h.p l K
  obtain ⟨β, β₁, e⟩ := gB l K Amp (h.main l) (h.compat l) (h.c1 l)
  obtain ⟨F⟩ := h4 r
  obtain ⟨ε⟩ := gE l K Amp (h.et l K)
  rw [← e] at F
  exact phi l K _ _ _ _ _ (hF l K) (hC l K r).1 (etSide hI l K).1 (gL l K Amp (h.compatH l) (h.rin l) h.uniq h1 h2) ε β β₁ κ F
end CrystallineSemistableComparison
