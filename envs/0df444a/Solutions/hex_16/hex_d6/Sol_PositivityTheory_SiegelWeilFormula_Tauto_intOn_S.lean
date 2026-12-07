-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Tauto.intOn_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:03.587491+00:00
-- url     : https://prove2.me/submissions/bbdd4bb5-a292-4cba-82ae-0f2a72c34ceb

import Definitions.hex_e1.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ThetaSumSRat
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_45.hex_e5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_BlockForm
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SiegelAll
import Definitions.hex_e5.hex_6e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FundamentalDomainFiniteVolume
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_46.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistributionStatement
import Definitions.hex_c7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpaceStatement
import Definitions.hex_7d.hex_08.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ExistsLth
import Theorems.hex_b4.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Tauto_cpt
import Theorems.hex_19.hex_42.Thm_PositivityTheory_SiegelWeilFormula_Tauto_cont_S
import Theorems.hex_42.hex_7d.Thm_PositivityTheory_SiegelWeilFormula_Tauto_bdd_S
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tauto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Tauto
theorem _root_.solution (hS : GlobalTheory.Published.SiegelSetUnitary) (hP : TPar) (hT : TTheta) (d : SD σ) {Ψ : d.Fn} (hΨ : Ψ ∈ d.sch) :
    IntegrableOn (fun g => thetaSum F (d.S g Ψ)) d.D d.μ := by
  obtain ⟨C, hC⟩ := bdd_S hS hP hT d hΨ
  exact Measure.integrableOn_of_bounded (M := C) ((cpt hS d).fin d.μ d.D d.ok.haar d.ok.dom).ne
    (cont_S d hΨ).aestronglyMeasurable (Eventually.of_forall hC)
end PositivityTheory.SiegelWeilFormula.Tauto
