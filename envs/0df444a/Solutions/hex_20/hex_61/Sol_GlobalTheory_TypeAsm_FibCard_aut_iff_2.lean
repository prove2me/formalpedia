-- Prove2me | solution 2 for GlobalTheory.TypeAsm.FibCard.aut_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:27:24.724648+00:00
-- url     : https://prove2.me/submissions/60357e3a-8311-4af5-a24d-7b732aa8c132

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_9a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameClassTermCountLeCardAut
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f2.hex_79.Thm_Formalism_MainNotions_J_mem_gmap
import Theorems.hex_55.hex_32.Thm_GlobalTheory_LoopC_FrEqv_mem_gmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.FibCard
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace GlobalTheory.TypeAsm.FibCard
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {a : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hga : Formalism.HermitianLatticesTheory.gmap a Λ = Λ) (y : (VS D).V) : a.symm y ∈ Λ ↔ y ∈ Λ := by
  rw [← GlobalTheory.LoopC.FrEqv.mem_gmap (Λ := Λ) a y, hga]
end GlobalTheory.TypeAsm.FibCard
