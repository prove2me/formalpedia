-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.comp_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:19:20.820438+00:00
-- url     : https://prove2.me/submissions/88f80c9f-3e46-49fb-83ca-a906b8726ea8

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IndicatorFunctionIdentity
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.IndefiniteRowSideFullHecke.IndicatorFunctionIdentity
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (InDual)
open scoped Pointwise Topology
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] [T2Space X]
namespace GlobalTheory.FinPl.Comm
theorem _root_.solution {f : A → ℂ} (hf : f ∈ SB A) {p : X → A} {s : A → X} (hp : Continuous p) (hs : Continuous s)
    (h : ∀ x, s (p x) = x) : (fun x => f (p x)) ∈ SB X := by
  have hf' : IsLocallyConstant f ∧ HasCompactSupport f := hf
  change IsLocallyConstant _ ∧ HasCompactSupport _
  refine ⟨hf'.1.comp_continuous hp, ?_⟩
  refine HasCompactSupport.intro (hf'.2.isCompact.image hs) fun x hx => ?_
  by_contra hne
  exact hx ⟨p x, subset_tsupport f hne, h x⟩
end GlobalTheory.FinPl.Comm
