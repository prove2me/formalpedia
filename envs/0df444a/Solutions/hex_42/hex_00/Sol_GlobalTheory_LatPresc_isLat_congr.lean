-- Prove2me | solution 1 for GlobalTheory.LatPresc.isLat_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:42:23.419205+00:00
-- url     : https://prove2.me/submissions/9c9f7c79-08db-4ed5-a6d9-b86affca2eb3

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_91.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSelfDualLatticeWithPrescribedSplitComponenStatement
import Definitions.hex_3f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticePrescribedFinitelyManySplitPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel
open GlobalTheory GlobalTheory.LatPresc
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LatPresc
theorem _root_.solution {p : SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n] (β : Frame p S n)
    {L L' : Lat S} (h : latV S L (· = p.v) = latV S L' (· = p.v)) (Λ : Submodule 𝒪[k] (n → k)) :
    β.IsLat L Λ ↔ β.IsLat L' Λ := by
  unfold Frame.IsLat
  rw [h]
end GlobalTheory.LatPresc
