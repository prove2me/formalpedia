-- Prove2me | solution 1 for GlobalTheory.LocComb.trans_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:29:24.582512+00:00
-- url     : https://prove2.me/submissions/64fef474-645a-4a9c-8eca-c08fd18c4c66

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverse
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_bf.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantOfTsupport
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHeisenbergCombinationSplitPlaceDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocComb
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
omit [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
namespace GlobalTheory.LocComb
theorem _root_.solution {Φ : Matrix Y Y' k → ℂ} (hΦ : Φ ∈ SB (Matrix Y Y' k)) (x : Matrix Y Y' k) :
    (fun t => Φ (t + x)) ∈ SB (Matrix Y Y' k) :=
  ⟨hΦ.1.comp_continuous (continuous_add_const x), hΦ.2.comp_homeomorph (Homeomorph.addRight x)⟩
end GlobalTheory.LocComb
