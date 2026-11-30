-- Prove2me | solution 1 for GlobalTheory.T.symmetricChain_oneLatticeClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:11:31.675282+00:00
-- url     : https://prove2.me/submissions/ea08737a-4cec-4b80-bb22-86cd97881c0e

import Mathlib
import Definitions.hex_33.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainOneLatticeClass
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_d4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainOneLatticeClassStatement
import Theorems.hex_f9.hex_30.Thm_GlobalTheory_SymChain_LatClass_oneClass_symChain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (s κ : ℕ) (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t], S.OneClass t ν := by
  first | exact @GlobalTheory.SymChain.LatClass.oneClass_symChain | exact GlobalTheory.SymChain.LatClass.oneClass_symChain | (intros; apply GlobalTheory.SymChain.LatClass.oneClass_symChain <;> assumption)
end _root_.GlobalTheory.T
