-- Prove2me | solution 1 for GlobalTheory.ChainOnto.FlagModel.inFlag_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:16:41.783481+00:00
-- url     : https://prove2.me/submissions/e071d77d-c4b4-4af2-b5d2-00196677cb3a

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevelLawOfPairLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FlagModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : Com D} {s s' : PiLocalization₂ D}
namespace GlobalTheory.ChainOnto.FlagModel
theorem _root_.solution (κ : GA D s.V) :
    s.InFlag κ ↔ Lev.IsLevelLift s.V s.β s.L (rTup s.β s.L (Lev.finE s.V κ)) κ :=
  ⟨fun h => ⟨h.1, h.2, rfl⟩, fun h => ⟨h.1, h.2.1⟩⟩
end GlobalTheory.ChainOnto.FlagModel
