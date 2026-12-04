-- Prove2me | solution 1 for GlobalTheory.ChainOnto.FlagModel.steps_of_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:16:38.613466+00:00
-- url     : https://prove2.me/submissions/3ac6585c-d3d9-4b95-9385-3a7434fb2d6b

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
theorem _root_.solution (W : GlobalTheory.Core.Rk.Tower D) (hW : W.Is) (hQ : W.Q () = ∅) :
    (∀ k, k + 1 < D.R.m → (stepY W k).Is (k + 1)) ∧ (stepX W).Is D.R.m := by
  refine ⟨fun k hk => ⟨hW.ωY k hk, ⟨W.xiR (), W.vac k, ?_⟩, hW.ptY k hk, hW.ItY k hk, hW.ioY k (by omega)⟩,
    ⟨hW.ωX, ⟨W.xiR (), W.vacX, ?_⟩, hW.ptX, hW.ItX, hW.ioX⟩⟩
  · have := hW.vY k hk
    rw [hQ] at this
    exact this
  · have := hW.vX
    rw [hQ] at this
    exact this
end GlobalTheory.ChainOnto.FlagModel
