-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Box.at_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:37:20.986142+00:00
-- url     : https://prove2.me/submissions/990e1e56-0edb-4b07-a0dc-91ff4f8fb1fa

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
variable {T : Module.End ℂ ((κ → AF F) → ℂ)} {g : (κ → AF F) × (κ → AF F) → (κ → AF F) × (κ → AF F)}
namespace GlobalTheory.ThK.Dbl.Box
theorem _root_.solution (x : κ → mixedEmbedding.mixedSpace F) : At (evI F) (pt x (0 : κ → Af F)) := fun s hs => by
  have h1 : s.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.1 hs
  funext i
  refine Prod.ext ?_ ?_
  · show s.1 * _ = 0
    rw [h1, zero_mul]
  · show s.2 * 0 = 0
    rw [mul_zero]
end GlobalTheory.ThK.Dbl.Box
