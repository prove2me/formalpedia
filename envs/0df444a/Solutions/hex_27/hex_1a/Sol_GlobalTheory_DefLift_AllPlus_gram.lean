-- Prove2me | solution 1 for GlobalTheory.DefLift.AllPlus.gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:52:34.673128+00:00
-- url     : https://prove2.me/submissions/347fe049-4ff7-4887-a628-b2a3e5e28721

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DefLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable {M : DSModel V S}
namespace GlobalTheory.DefLift
namespace AllPlus
theorem _root_.solution (h : AllPlus M) (τ : D.what₂.Tau) : gramAt D V τ = (M.fr τ)ᴴ * M.fr τ := by
  rw [← M.fr_gram τ, h.jm, Matrix.mul_one]
end AllPlus
end GlobalTheory.DefLift
