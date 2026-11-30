-- Prove2me | solution 1 for Formalism.L2.SG.LocVol.locTieX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:05:12.487083+00:00
-- url     : https://prove2.me/submissions/a6c2584a-c30c-497f-8007-40abcdbba2d5

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVol
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Classical
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.LocVol
theorem _root_.solution (w : D.what₂.Word) (h1 : LocCompatX X ψ w) (h2 : PrimX X w) : LocTieX X ψ w := by
  intro v
  refine ⟨X.measG_norm.2.2.2.1 v, (X.measW_norm w).2.2.2.2.2.2.2.1 v, h1 v, h2 v⟩
end Formalism.L2.SG.LocVol
