-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.ULim.scal_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:35:52.498867+00:00
-- url     : https://prove2.me/submissions/5338569e-d8b0-4d6f-a436-0361d461aa10

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Theorems.hex_79.hex_a9.Thm_UpperTheory_V_AlgebraTools_ULim_mk_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {ι R : Type} [CommRing R] (F : Filter ι) (I : ℕ → Ideal R)
  (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
namespace UpperTheory.V.AlgebraTools
namespace ULim
theorem _root_.solution (r : R) (x : ULim F I M) : ULim.scal F I M (fun _ => r) x = r • x := by
  obtain ⟨p, rfl⟩ := ULim.mk_surjective F I M x
  rfl
end ULim
end UpperTheory.V.AlgebraTools
