-- Prove2me | solution 2 for UpperTheory.V.AlgebraTools.mem_uNull
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:45:47.359763+00:00
-- url     : https://prove2.me/submissions/e8287a22-be39-4909-ae5e-ffe347f3d238

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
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
variable {F I M}
theorem solution {p : ∀ i, M i} :
    p ∈ uNull F I M ↔ ∀ j, ∀ᶠ i in F, p i ∈ (I j • ⊤ : Submodule R (M i)) := by 
  exact Iff.rfl
