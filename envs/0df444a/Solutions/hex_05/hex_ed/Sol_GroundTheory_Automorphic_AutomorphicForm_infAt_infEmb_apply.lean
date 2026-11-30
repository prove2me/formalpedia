-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.infAt_infEmb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:02:29.423164+00:00
-- url     : https://prove2.me/submissions/fad17ee3-32be-4dfb-8b70-5f8edb97d0e9

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_51.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_infEmb
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (x : archGroup K n) (w : InfinitePlace K) (a b : Fin n) :
    Reduction.infAt w (infEmb K n x) a b =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
        (mat ((x : (ArchMatrix K n)ˣ) : ArchMatrix K n) a b) w := by
  show (AdelicGLn.infiniteEquiv K n (AdelicGLn.prodEquiv K n (infEmb K n x)).1) w a b = _
  rw [prodEquiv_infEmb]
  rfl
end GroundTheory.Automorphic.AutomorphicForm
