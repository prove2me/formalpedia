-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.archMatrixEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:33:20.766476+00:00
-- url     : https://prove2.me/submissions/cbd1c4c8-7bc6-4d01-acfb-a13cc788a107

import Mathlib
import Definitions.hex_8f.hex_44.Def_GroundTheory_AutomorphicForms_GKModules_GKModule
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (M : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) (a b : Fin n) :
    (archMatrixEquiv K n M : Matrix (Fin n) (Fin n) (mixedSpace K)) a b =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (M a b) :=
  rfl
end GroundTheory.Automorphic.AutomorphicForm
