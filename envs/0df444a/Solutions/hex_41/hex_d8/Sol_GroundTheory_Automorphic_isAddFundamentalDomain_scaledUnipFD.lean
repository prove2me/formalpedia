-- Prove2me | solution 1 for GroundTheory.Automorphic.isAddFundamentalDomain_scaledUnipFD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:27.201214+00:00
-- url     : https://prove2.me/submissions/62f1c598-8356-41b8-8136-7199d62bce67

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_90.hex_61.Thm_GroundTheory_Automorphic_measurableSet_scaledUnipFD
import Theorems.hex_d7.hex_bf.Thm_GroundTheory_Automorphic_existsUnique_vadd_mem_scaledUnipFD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {r M : ℕ}
namespace GroundTheory.Automorphic
theorem _root_.solution (hM : 0 < M) :
    IsAddFundamentalDomain (unipLattice K n r) (scaledUnipFD K n r M) (unipMeasure K n r) :=
  IsAddFundamentalDomain.mk' measurableSet_scaledUnipFD.nullMeasurableSet
    (existsUnique_vadd_mem_scaledUnipFD hM)
end GroundTheory.Automorphic
