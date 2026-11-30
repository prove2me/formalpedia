-- Prove2me | solution 1 for GroundTheory.Automorphic.eq_natCast_mul_of_mem_scaledUnipFD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:27.807179+00:00
-- url     : https://prove2.me/submissions/501e4bc1-3740-4d02-9205-3c451a032bd0

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_25.hex_ba.Thm_GroundTheory_Automorphic_mem_scaledUnipFD
import Theorems.hex_64.hex_a2.Thm_GroundTheory_Automorphic_algebraMap_inv_mul_natCast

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
theorem _root_.solution (hM : 0 < M) {X : UPos n r → 𝔸[K]}
    (hX : X ∈ scaledUnipFD K n r M) (p : UPos n r) :
    X p = (M : 𝔸[K]) * (algebraMap K 𝔸[K] ((M : K)⁻¹) * X p) ∧
      algebraMap K 𝔸[K] ((M : K)⁻¹) * X p ∈ GroundTheory.Global.fundamentalSet K := by
  refine ⟨?_, mem_scaledUnipFD.1 hX p⟩
  rw [← mul_assoc, mul_comm (M : 𝔸[K]), algebraMap_inv_mul_natCast hM, one_mul]
end GroundTheory.Automorphic
