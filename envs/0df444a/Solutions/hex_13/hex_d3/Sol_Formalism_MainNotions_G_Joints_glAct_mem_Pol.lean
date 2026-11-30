-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.glAct_mem_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:09:30.534484+00:00
-- url     : https://prove2.me/submissions/8282883f-89d9-4dc9-b644-69fcb13d74c9

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_f1.hex_db.Thm_Formalism_MainNotions_G_Joints_polProj_mem
import Theorems.hex_60.hex_42.Thm_Formalism_MainNotions_G_Joints_polProj_of_mem
import Theorems.hex_1f.hex_52.Thm_Formalism_MainNotions_G_Joints_polProj_glAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution [Fintype ι] (d : ι → ℕ) (LL : Letters ι) (S : Set ι) (a b : Fin r)
    (F : MvPolynomial (ι × Fin r) K) (hF : F ∈ Pol K r d) : glAct K LL S a b F ∈ Pol K r d := by
  have h := polProj_glAct d LL S a b F
  rw [polProj_of_mem d F hF] at h
  rw [← h]
  exact polProj_mem d _
end Formalism.MainNotions.G.Joints
