-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.isProperHom_unipAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:51:26.529776+00:00
-- url     : https://prove2.me/submissions/b0043609-1a93-4372-ba78-09435dbacdfa

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
import Theorems.hex_ee.hex_87.Thm_GroundTheory_Automorphic_CuspidalProjection_unipAt_add
import Theorems.hex_aa.hex_74.Thm_GroundTheory_Automorphic_CuspidalProjection_continuous_unipAt
import Theorems.hex_dd.hex_60.Thm_GroundTheory_Automorphic_CuspidalProjection_continuous_unipCoord
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Automorphic_CuspidalProjection_unipCoord_unipAt
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution : IsProperHom (unipAt (K := K) n r v) where
  continuous := continuous_unipAt v
  map_add := unipAt_add v
  isCompact_preimage _ hC :=
    (hC.image (continuous_unipCoord v)).of_isClosed_subset
      (hC.isClosed.preimage (continuous_unipAt v)) fun y hy => ⟨_, hy, unipCoord_unipAt v y⟩
end GroundTheory.Automorphic.CuspidalProjection
