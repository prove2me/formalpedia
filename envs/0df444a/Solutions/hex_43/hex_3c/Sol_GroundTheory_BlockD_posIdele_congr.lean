-- Prove2me | solution 1 for GroundTheory.BlockD.posIdele_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:05.077129+00:00
-- url     : https://prove2.me/submissions/8cdb2839-ad13-4e6f-a0c0-402fd0d04c8b

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_be.hex_c3.Def_GroundTheory_IdeleRoots_ClassicalIdeles_ExistsPosBoundsOfIsCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GroundTheory GroundTheory.BlockD
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.BlockD
theorem _root_.solution {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : ρ = ρ') :
    (posIdele ρ hρ : IdeleGroup K) = posIdele ρ' hρ' := by
  subst h
  rfl
end GroundTheory.BlockD
