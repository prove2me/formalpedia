-- Prove2me | solution 1 for Formalism.L2.Pj.isLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:51:35.269786+00:00
-- url     : https://prove2.me/submissions/9b38a610-8aa7-4d04-8a3b-a0ff87a945e1

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_ff.hex_7f.Thm_Formalism_L2_Pj_isUnit_end
import Theorems.hex_03.hex_20.Thm_Formalism_L2_Pj_int_exists_smul_mem_latW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarModuleHost
namespace Formalism.L2.Pj
theorem _root_.solution (hP : Formalism.BasicNotions.FactPrincipalDatum) (D : D7) (j : ℕ) :
    IsLocalizedModule (nonZeroDivisors (𝓞 D.host.E)) (latW D j).subtype where
  map_units s := isUnit_end s
  surj v := by
    obtain ⟨s, hs, hsv⟩ := int_exists_smul_mem_latW hP D j v
    exact ⟨(⟨_, hsv⟩, ⟨s, hs⟩), rfl⟩
  exists_of_eq h := ⟨1, by rw [one_smul, one_smul]; exact Subtype.ext h⟩
end Formalism.L2.Pj
