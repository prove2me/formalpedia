-- Prove2me | solution 1 for Formalism.L2.Pj.int_exists_smul_mem_latW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:53.350251+00:00
-- url     : https://prove2.me/submissions/5de69d12-ca72-47ac-90f3-25b2601992df

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_db.hex_5d.Thm_Formalism_L2_Pj_exists_smul_mem_base_lattice
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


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
theorem _root_.solution (hP : Formalism.BasicNotions.FactPrincipalDatum) (D : D7) (j : ℕ) (v : (D.sp.W j).V) :
    ∃ s ∈ nonZeroDivisors (𝓞 D.host.E), s • v ∈ latW D j := by
  obtain ⟨α, hα, hαA⟩ := exists_ne_zero_mem_isInteger (AA_ne_zero hP D)
  obtain ⟨t, ht, htv⟩ := exists_smul_mem_base_lattice D j v
  refine ⟨α * t, mul_mem (mem_nonZeroDivisors_of_ne_zero hα) ht, ?_⟩
  rw [mul_smul, ← algebraMap_smul D.host.E α]
  exact Submodule.subset_span ⟨_, hαA, _, htv, rfl⟩
end Formalism.L2.Pj
