-- Prove2me | solution 1 for GlobalTheory.UnitarySplit.dense_rat_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:40:09.308682+00:00
-- url     : https://prove2.me/submissions/f9c56fda-be67-4c70-ae11-cd14c74ad854

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Theorems.hex_18.hex_fe.Thm_GlobalTheory_UnitarySplit_continuous_infPart
import Theorems.hex_9e.hex_f3.Thm_GlobalTheory_UnitarySplit_cInf_infPart
import Theorems.hex_a7.hex_61.Thm_GlobalTheory_UnitarySplit_infPart_inf
import Theorems.hex_a0.hex_90.Thm_GlobalTheory_WeightRealExt_dense_rat_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.UnitarySplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.UnitarySplit
theorem _root_.solution : Dense {k : infU E n | ∃ γ ∈ ratU E n, cInf k.1 = cInf γ} := by
  intro k
  rw [← infPart_inf k]
  refine closure_mono ?_ (image_closure_subset_closure_image continuous_infPart
    ⟨k.1, GlobalTheory.WeightRealExt.dense_rat_fin k.1, rfl⟩)
  rintro _ ⟨_, ⟨γ, hγ, g, hg, rfl⟩, rfl⟩
  refine ⟨γ, hγ, ?_⟩
  have hg' : cInf g = 1 := hg
  rw [cInf_infPart, map_mul, hg', mul_one]
end GlobalTheory.UnitarySplit
