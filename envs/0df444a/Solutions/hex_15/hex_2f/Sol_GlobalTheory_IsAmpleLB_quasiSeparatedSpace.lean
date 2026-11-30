-- Prove2me | solution 1 for GlobalTheory.IsAmpleLB.quasiSeparatedSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:45:17.790374+00:00
-- url     : https://prove2.me/submissions/2a2545c2-378c-4714-ba5f-3309a55d633d

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_6b.hex_da.Thm_GlobalTheory_IsAmpleLB_exists_cover
import Theorems.hex_e6.hex_6f.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_inf
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
namespace IsAmpleLB
theorem _root_.solution (h : IsAmpleLB L) : QuasiSeparatedSpace X := by
  obtain ⟨n, -, N, s, hs, ha⟩ := h.exists_cover
  refine quasiSeparatedSpace_iff_forall_affineOpens.2 fun U V => ?_
  have hL := isLB_lbPow h.isLB n
  have e : ((U : X.Opens) ∩ (V : X.Opens) : Set X) =
      ⋃ i, ((nonzeroLocus (s i) ⊓ U : X.Opens) : Set X) ∩ ((nonzeroLocus (s i) ⊓ V : X.Opens) : Set X) := by
    refine Set.Subset.antisymm (fun y hy => ?_) (Set.iUnion_subset fun i y hy => ⟨hy.1.2, hy.2.2⟩)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨i, ⟨hi, hy.1⟩, ⟨hi, hy.2⟩⟩
  rw [e]
  exact isCompact_iUnion fun i => (ha i).isQuasiSeparated _ _ (fun _ hy => hy.1) (nonzeroLocus (s i) ⊓ U).isOpen
    (isAffineOpen_nonzeroLocus_inf hL (s i) U.2).isCompact (fun _ hy => hy.1) (nonzeroLocus (s i) ⊓ V).isOpen
    (isAffineOpen_nonzeroLocus_inf hL (s i) V.2).isCompact
end IsAmpleLB
end GlobalTheory
