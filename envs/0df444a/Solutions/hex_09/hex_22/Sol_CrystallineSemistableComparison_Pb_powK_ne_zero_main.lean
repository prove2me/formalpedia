-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.powK_ne_zero_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:40:35.624487+00:00
-- url     : https://prove2.me/submissions/fef9fe30-652e-4295-ac1a-97195b4f4821

import Mathlib
import Definitions.hex_77.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKNeZeroOf
import Definitions.hex_92.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeometricGenericComponents
import Definitions.hex_4c.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidStmt
import Definitions.hex_ed.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExact
import Definitions.hex_98.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowTop
import Theorems.hex_76.hex_e8.Thm_CrystallineSemistableComparison_Pb_firstChern_local_exact
import Theorems.hex_f7.hex_fb.Thm_CrystallineSemistableComparison_Pb_geo_setup
import Theorems.hex_a4.hex_7a.Thm_CrystallineSemistableComparison_Pb_powK_ne_zero_of
import Theorems.hex_78.hex_78.Thm_CrystallineSemistableComparison_Pb_resid_alg
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [ConnectedSpace X] (d : ℕ) [SmoothOfRelativeDimension d q] (D : E.LineData X) (hD : IsTautologicalLine q D) (c : HdR q 2)
    (hc : IsFirstChernDeRham q D c) : powK q c d ≠ 0 :=
  powK_ne_zero_of (by intro K _ _ X q _ n _ N i hci hiq; exact geo_setup q n N i hci hiq) resid_alg
    (by intro K _ X N _ q D i hD m e y hy s Λ; exact firstChern_local_exact q D i hD y hy s Λ) q d D hD c hc
end CrystallineSemistableComparison.Pb
