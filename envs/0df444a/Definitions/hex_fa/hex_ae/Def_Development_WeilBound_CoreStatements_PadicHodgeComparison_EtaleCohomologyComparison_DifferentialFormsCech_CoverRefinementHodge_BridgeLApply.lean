-- Prove2me | Definitions.hex_fa.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_BridgeLApply
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_BridgeLApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:49:24.653513+00:00
-- url     : https://prove2.me/theorems/faae4343-7a7a-55aa-9e8f-0621e75ec094
-- title:
--   Bridge LApply
-- statement:
--   Definitions and structural lemmas for Bridge LApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/BridgeLApply.lean

import Mathlib
import Definitions.hex_c1.hex_a1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_NeedPf
import Definitions.hex_17.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_RowSurjZ
import Definitions.hex_73.hex_7b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_InjectiveSequenceLift
import Theorems.hex_cd.hex_d8.Thm_CrystallineSemistableComparison_Pb_cov_ex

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
open CategoryTheory AlgebraicGeometry GlobalTheory.CechDR GlobalTheory.HodgeCoh
namespace CrystallineSemistableComparison.Om.Nt2
open CrystallineSemistableComparison.Om.Glob CrystallineSemistableComparison.Om.Cech
def covX {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] [IsProper q] : Pb.Cov q :=
  Classical.choice ((Pb.cov_ex q).1 inferInstance)
end CrystallineSemistableComparison.Om.Nt2


