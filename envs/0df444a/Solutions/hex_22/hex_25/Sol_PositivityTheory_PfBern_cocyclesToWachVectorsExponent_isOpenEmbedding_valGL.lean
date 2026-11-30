-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.isOpenEmbedding_valGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:54:57.057653+00:00
-- url     : https://prove2.me/submissions/34cdf005-c985-4933-a9cc-452237219487

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k] {m : ℕ}
variable [T2Space k]
namespace PositivityTheory.PfBern.cocyclesToWachVectorsExponent
theorem _root_.solution :
    IsOpenEmbedding (Units.val : GL (Fin m) k → Matrix (Fin m) (Fin m) k) where
  toIsEmbedding := isEmbedding_valGL
  isOpen_range := by
    rw [range_valGL]
    exact isOpen_ne_fun (continuous_id.matrix_det) continuous_const
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
