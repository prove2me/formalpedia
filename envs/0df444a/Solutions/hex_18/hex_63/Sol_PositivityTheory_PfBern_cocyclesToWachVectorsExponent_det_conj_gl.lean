-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.det_conj_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:58:44.327137+00:00
-- url     : https://prove2.me/submissions/3edaf098-29ef-43e6-8a0b-e1e5f45a05df

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Theorems.hex_be.hex_1a.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_det_conj_val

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.cocyclesToWachVectorsExponent
theorem _root_.solution {m : ℕ} (h x : GL (Fin m) k) :
    (((h * x * h⁻¹ : GL (Fin m) k)) : Matrix (Fin m) (Fin m) k).det = (x : Matrix (Fin m) (Fin m) k).det := by
  rw [Units.val_mul, Units.val_mul, det_conj_val]
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
