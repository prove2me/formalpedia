-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.MatrixRepresentation.mat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:42.76753+00:00
-- url     : https://prove2.me/submissions/fcd41d27-73ae-41bd-bc5c-8f6022343df6

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRepUpqMatrixFunction
import Theorems.hex_b5.hex_84.Thm_GlobalTheory_PsCo_PcEF_MatrixRepresentation_range_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.MatrixRepresentation
variable {n : ℕ} (ε : Fin n → Bool) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
namespace GlobalTheory.PsCo.PcEF.MatrixRepresentation
theorem _root_.solution (g : Formalism.REAL.UJ ε) : mat ε g ∈ Formalism.MainNotions.S.UJset ε := range_mat ε ▸ ⟨g, rfl⟩
end GlobalTheory.PsCo.PcEF.MatrixRepresentation
