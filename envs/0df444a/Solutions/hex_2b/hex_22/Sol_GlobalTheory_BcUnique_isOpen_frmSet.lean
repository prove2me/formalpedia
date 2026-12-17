-- Prove2me | solution 1 for GlobalTheory.BcUnique.isOpen_frmSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:08:21.486351+00:00
-- url     : https://prove2.me/submissions/4fe2381b-3a17-45cb-8a1c-78f845d65800

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTrace
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_6f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}
namespace GlobalTheory.BcUnique
theorem _root_.solution (T : HermSeq A r s) (a : T.κ) (i : A.ι) : IsOpen (frmSet T a i) :=
  (A.e i).isOpen_inter_preimage_symm (T.isOpen a)
end GlobalTheory.BcUnique
