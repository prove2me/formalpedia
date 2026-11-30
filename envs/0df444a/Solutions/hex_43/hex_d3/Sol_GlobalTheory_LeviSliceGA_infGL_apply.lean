-- Prove2me | solution 1 for GlobalTheory.LeviSliceGA.infGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:18:48.838068+00:00
-- url     : https://prove2.me/submissions/b8455252-c18d-40d5-8d48-11de9b258db1

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_e3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSliceSmoothAndMatrixUnitAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.LeviSliceGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.LeviSliceGA
theorem _root_.solution {n : ℕ} (g : GL (Fin n) (Cinf E)) (i j : Fin n) :
    (infGL E n g : Matrix (Fin n) (Fin n) (Ad E)) i j = (1 : Matrix (Fin n) (Fin n) (Ad E)) i j -
      sInf E ((1 : Matrix (Fin n) (Fin n) (Cinf E)) i j) + sInf E ((g : Matrix (Fin n) (Fin n) (Cinf E)) i j) := rfl
end GlobalTheory.LeviSliceGA
