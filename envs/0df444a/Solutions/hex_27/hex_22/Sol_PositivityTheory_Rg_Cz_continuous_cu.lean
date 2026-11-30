-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.continuous_cu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:28:18.012132+00:00
-- url     : https://prove2.me/submissions/7cc391e4-1520-4724-bff1-e375395af439

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_f5.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_ContinuousInfGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open NumberField Matrix GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (M : Matrix (Fin a) (Fin a) (Cinf E)) (hM : M * M = 0) : Continuous (cu M hM) :=
  Units.continuous_iff.2 ⟨continuous_const.add (continuous_id.smul continuous_const),
    continuous_const.sub (continuous_id.smul continuous_const)⟩
end PositivityTheory.Rg.Cz
