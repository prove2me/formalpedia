-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.unipGL_eq_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:12.151617+00:00
-- url     : https://prove2.me/submissions/b2ef19d0-a345-43fe-93b0-157113070130

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_dd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplitStatement
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_a5.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.CompanionTheory.CuspTransfer
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GroundTheory.Automorphic.AutomorphicForm
omit [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.CuspTransfer
theorem _root_.solution {r : ℕ} (X : UPos a r → Ad E) :
    (unipGL X : GL (Fin a) (Ad E)) = unip X :=
  Units.ext rfl
end GlobalTheory.CompanionTheory.CuspTransfer
