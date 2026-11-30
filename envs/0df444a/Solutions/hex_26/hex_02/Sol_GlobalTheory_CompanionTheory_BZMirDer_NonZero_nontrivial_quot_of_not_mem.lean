-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirDer.NonZero.nontrivial_quot_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:16.712221+00:00
-- url     : https://prove2.me/submissions/2476c8d6-7b30-45f2-994a-03316a1e723f

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_7d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquivStatement
import Definitions.hex_d6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMirabolicKernelEqZeroStatement
import Definitions.hex_7e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedActionSmoothStatement
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirDer GlobalTheory.CompanionTheory.BZMirDer.NonZero
namespace GlobalTheory.CompanionTheory.BZMirDer.NonZero
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (p : Submodule ℂ V) (v : V)
    (hv : v ∉ p) : Nontrivial (V ⧸ p) :=
  nontrivial_of_ne (Submodule.Quotient.mk v) 0 (by rwa [Ne, Submodule.Quotient.mk_eq_zero])
end GlobalTheory.CompanionTheory.BZMirDer.NonZero
