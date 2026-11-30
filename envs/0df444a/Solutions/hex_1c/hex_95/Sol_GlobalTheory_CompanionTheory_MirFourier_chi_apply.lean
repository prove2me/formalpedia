-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirFourier.chi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:33:02.574647+00:00
-- url     : https://prove2.me/submissions/96eb0fbe-289e-45f1-b663-a558d3f4aebc

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.MirFourier
theorem _root_.solution (ψ : AddChar k Circle) {n : ℕ} (a : Fin n → k) (x : Multiplicative (Fin n → k)) :
    chi k ψ a x = Circle.toUnits (ψ (a ⬝ᵥ x.toAdd)) := rfl
end GlobalTheory.CompanionTheory.MirFourier
