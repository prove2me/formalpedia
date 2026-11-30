-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.twKer_one_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:55:09.595478+00:00
-- url     : https://prove2.me/submissions/78338d84-01ca-4296-8b06-00a56788c813

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_59.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotent
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_67.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureData
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_19.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepsSumEqZero
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocC
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] instMSpi instBSpi
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    {A B : Subgroup G} (h : A ≤ B) : twKer ρ A 1 ≤ twKer ρ B 1 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, v, rfl⟩
  exact Submodule.subset_span ⟨⟨n, h n.2⟩, v, rfl⟩
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
