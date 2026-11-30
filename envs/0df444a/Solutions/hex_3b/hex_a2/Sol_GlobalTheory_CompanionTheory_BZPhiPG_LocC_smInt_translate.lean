-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.smInt_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:00:59.851436+00:00
-- url     : https://prove2.me/submissions/ae0bf861-eefa-42ac-977a-bb84142194c2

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
import Theorems.hex_cd.hex_36.Thm_GlobalTheory_CompanionTheory_Rodier_SmIntEl_smInt_comp_measurePreserving
import Theorems.hex_ec.hex_fb.Thm_GlobalTheory_CompanionTheory_Rodier_SmIntEl_smInt_linear
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
attribute [local instance] GlobalTheory.CompanionTheory.BZPhiPG.LocC.instMSpi
attribute [local instance] GlobalTheory.CompanionTheory.BZPhiPG.LocC.instBSpi
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (T : W →ₗ[ℂ] W) {φ : (Fin (t + 1) → k) → W}
    (hl : IsLocallyConstant φ) (hc : HasCompactSupport φ) (d₁ : Fin (t + 1) → k) :
    smInt (muD k (t + 1)) ((T ∘ φ) ∘ fun d => d + d₁) = T (smInt (muD k (t + 1)) φ) := by
  rw [smInt_comp_measurePreserving _ (measurePreserving_add_right (muD k (t + 1)) d₁) (hl.comp T),
    smInt_linear _ _ hl hc]
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
