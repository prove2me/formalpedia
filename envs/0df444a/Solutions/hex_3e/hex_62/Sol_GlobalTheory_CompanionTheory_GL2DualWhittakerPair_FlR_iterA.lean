-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR.iterA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:38.967081+00:00
-- url     : https://prove2.me/submissions/25192cc5-306c-4bde-b67f-b3dbaea8e372

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierTwistedIntegral
import Theorems.hex_bc.hex_52.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_FlR_int4
import Theorems.hex_36.hex_8d.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_FlR_mpA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
theorem _root_.solution (ψ : AddChar F Circle) (g : (Fin 2 × Fin 2 → F) → ℂ) (hg : Integrable g (mM ψ)) :
    ∫ X, g X ∂mM ψ = ∫ c, ∫ a, ∫ b, ∫ d, g (ent a b d c)
      ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂selfDualMeasure ψ := by
  rw [← (mpA ψ).integral_comp' g]
  exact int4 _ _ (((mpA ψ).integrable_comp_emb eqA.measurableEmbedding).mpr hg)
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.FlR
