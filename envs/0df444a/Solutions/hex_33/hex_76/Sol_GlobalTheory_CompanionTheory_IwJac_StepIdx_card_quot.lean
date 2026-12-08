-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.StepIdx.card_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:54:46.250476+00:00
-- url     : https://prove2.me/submissions/c5f864d8-ea47-4528-a3db-44d601fb4195

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Theorems.hex_40.hex_c2.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_maximalIdeal_eq
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.StepIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwJac.StepIdx
theorem _root_.solution {ϖ : kˣ} (h : ord k ϖ = 1) (m : ℕ) :
    Nat.card (𝒪[k] ⧸ Ideal.span {om ϖ h ^ m}) = Nat.card 𝓀[k] ^ m := by
  rw [← Ideal.span_singleton_pow, ← maximalIdeal_eq h]
  have hq := cardQuot_pow_of_prime (P := IsLocalRing.maximalIdeal 𝒪[k]) (IsDiscreteValuationRing.not_a_field _) (i := m)
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply] at hq
  exact hq
end GlobalTheory.CompanionTheory.IwJac.StepIdx
